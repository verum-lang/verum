//! Type Registry for AST → Type mapping
//!
//! This module provides a registry that maps AST nodes to their inferred types,
//! enabling type information propagation from the type checker to code generation.
//!
//! # Architecture
//!
//! The TypeRegistry solves the critical problem of passing type information from
//! verum_types to verum_codegen without modifying AST structures:
//!
//! ```text
//! Parser → AST (verum_ast::Type) → TypeChecker → TypeRegistry → Codegen
//!  ↓
//!  verum_types::Type
//! ```
//!
//! # Usage
//!
//! During type checking:
//! ```ignore
//! // Register expression types
//! registry.register_expr(expr.span, inferred_type);
//!
//! // Register variable types
//! registry.register_var(param.span, param.name.clone(), param_type);
//! ```
//!
//! During code generation:
//! ```ignore
//! // Lookup expression type
//! if let Some(ty) = registry.lookup_expr(expr.span) {
//!  // Use inferred type
//! }
//!
//! // Lookup variable type
//! if let Some(ty) = registry.lookup_var(param.span, &param.name) {
//!  // Use inferred type
//! }
//! ```

use verum_ast::source_signature::{ForwardedBorrowedCall, ForwardedReceiver};
use verum_ast::span::Span;
use verum_common::{List, Map, Maybe, Set, Shared, Text};

use crate::ty::Type;

pub(crate) type CallableDeclaration = (Text, Shared<verum_ast::FunctionDecl>);

/// Exact inherent declarations checked for a plain context at one provide statement.
#[derive(Debug, Clone, PartialEq)]
pub struct StructuralContextProvider {
    pub context: Text,
    pub receiver: Type,
    pub methods: verum_common::List<verum_ast::stmt::ContextMethodSelection>,
}

/// A declaration chosen from this receiver's bounds. Its implementation
/// can be selected only after the caller specializes the receiver and arguments.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct BoundMember {
    pub protocol: Text,
    pub arguments: verum_common::List<Type>,
    pub receiver: Type,
    pub name: Text,
    pub kind: crate::core_metadata::ReceiverKind,
    /// Binding that lent the entire receiver, when it is an incoming reference.
    pub parameter: Option<Span>,
}

/// Facts shared by all resolutions at one source span. A weaker observation
/// takes precedence when an expansion gives several calls the same span.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum StaticInputs {
    Unknown,
    Explicit,
    SynchronousProtocol,
}

#[derive(Debug, Clone)]
struct CallTarget {
    ty: Type,
    unsafe_name: Option<Text>,
    declaration: Option<CallableDeclaration>,
    inherited_scoped_inputs: Option<Shared<verum_ast::source_signature::ScopedBorrowOperands>>,
    explicit_inputs: StaticInputs,
    declared_receiver: Option<Type>,
    /// Concrete type on which the resolver selected the consuming source method.
    consuming_source_receiver: Option<Type>,
    /// A declaration-only mutable method may be selected at the same span
    /// on several distinct instantiations, even with identical call types.
    projection_receiver: Option<Type>,
    returned_value: Option<Shared<crate::context::ReturnedValue>>,
    structural_receiver: Option<Type>,
    /// The resolver selected data construction, independently of callable properties.
    constructed_value: Option<Type>,
    bound_member: Option<BoundMember>,
    /// True only when the call resolved to a logical `ItemKind::Axiom` declaration.
    logical_axiom: bool,
    comparison_assertion: bool,
    builtin_value_observer: bool,
}

/// Registry mapping AST nodes to inferred types
///
/// This structure enables type information to flow from the type checker
/// to code generation without modifying the AST.
///
/// These are compilation facts, not an evictable cache. Keep them until the
/// compilation releases the registry or explicitly clears it. Resource limits
/// must reject a compilation rather than silently erase facts needed by codegen.
#[derive(Debug, Clone, Default)]
pub struct TypeRegistry {
    /// Expression types indexed by span
    ///
    /// Maps expression spans to their inferred types. This handles all
    /// expression-level type information including literals, variables,
    /// function calls, and compound expressions.
    expr_types: Map<Span, Type>,
    /// The constructed collection precedes any contextual conversion of
    /// the expression. For example a call may borrow its literal argument.
    map_literal_types: Map<Span, Type>,
    /// Callable selected for an executed call, distinct from its result type.
    call_targets: Map<Span, CallTarget>,
    /// Conflicting resolutions at a shared expansion span cannot establish a provider.
    context_providers: Map<Span, Option<StructuralContextProvider>>,
    /// Every observation at a shared source span must select the same scalar operands.
    integer_dispatch_inputs: Map<Span, Option<List<Type>>>,
    /// A source site consumes its receiver only if every resolution at that
    /// span agrees. Expanded expressions can share a source location.
    consuming_receivers: Map<Span, bool>,
    /// A projected assignment is local only when every checked expansion of
    /// that source site selected storage owned by the current value.
    projected_writes: Map<Span, bool>,
    /// A fixed array element can be separated from its siblings only when
    /// every checked access at this expansion site agrees on its offset.
    array_elements: Map<Span, Option<usize>>,

    /// Variable types indexed by (span, name)
    ///
    /// Maps variable declarations (parameters, locals) to their types.
    /// Uses both span and name for precise identification, handling cases
    /// where variables are shadowed or reused.
    var_types: Map<(Span, Text), Type>,

    /// Function return types indexed by span
    ///
    /// Maps function declaration spans to their return types. This enables
    /// codegen to determine the correct LLVM return type without re-analyzing
    /// the AST type annotation.
    func_return_types: Map<Span, Type>,
    receiver_result_conditions: Map<Span, List<verum_ast::ty::ReceiverResultCondition>>,
    checked_receiver_result_bodies: Set<Span>,
    callable_result_conditions: Map<Span, List<verum_ast::ty::CallableResultCondition>>,
    checked_callable_result_bodies: Set<Span>,
    checked_pure_write_bodies: Set<Span>,
    /// Contextual closures whose body was checked at the reduction of a
    /// local family. Shared expansion sites must agree before publication.
    reduced_closure_outputs: Map<Span, bool>,
    consumed_result_conditions: Map<Span, List<verum_ast::ty::ConsumedResultCondition>>,
    checked_consumed_result_bodies: Set<Span>,
    checked_result_factories: Map<Span, Option<verum_ast::source_signature::ResultFactory>>,
    /// A derived method and its nested generic helper can share an attribute
    /// span. Each checked contract belongs to its own declaration identifier.
    receiver_writes: Map<verum_ast::Ident, verum_ast::source_signature::ReceiverWriteContract>,
    checked_consumed_application_bodies: Set<Span>,
    consumed_applications: Map<Span, List<verum_ast::ty::ConsumedApplicationCondition>>,
    implementation_applications: Map<Span, List<verum_ast::ty::ConsumedApplicationCondition>>,
    borrowed_parameter_results: Map<Span, List<verum_ast::ty::ReceiverResultCondition>>,
    borrowed_callback_results: Map<Span, List<verum_ast::source_signature::BorrowedCallbackResult>>,
    captured_callback_results: Map<Span, List<verum_ast::source_signature::BorrowedCallbackResult>>,
    checked_borrowed_callback_bodies: Set<Span>,
    checked_awaited_parameter_bodies: Map<Span, bool>,
    awaited_applications: Map<Span, List<verum_ast::ty::ConsumedApplicationCondition>>,
    shared_receiver_origins: Map<Span, verum_ast::source_signature::SharedReceiverOrigin>,
    shared_receiver_mappers: Map<Span, Option<List<verum_ast::source_signature::SharedReceiverMapper>>>,
    payload_only_inputs: Map<Span, List<u16>>,
    forwarded_borrowed_calls: Map<Span, (ForwardedBorrowedCall, ForwardedReceiver)>,
}

impl TypeRegistry {
    pub(crate) fn set_shared_receiver_origin(
        &mut self, method: Span, origin: Option<verum_ast::source_signature::SharedReceiverOrigin>,
    ) {
        if let Some(origin) = origin {
            self.shared_receiver_origins.insert(method, origin);
        } else {
            self.shared_receiver_origins.remove(&method);
        }
    }

    pub(crate) fn shared_receiver_origin(
        &self, method: Span,
    ) -> Option<&verum_ast::source_signature::SharedReceiverOrigin> {
        self.shared_receiver_origins.get(&method)
    }

    pub(crate) fn set_shared_receiver_mappers(
        &mut self,
        method: Span,
        mappers: Option<List<verum_ast::source_signature::SharedReceiverMapper>>,
    ) {
        self.shared_receiver_mappers.insert(method, mappers);
    }

    pub(crate) fn shared_receiver_mappers(
        &self,
        method: Span,
    ) -> Option<&[verum_ast::source_signature::SharedReceiverMapper]> {
        self.shared_receiver_mappers
            .get(&method)
            .and_then(|entry| entry.as_deref())
    }

    /// Returns `Some(entry)` if `method` was already checked (with `entry == None`
    /// acting as a negative cache entry), or `None` if not yet checked.
    pub(crate) fn checked_shared_receiver_mappers(
        &self,
        method: Span,
    ) -> Option<Option<&[verum_ast::source_signature::SharedReceiverMapper]>> {
        self.shared_receiver_mappers
            .get(&method)
            .map(|entry| entry.as_deref())
    }

    pub(crate) fn set_payload_only_inputs(&mut self, function: Span, inputs: Option<List<u16>>) {
        if let Some(inputs) = inputs {
            self.payload_only_inputs.insert(function, inputs);
        } else {
            self.payload_only_inputs.remove(&function);
        }
    }

    pub(crate) fn payload_only_inputs(&self, function: Span) -> Option<&[u16]> {
        self.payload_only_inputs.get(&function).map(List::as_slice)
    }

    pub(crate) fn set_forwarded_borrowed_call(
        &mut self,
        method: Span,
        forwarder: Option<(ForwardedBorrowedCall, ForwardedReceiver)>,
    ) {
        if let Some(forwarder) = forwarder {
            self.forwarded_borrowed_calls.insert(method, forwarder);
        } else {
            self.forwarded_borrowed_calls.remove(&method);
        }
    }

    pub(crate) fn forwarded_borrowed_call(
        &self,
        method: Span,
    ) -> Option<&(ForwardedBorrowedCall, ForwardedReceiver)> {
        self.forwarded_borrowed_calls.get(&method)
    }

    pub(crate) fn retain_borrowed_callback_result(&mut self, function: Span, condition: verum_ast::source_signature::BorrowedCallbackResult) {
        let conditions = self.borrowed_callback_results.entry(function).or_default();
        if !conditions.contains(&condition) { conditions.push(condition); }
    }

    pub(crate) fn retain_captured_callback_result(
        &mut self,
        function: Span,
        condition: verum_ast::source_signature::BorrowedCallbackResult,
    ) {
        self.retain_borrowed_callback_result(function, condition);
        let captured = self.captured_callback_results.entry(function).or_default();
        if !captured.contains(&condition) {
            captured.push(condition);
        }
    }

    pub(crate) fn captured_callback_results(
        &self,
        function: Span,
    ) -> &[verum_ast::source_signature::BorrowedCallbackResult] {
        self.captured_callback_results
            .get(&function)
            .map_or(&[], List::as_slice)
    }

    pub(crate) fn inferred_borrowed_callback_results(&self, function: Span) -> &[verum_ast::source_signature::BorrowedCallbackResult] {
        self.borrowed_callback_results.get(&function).map_or(&[], List::as_slice)
    }

    pub(crate) fn complete_borrowed_callback_check(&mut self, function: Span, complete: bool) {
        if complete {
            self.checked_borrowed_callback_bodies.insert(function);
        } else {
            self.checked_borrowed_callback_bodies.remove(&function);
            self.borrowed_callback_results.remove(&function);
            self.captured_callback_results.remove(&function);
        }
    }

    pub(crate) fn checked_borrowed_callback_results(&self, function: Span) -> Option<&[verum_ast::source_signature::BorrowedCallbackResult]> {
        self.checked_borrowed_callback_bodies.contains(&function)
            .then(|| self.inferred_borrowed_callback_results(function))
    }

    pub(crate) fn delegated_receiver_results(&self, block: &verum_ast::decl::ImplDecl)
        -> Option<List<verum_ast::source_signature::DelegatedReceiverResult>>
    {
        use verum_ast::decl::ImplItemKind;
        use verum_ast::source_signature::{can_delegate_receiver_result, DelegatedReceiverResult};
        use verum_ast::ty::ConsumedApplicationPart;
        let mut results = List::new();
        for item in &block.items {
            let ImplItemKind::Function(function) = &item.kind else { continue };
            if !can_delegate_receiver_result(function) { continue; }
            let checked = self.checked_consumed_applications(function.span)?;
            function.body.as_ref()?;
            if crate::TypeChecker::delegated_field_call(function).is_none() { continue; }
            match checked {
                [] => {}
                [call] => {
                    let [ConsumedApplicationPart::Parameter(receiver_parameter)] = call.receiver.as_slice() else { return None };
                    results.push(DelegatedReceiverResult {
                        method: function.name.name.clone(), receiver_parameter: *receiver_parameter,
                        protocol: call.protocol.clone(), selected_method: call.method.clone(), arguments: call.arguments,
                    });
                }
                _ => return None,
            }
        }
        Some(results)
    }

    pub(crate) fn complete_implementation_applications(&mut self, implementation: &verum_ast::decl::ImplDecl) {
        let members = implementation.items.iter().filter_map(|item| match &item.kind {
            verum_ast::decl::ImplItemKind::Function(function)
                if verum_ast::source_signature::binds_implementation_receiver(function) => Some(function),
            _ => None,
        });
        if !verum_ast::source_signature::needs_checked_implementation_applications(implementation) { return; }
        let mut conditions = List::new();
        for member in members {
            let Some(known) = self.checked_consumed_applications(member.span) else {
                self.implementation_applications.remove(&implementation.span);
                return;
            };
            conditions.extend(known.iter().cloned().map(|condition| condition.in_implementation_member(&member.name.name)));
        }
        conditions.sort();
        conditions.dedup();
        self.implementation_applications.insert(implementation.span, conditions);
    }

    pub(crate) fn implementation_applications(&self, block: Span) -> Option<&[verum_ast::ty::ConsumedApplicationCondition]> {
        self.implementation_applications.get(&block).map(List::as_slice)
    }

    pub(crate) fn retain_consumed_application(
        &mut self,
        function: Span,
        condition: verum_ast::ty::ConsumedApplicationCondition,
    ) {
        let conditions = self.consumed_applications.entry(function).or_default();
        if !conditions.contains(&condition) {
            conditions.push(condition);
        }
    }

    pub(crate) fn inferred_consumed_applications(
        &self,
        function: Span,
    ) -> &[verum_ast::ty::ConsumedApplicationCondition] {
        self.consumed_applications
            .get(&function)
            .map_or(&[], List::as_slice)
    }

    pub(crate) fn checked_consumed_applications(
        &self,
        function: Span,
    ) -> Option<&[verum_ast::ty::ConsumedApplicationCondition]> {
        self.checked_consumed_application_bodies
            .contains(&function)
            .then(|| self.inferred_consumed_applications(function))
    }

    pub(crate) fn finish_receiver_writes(
        &mut self,
        function: &verum_ast::Ident,
        contract: Option<verum_ast::source_signature::ReceiverWriteContract>,
    ) {
        if let Some(contract) = contract {
            self.receiver_writes.insert(function.clone(), contract);
        } else {
            self.receiver_writes.remove(function);
        }
    }

    pub(crate) fn receiver_write_contract(
        &self,
        function: &verum_ast::Ident,
    ) -> Option<&verum_ast::source_signature::ReceiverWriteContract> {
        self.receiver_writes.get(function)
    }

    pub(crate) fn set_result_factory(&mut self, function: Span, fact: verum_ast::source_signature::ResultFactory) {
        self.checked_result_factories.insert(function, Some(fact));
    }

    pub(crate) fn finish_result_factory(&mut self, function: Span, valid: bool) {
        if valid {
            self.checked_result_factories.entry(function).or_insert(None);
        } else {
            self.checked_result_factories.remove(&function);
        }
    }

    pub(crate) fn result_factory(&self, function: Span) -> Option<&Option<verum_ast::source_signature::ResultFactory>> {
        self.checked_result_factories.get(&function)
    }

    pub(crate) fn retain_consumed_result_condition(&mut self, function: Span, condition: verum_ast::ty::ConsumedResultCondition) {
        let conditions = self.consumed_result_conditions.entry(function).or_default();
        if !conditions.contains(&condition) {
            conditions.push(condition);
        }
    }

    pub(crate) fn consumed_result_conditions(&self, function: Span) -> Option<&[verum_ast::ty::ConsumedResultCondition]> {
        self.checked_consumed_result_bodies.contains(&function)
            .then(|| self.inferred_consumed_results(function))
    }

    pub(crate) fn inferred_consumed_results(&self, function: Span) -> &[verum_ast::ty::ConsumedResultCondition] {
        self.consumed_result_conditions.get(&function).map_or(&[], List::as_slice)
    }

    pub(crate) fn begin_awaited_parameter_check(&mut self, function: Span) {
        self.checked_awaited_parameter_bodies.insert(function, false);
    }

    pub(crate) fn tracks_awaited_parameters(&self, function: Span) -> bool {
        self.checked_awaited_parameter_bodies.contains_key(&function)
    }

    pub(crate) fn complete_awaited_parameter_check(&mut self, function: Span, complete: bool) {
        if let Some(checked) = self.checked_awaited_parameter_bodies.get_mut(&function) {
            *checked = complete;
        }
    }

    pub(crate) fn checked_awaited_parameter_results(&self, function: Span) -> Option<&[verum_ast::ty::ReceiverResultCondition]> {
        (self.checked_awaited_parameter_bodies.get(&function) == Some(&true)).then(|| self.inferred_borrowed_parameter_results(function))
    }

    pub(crate) fn retain_awaited_application(&mut self, function: Span, condition: verum_ast::ty::ConsumedApplicationCondition) {
        let applications = self.awaited_applications.entry(function).or_default();
        if !applications.contains(&condition) { applications.push(condition); }
    }

    pub(crate) fn awaited_applications(&self, function: Span) -> &[verum_ast::ty::ConsumedApplicationCondition] {
        self.awaited_applications.get(&function).map_or(&[], List::as_slice)
    }

    pub(crate) fn retain_borrowed_parameter_result(&mut self, function: Span, condition: verum_ast::ty::ReceiverResultCondition) {
        let conditions = self.borrowed_parameter_results.entry(function).or_default();
        if !conditions.contains(&condition) { conditions.push(condition); }
    }

    pub(crate) fn inferred_borrowed_parameter_results(&self, function: Span) -> &[verum_ast::ty::ReceiverResultCondition] {
        self.borrowed_parameter_results.get(&function).map_or(&[], List::as_slice)
    }

    pub(crate) fn complete_consumed_application_check(&mut self, function: Span, complete: bool) {
        if complete {
            self.checked_consumed_application_bodies.insert(function);
        } else {
            self.checked_consumed_application_bodies.remove(&function);
            self.consumed_applications.remove(&function);
        }
    }

    pub(crate) fn complete_consumed_result_check(&mut self, function: Span, complete: bool) {
        self.complete_consumed_application_check(function, complete);
        if complete {
            self.checked_consumed_result_bodies.insert(function);
        } else {
            self.checked_consumed_result_bodies.remove(&function);
            self.consumed_result_conditions.remove(&function);
            self.borrowed_parameter_results.remove(&function);
        }
    }

    pub(crate) fn retain_receiver_result_condition(&mut self, function: Span, condition: verum_ast::ty::ReceiverResultCondition) {
        let conditions = self.receiver_result_conditions.entry(function).or_default();
        if !conditions.contains(&condition) { conditions.push(condition); }
    }

    pub(crate) fn receiver_result_conditions(&self, function: Span) -> &[verum_ast::ty::ReceiverResultCondition] {
        self.receiver_result_conditions.get(&function).map_or(&[], List::as_slice)
    }

    pub(crate) fn complete_receiver_result_check(&mut self, function: Span, complete: bool) {
        if complete {
            self.checked_receiver_result_bodies.insert(function);
        } else {
            self.checked_receiver_result_bodies.remove(&function);
            self.receiver_result_conditions.remove(&function);
        }
    }

    pub(crate) fn checked_receiver_results(&self, function: Span) -> Option<&[verum_ast::ty::ReceiverResultCondition]> {
        self.checked_receiver_result_bodies.contains(&function)
            .then(|| self.receiver_result_conditions(function))
    }

    pub(crate) fn retain_callable_result(&mut self, function: Span, condition: verum_ast::ty::CallableResultCondition) {
        let conditions = self.callable_result_conditions.entry(function).or_default();
        if !conditions.contains(&condition) { conditions.push(condition); }
    }

    pub(crate) fn callable_results(&self, function: Span) -> &[verum_ast::ty::CallableResultCondition] {
        self.callable_result_conditions.get(&function).map_or(&[], List::as_slice)
    }

    pub(crate) fn complete_callable_result_check(&mut self, function: Span, complete: bool) {
        if complete {
            self.checked_callable_result_bodies.insert(function);
        } else {
            self.checked_callable_result_bodies.remove(&function);
            self.callable_result_conditions.remove(&function);
        }
    }

    pub(crate) fn record_checked_pure_writes(&mut self, span: Span) {
        if !span.is_empty() { self.checked_pure_write_bodies.insert(span); }
    }

    pub(crate) fn has_checked_pure_writes(&self, span: Span) -> bool {
        self.checked_pure_write_bodies.contains(&span)
    }

    pub(crate) fn record_reduced_closure_output(&mut self, span: Span, reduced: bool) {
        if !span.is_empty() {
            self.reduced_closure_outputs.entry(span)
                .and_modify(|known| *known &= reduced)
                .or_insert(reduced);
        }
    }

    pub(crate) fn has_reduced_closure_output(&self, span: Span) -> bool {
        self.reduced_closure_outputs.get(&span) == Some(&true)
    }

    pub(crate) fn checked_callable_results(&self, function: Span) -> Option<&[verum_ast::ty::CallableResultCondition]> {
        self.checked_callable_result_bodies.contains(&function).then(|| self.callable_results(function))
    }
    /// Create a new empty type registry
    pub fn new() -> Self {
        Self::default()
    }

    pub(crate) fn register_context_provider(&mut self, span: Span, selected: StructuralContextProvider) {
        if span.is_empty() {
            return;
        }
        self.context_providers.entry(span)
            .and_modify(|previous| {
                if previous.as_ref() != Some(&selected) { *previous = None; }
            })
            .or_insert(Some(selected));
    }

    pub fn structural_context_provider(&self, span: Span) -> Option<&StructuralContextProvider> {
        self.context_providers.get(&span)?.as_ref()
    }

    pub(crate) fn record_receiver_kind(
        &mut self,
        span: Span,
        kind: Option<crate::core_metadata::ReceiverKind>,
    ) {
        if !span.is_empty() {
            let consumes = kind == Some(crate::core_metadata::ReceiverKind::SelfValue);
            self.consuming_receivers
                .entry(span)
                .and_modify(|previous| *previous &= consumes)
                .or_insert(consumes);
        }
    }

    pub(crate) fn record_projected_write(&mut self, span: Span, observable: bool) {
        if !span.is_empty() {
            self.projected_writes.entry(span)
                .and_modify(|previous| *previous |= observable)
                .or_insert(observable);
        }
    }

    pub(crate) fn projected_write_may_mutate(&self, span: Span) -> bool {
        self.projected_writes.get(&span).copied().unwrap_or(true)
    }

    pub(crate) fn consumes_receiver(&self, span: Span) -> bool {
        self.consuming_receivers.get(&span) == Some(&true)
    }

    pub(crate) fn record_array_element(&mut self, span: Span, offset: Option<usize>) {
        if !span.is_empty() {
            self.array_elements.entry(span)
                .and_modify(|known| { if *known != offset { *known = None; } })
                .or_insert(offset);
        }
    }

    pub(crate) fn array_element(&self, span: Span) -> Option<usize> {
        self.array_elements.get(&span).copied().flatten()
    }

    pub fn register_call_target(&mut self, span: Span, ty: Type) {
        self.record_call_target(span, ty, None, StaticInputs::Unknown, None, None, None, None, None);
    }

    pub(crate) fn register_integer_dispatch_inputs(&mut self, span: Span, inputs: List<Type>) {
        if !span.is_empty() {
            self.integer_dispatch_inputs.entry(span)
                .and_modify(|previous| { if previous.as_ref() != Some(&inputs) { *previous = None; } })
                .or_insert(Some(inputs));
        }
    }

    pub(crate) fn integer_dispatch_inputs(&self, span: Span) -> Option<&[Type]> {
        self.integer_dispatch_inputs.get(&span)?.as_deref()
    }

    pub(crate) fn register_declared_static_target(
        &mut self,
        span: Span,
        ty: Type,
        scheme: &crate::TypeScheme,
        archived_constructor: Option<Shared<crate::context::ReturnedValue>>,
    ) {
        // Unknown metadata, host calls, context providers and receiver values
        // cannot prove that the explicitly passed values are the only inputs.
        let explicit_inputs = scheme.callable_source.as_ref().map_or_else(|| {
            // A local signature carries a return derivation only when its
            // immutable initializer was a closure over its own parameters.
            scheme.returned_value.is_some()
        }, |(_, source)| {
            crate::core_metadata::ReceiverKind::from_declaration(source)
                == crate::core_metadata::ReceiverKind::None
                && source.contexts.is_empty()
                && !source.is_unsafe
                && source.extern_abi.is_none()
                && !source.is_variadic
                && (source.body.is_some()
                    || archived_constructor.is_some()
                    || (scheme.declared_inherent && scheme.defined_nullary_factory
                        && source.params.is_empty()
                        && matches!(&ty, Type::Function { params, contexts, .. }
                            if params.is_empty() && contexts.as_ref().is_none_or(|items| items.is_empty())))
                    || (scheme.impl_self_type.is_some()
                        && (verum_ast::source_signature::checked_static_borrowed_parameter_results(source).is_some()
                    || verum_ast::source_signature::checked_implementation_parameter_results(source).is_some())))
        });
        let constructed_value = scheme.value_declaration.as_ref()
            .filter(|declaration| declaration.constructor.is_some())
            .and_then(|_| match &ty {
                Type::Function { return_type, .. } => Some(return_type.as_ref().clone()),
                _ => None,
            });
        let inputs = if explicit_inputs { StaticInputs::Explicit } else { StaticInputs::Unknown };
        let returned = scheme.returned_value.clone().or(archived_constructor);
        self.record_call_target(span, ty, Some(scheme), inputs, None, returned, None, constructed_value, None);
        self.record_callable_safety(span, scheme);
    }

    /// A source protocol is an open family. Its checked calling convention
    /// constrains every implementation, without identifying a particular body.
    pub(crate) fn register_bound_member_target(
        &mut self,
        span: Span,
        ty: Type,
        method: &crate::protocol::ProtocolMethod,
        owner: Option<&Type>,
        bound_member: Option<BoundMember>,
    ) -> Option<BoundMember> {
        use crate::core_metadata::ReceiverKind;
        let safe_inputs = method.context_requirements.is_empty()
            && method.scope.as_ref().is_some_and(|scope| {
                !scope.requires_unsafe && scope.extern_abi.is_none() && !scope.is_variadic
            });
        let kind = method.receiver_kind();
        let explicit_inputs = if !safe_inputs || kind != Some(ReceiverKind::None) {
            StaticInputs::Unknown
        } else if method.is_async || method.scope.as_ref().is_some_and(|scope| scope.is_generator) {
            StaticInputs::Explicit
        } else {
            StaticInputs::SynchronousProtocol
        };
        let receiver = owner.filter(|_| safe_inputs && !method.is_async && kind == Some(ReceiverKind::SelfRef))
            .map(|owner| Type::Reference { mutable: false, inner: Box::new(owner.clone()) });
        let selected = bound_member.filter(|_| safe_inputs && !method.is_async
            && method.scope.as_ref().is_some_and(|scope| !scope.is_generator));
        self.record_call_target(span, ty, None, explicit_inputs, receiver, None, None, None, selected.clone());
        selected
    }

    /// A selected source receiver is separate from the explicit argument list.
    /// Unknown dispatch and context inputs do not supply this authority.
    pub(crate) fn register_declared_method_target(
        &mut self,
        span: Span,
        ty: Type,
        receiver: Type,
        scheme: &crate::TypeScheme,
    ) {
        use verum_ast::FunctionParamKind;
        let projection_receiver = scheme.callable_source.as_ref().and_then(|(_, method)| {
            (method.body.is_none()
                && scheme.receiver_kind == Some(crate::core_metadata::ReceiverKind::SelfMut)
                && self.call_targets.get(&span).is_none_or(|previous|
                    previous.projection_receiver.as_ref() == Some(&receiver)))
                .then(|| receiver.clone())
        });
        let consuming_receiver = scheme.callable_source.as_ref().and_then(|(_, source)| {
            let [parameter] = source.params.as_slice() else { return None; };
            (scheme.receiver_kind == Some(crate::core_metadata::ReceiverKind::SelfValue)
                && matches!(parameter.kind, FunctionParamKind::SelfValue | FunctionParamKind::SelfValueMut)
                && self.call_targets.get(&span).is_none_or(|previous|
                    previous.consuming_source_receiver.as_ref() == Some(&receiver)))
                .then(|| receiver.clone())
        });
        let declared_receiver = scheme.callable_source.as_ref().and_then(|(_, source)| {
            if !source.contexts.is_empty() || source.is_unsafe || source.extern_abi.is_some()
                || source.is_variadic || (source.body.is_none()
                    && verum_ast::source_signature::checked_shared_receiver_origin(source).is_none()
                    && verum_ast::source_signature::checked_shared_receiver_mappers(source).is_none()) { return None; }
            if scheme.receiver_kind != Some(crate::core_metadata::ReceiverKind::from_declaration(source)) {
                return None;
            }
            let mutable = match &source.params.first()?.kind {
                FunctionParamKind::SelfRef => false,
                FunctionParamKind::SelfRefMut => true,
                FunctionParamKind::SelfValue | FunctionParamKind::SelfValueMut
                    if scheme.returned_value.as_ref().is_some_and(|body| body.forwards_receiver()) =>
                {
                    return Some(receiver);
                }
                _ => return None,
            };
            Some(Type::Reference { inner: Box::new(receiver), mutable })
        });
        self.record_call_target(span, ty, Some(scheme), StaticInputs::Unknown, declared_receiver, scheme.returned_value.clone(), None, None, None);
        self.record_callable_safety(span, scheme);
        if let Some(target) = self.call_targets.get_mut(&span) {
            target.consuming_source_receiver = consuming_receiver.filter(|_| target.declaration.is_some());
            target.projection_receiver = projection_receiver.filter(|_| target.declaration.is_some());
        }
    }

    pub(crate) fn consuming_source_receiver(&self, span: Span) -> Option<&Type> {
        self.call_targets.get(&span)?.consuming_source_receiver.as_ref()
    }

    /// The structural operation resolver, rather than a callable property,
    /// certifies that this selected operation reads a declared receiver.
    pub(crate) fn register_structural_call_target(&mut self, span: Span, ty: Type, receiver: Type) {
        self.record_call_target(span, ty, None, StaticInputs::Unknown, None, None, Some(receiver), None, None);
    }

    pub(crate) fn structural_call_target(&self, span: Span) -> Option<(&Type, &Type)> {
        let target = self.call_targets.get(&span)?;
        Some((&target.ty, target.structural_receiver.as_ref()?))
    }

    /// Contextual constructor checking has already selected and checked the
    /// data operation. Its arguments still undergo ordinary loan checking.
    pub(crate) fn register_data_constructor_target(&mut self, span: Span, ty: Type, result: Type) {
        self.record_call_target(span, ty, None, StaticInputs::Unknown, None, None, None, Some(result), None);
    }

    pub(crate) fn constructed_value(&self, span: Span) -> Option<&Type> {
        self.call_targets.get(&span)?.constructed_value.as_ref()
    }

    fn record_call_target(
        &mut self,
        span: Span,
        ty: Type,
        scheme: Option<&crate::TypeScheme>,
        explicit_inputs: StaticInputs,
        declared_receiver: Option<Type>,
        returned_value: Option<Shared<crate::context::ReturnedValue>>,
        structural_receiver: Option<Type>,
        constructed_value: Option<Type>,
        bound_member: Option<BoundMember>,
    ) {
        let previous = self.call_targets.get(&span);
        let agreed = if span.is_empty() || previous.is_some_and(|target| target.ty != ty) {
            StaticInputs::Unknown
        } else {
            previous.map_or(explicit_inputs, |target| target.explicit_inputs.min(explicit_inputs))
        };
        let same_rule = !span.is_empty() && (explicit_inputs != StaticInputs::Unknown || declared_receiver.is_some() || structural_receiver.is_some() || constructed_value.is_some())
            && previous.is_none_or(|previous| previous.ty == ty
                && previous.explicit_inputs == explicit_inputs
                && previous.declared_receiver == declared_receiver
                && previous.returned_value == returned_value
                && previous.structural_receiver == structural_receiver
                && previous.constructed_value == constructed_value);
        let declaration = scheme.and_then(|scheme| scheme.callable_source.clone()).filter(|selected| !span.is_empty()
            && previous.is_none_or(|target| {
                target.ty == ty
                    && target.declaration.as_ref().is_some_and(|prev| {
                        prev.0 == selected.0
                            && (std::ptr::eq(&*prev.1, &*selected.1)
                                || prev.1 == selected.1)
                    })
            }));
        let inherited_scoped_inputs = scheme.and_then(|scheme| scheme.inherited_scoped_inputs.as_ref())
            .filter(|slots| !span.is_empty() && previous.is_none_or(|target| {
                target.ty == ty && target.inherited_scoped_inputs.as_ref() == Some(*slots)
            })).cloned();
        let bound_member = bound_member.filter(|selected| !span.is_empty()
            && previous.is_none_or(|target| target.ty == ty && target.bound_member.as_ref() == Some(selected)));
        let logical_axiom = scheme.is_some_and(|s| s.is_logical_axiom)
            && !span.is_empty()
            && previous.is_none_or(|target| target.ty == ty && target.logical_axiom);
        let comparison_assertion = scheme.is_some_and(|s| s.builtin_comparison_assertion)
            && !span.is_empty()
            && previous.is_none_or(|target| target.ty == ty && target.comparison_assertion);
        let builtin_value_observer = !span.is_empty()
            && scheme.is_some_and(|s| s.builtin_value_observer && s.callable_source.is_none())
            && previous.is_none_or(|target| target.ty == ty && target.builtin_value_observer);
        self.call_targets.insert(span, CallTarget {
            unsafe_name: previous.and_then(|selected| selected.unsafe_name.clone()),
            ty,
            declaration,
            inherited_scoped_inputs,
            explicit_inputs: agreed,
            declared_receiver: same_rule.then_some(declared_receiver).flatten(),
            consuming_source_receiver: None,
            projection_receiver: None,
            returned_value: same_rule.then_some(returned_value).flatten(),
            structural_receiver: same_rule.then_some(structural_receiver).flatten(),
            constructed_value: same_rule.then_some(constructed_value).flatten(),
            bound_member,
            logical_axiom,
            comparison_assertion,
            builtin_value_observer,
        });
    }

    pub(crate) fn projection_receiver(&self, span: Span) -> Option<&Type> {
        self.call_targets.get(&span)?.projection_receiver.as_ref()
    }

    pub(crate) fn callable_declaration(&self, span: Span) -> Option<&CallableDeclaration> {
        self.call_targets.get(&span)?.declaration.as_ref()
    }

    pub(crate) fn inherited_scoped_inputs(&self, span: Span) -> Option<&verum_ast::source_signature::ScopedBorrowOperands> {
        self.call_targets.get(&span)?.inherited_scoped_inputs.as_deref()
    }

    fn record_callable_safety(&mut self, span: Span, scheme: &crate::TypeScheme) {
        if let Some(name) = scheme.unsafe_callable_name()
            && let Some(target) = self.call_targets.get_mut(&span)
        {
            target.unsafe_name = Some(name.clone());
        }
    }

    pub(crate) fn unsafe_callable_name(&self, span: Span) -> Option<&Text> {
        self.call_targets.get(&span)?.unsafe_name.as_ref()
    }

    pub(crate) fn bound_member(&self, span: Span) -> Option<&BoundMember> {
        self.call_targets.get(&span)?.bound_member.as_ref()
    }

    pub(crate) fn builtin_value_observer_input(&self, span: Span) -> Option<&Type> {
        let selected = self.call_targets.get(&span)?;
        let Type::Function { params, return_type, contexts, .. } = &selected.ty else {
            return None;
        };
        let [input] = params.as_slice() else { return None };
        (selected.builtin_value_observer
            && **return_type == Type::Unit
            && contexts.as_ref().is_none_or(|items| items.is_empty()))
            .then_some(input)
    }

    pub(crate) fn is_comparison_assertion(&self, span: Span) -> bool {
        self.call_targets.get(&span).is_some_and(|target| target.comparison_assertion)
    }

    pub(crate) fn is_logical_axiom_call(&self, span: Span) -> bool {
        self.call_targets.get(&span).is_some_and(|target| target.logical_axiom)
    }

    /// Publish the checked bound back on the selected call. Computations that
    /// already carry observed properties keep those observations.
    pub(crate) fn publish_synchronous_call(&mut self, span: Span, declaration: &CallableDeclaration) {
        if let Some(target) = self.call_targets.get_mut(&span)
            && target.declaration.as_ref() == Some(declaration)
            && let Type::Function { property_requirement, properties: None, .. } = &mut target.ty
            && matches!(property_requirement, crate::computational_properties::PropertyRequirement::Unrestricted)
        {
            *property_requirement = crate::computational_properties::PropertyRequirement::source_callable(false);
        }
    }

    pub fn lookup_call_target(&self, span: Span) -> Maybe<&Type> {
        self.call_targets.get(&span).map(|target| &target.ty)
    }

    pub(crate) fn explicit_input_target(&self, span: Span) -> Maybe<&Type> {
        let target = self.call_targets.get(&span)?;
        (target.explicit_inputs != StaticInputs::Unknown).then_some(&target.ty)
    }

    pub(crate) fn synchronous_static_protocol_target(&self, span: Span) -> Option<&Type> {
        let target = self.call_targets.get(&span)?;
        (target.explicit_inputs == StaticInputs::SynchronousProtocol).then_some(&target.ty)
    }

    pub(crate) fn declared_receiver(&self, span: Span) -> Option<&Type> {
        self.call_targets.get(&span)?.declared_receiver.as_ref()
    }

    pub(crate) fn returned_value(&self, span: Span) -> Option<&Shared<crate::context::ReturnedValue>> {
        self.call_targets.get(&span)?.returned_value.as_ref()
    }

    pub(crate) fn register_map_literal(&mut self, span: Span, owner: Type) {
        if !span.is_empty() {
            self.map_literal_types.insert(span, owner);
        }
    }

    /// Materialization uses the type of the value before an implicit borrow
    /// or protocol conversion. Other expressions have their usual type.
    pub fn lookup_operation_type(&self, span: Span) -> Maybe<&Type> {
        self.map_literal_types.get(&span).or_else(|| self.lookup_expr(span))
    }

    /// Register the type of an expression
    ///
    /// # Arguments
    ///
    /// * `span` - The span of the expression in the source code
    /// * `ty` - The inferred type of the expression
    ///
    /// # Example
    ///
    /// ```ignore
    /// // During type checking of: x + 1
    /// registry.register_expr(plus_expr.span, Type::Int);
    /// ```
    pub fn register_expr(&mut self, span: Span, ty: Type) {
        self.expr_types.insert(span, ty);
    }

    /// Register the type of a variable (parameter or local)
    ///
    /// # Arguments
    ///
    /// * `span` - The span of the variable declaration
    /// * `name` - The name of the variable
    /// * `ty` - The inferred type of the variable
    ///
    /// # Example
    ///
    /// ```ignore
    /// // During type checking of: fn foo(x: Int, y: Float) -> Bool
    /// registry.register_var(x_param.span, "x".into(), Type::Int);
    /// registry.register_var(y_param.span, "y".into(), Type::Float);
    /// ```
    pub fn register_var(&mut self, span: Span, name: Text, ty: Type) {
        self.var_types.insert((span, name), ty);
    }

    /// Register the return type of a function
    ///
    /// # Arguments
    ///
    /// * `span` - The span of the function declaration
    /// * `ty` - The inferred return type
    ///
    /// # Example
    ///
    /// ```ignore
    /// // During type checking of: fn foo() -> Int { 42 }
    /// registry.register_func_return(func.span, Type::Int);
    /// ```
    pub fn register_func_return(&mut self, span: Span, ty: Type) {
        self.func_return_types.insert(span, ty);
    }

    /// Lookup the type of an expression
    ///
    /// # Arguments
    ///
    /// * `span` - The span of the expression to lookup
    ///
    /// # Returns
    ///
    /// The inferred type if registered, or `Maybe::None` if not found
    ///
    /// # Example
    ///
    /// ```ignore
    /// // During codegen of: x + 1
    /// if let Some(ty) = registry.lookup_expr(plus_expr.span) {
    ///  let llvm_ty = translate_type(ty);
    ///  // Generate code with correct type
    /// }
    /// ```
    pub fn lookup_expr(&self, span: Span) -> Maybe<&Type> {
        self.expr_types.get(&span)
    }

    /// Lookup the type of a variable
    ///
    /// # Arguments
    ///
    /// * `span` - The span of the variable declaration
    /// * `name` - The name of the variable
    ///
    /// # Returns
    ///
    /// The inferred type if registered, or `Maybe::None` if not found
    ///
    /// # Example
    ///
    /// ```ignore
    /// // During codegen of function parameter x
    /// if let Some(ty) = registry.lookup_var(x_param.span, "x") {
    ///  let llvm_ty = translate_type(ty);
    ///  // Generate parameter with correct type
    /// }
    /// ```
    pub fn lookup_var(&self, span: Span, name: &Text) -> Maybe<&Type> {
        self.var_types.get(&(span, name.clone()))
    }

    /// Lookup the return type of a function
    ///
    /// # Arguments
    ///
    /// * `span` - The span of the function declaration
    ///
    /// # Returns
    ///
    /// The inferred return type if registered, or `Maybe::None` if not found
    ///
    /// # Example
    ///
    /// ```ignore
    /// // During codegen of function
    /// if let Some(ret_ty) = registry.lookup_func_return(func.span) {
    ///  let llvm_ret_ty = translate_type(ret_ty);
    ///  // Create function with correct return type
    /// }
    /// ```
    pub fn lookup_func_return(&self, span: Span) -> Maybe<&Type> {
        self.func_return_types.get(&span)
    }

    /// Get statistics about the registry
    ///
    /// Returns (expr_count, var_count, func_count)
    ///
    /// # Example
    ///
    /// ```ignore
    /// let (exprs, vars, funcs) = registry.stats();
    /// println!("Registry: {} exprs, {} vars, {} funcs", exprs, vars, funcs);
    /// ```
    pub fn stats(&self) -> (usize, usize, usize) {
        (
            self.expr_types.len(),
            self.var_types.len(),
            self.func_return_types.len(),
        )
    }

    /// Clear all registered types
    ///
    /// This is useful for testing or when processing multiple modules
    /// that should not share type information.
    pub fn clear(&mut self) {
        self.integer_dispatch_inputs.clear();
        self.expr_types.clear();
        self.map_literal_types.clear();
        self.call_targets.clear();
        self.context_providers.clear();
        self.consuming_receivers.clear();
        self.projected_writes.clear();
        self.array_elements.clear();
        self.checked_pure_write_bodies.clear();
        self.reduced_closure_outputs.clear();
        self.var_types.clear();
        self.func_return_types.clear();
    }

    /// Apply a unifier's substitution to all types in the registry
    ///
    /// This resolves type variables to their concrete types after type checking
    /// is complete. This is important for codegen which needs fully resolved types.
    ///
    /// # Arguments
    ///
    /// * `unifier` - The unifier containing the accumulated substitutions
    pub fn apply_substitution(&mut self, unifier: &crate::unify::Unifier) {
        for selected in self.context_providers.values_mut().flatten() {
            selected.receiver = unifier.apply(&selected.receiver);
        }
        for inputs in self.integer_dispatch_inputs.values_mut().flatten() {
            for ty in inputs { *ty = unifier.apply(ty); }
        }
        for target in self.call_targets.values_mut() {
            target.ty = unifier.apply(&target.ty);
            if let Some(value) = &mut target.constructed_value { *value = unifier.apply(value); }
            if let Some(member) = &mut target.bound_member {
                member.receiver = unifier.apply(&member.receiver);
                for argument in &mut member.arguments { *argument = unifier.apply(argument); }
            }
        }
        // Apply substitution to all expression types
        for ty in self.expr_types.values_mut().chain(self.map_literal_types.values_mut()) {
            *ty = unifier.apply(ty);
        }

        // Apply substitution to all variable types
        for ty in self.var_types.values_mut() {
            *ty = unifier.apply(ty);
        }

        // Apply substitution to all function return types
        for ty in self.func_return_types.values_mut() {
            *ty = unifier.apply(ty);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use verum_ast::span::Span;
    use verum_common::FileId;

    #[test]
    fn test_basic_registration_and_lookup() {
        let mut registry = TypeRegistry::new();

        let span1 = Span::new(0, 10, FileId::dummy());
        let span2 = Span::new(10, 20, FileId::dummy());

        // Register expression types
        registry.register_expr(span1, Type::Int);
        registry.register_expr(span2, Type::Bool);

        // Lookup
        assert!(matches!(
            registry.lookup_expr(span1),
            Maybe::Some(&Type::Int)
        ));
        assert!(matches!(
            registry.lookup_expr(span2),
            Maybe::Some(&Type::Bool)
        ));

        // Not found
        let span3 = Span::new(20, 30, FileId::dummy());
        assert!(matches!(registry.lookup_expr(span3), Maybe::None));
    }

    #[test]
    fn test_variable_registration() {
        let mut registry = TypeRegistry::new();

        let span = Span::new(0, 10, FileId::dummy());
        let name = Text::from("x");

        registry.register_var(span, name.clone(), Type::Float);

        assert!(matches!(
            registry.lookup_var(span, &name),
            Maybe::Some(&Type::Float)
        ));

        // Different name at same span
        let other_name = Text::from("y");
        assert!(matches!(
            registry.lookup_var(span, &other_name),
            Maybe::None
        ));
    }

    #[test]
    fn test_function_return_types() {
        let mut registry = TypeRegistry::new();

        let span = Span::new(0, 100, FileId::dummy());
        registry.register_func_return(span, Type::Unit);

        assert!(matches!(
            registry.lookup_func_return(span),
            Maybe::Some(&Type::Unit)
        ));
    }

    #[test]
    fn test_stats() {
        let mut registry = TypeRegistry::new();

        let span1 = Span::new(0, 10, FileId::dummy());
        let span2 = Span::new(10, 20, FileId::dummy());

        registry.register_expr(span1, Type::Int);
        registry.register_var(span2, Text::from("x"), Type::Bool);
        registry.register_func_return(span1, Type::Unit);

        let (exprs, vars, funcs) = registry.stats();
        assert_eq!(exprs, 1);
        assert_eq!(vars, 1);
        assert_eq!(funcs, 1);
    }

    #[test]
    fn test_clear() {
        let mut registry = TypeRegistry::new();

        let span = Span::new(0, 10, FileId::dummy());
        registry.register_expr(span, Type::Int);

        assert!(matches!(registry.lookup_expr(span), Maybe::Some(_)));

        registry.clear();

        assert!(matches!(registry.lookup_expr(span), Maybe::None));
        assert_eq!(registry.stats(), (0, 0, 0));
    }
}
