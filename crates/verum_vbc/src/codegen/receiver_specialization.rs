use super::{CodegenError, CodegenErrorKind, CodegenResult, FunctionInfo, VbcCodegen};
use crate::receiver_methods::{pointee, select};
use crate::types::{ProtocolImpl, TypeId, TypeRef};
use super::protocol_results::MethodCall;
use verum_common::List;

pub(super) struct AppliedReceiverMethod {
    pub(super) function: crate::module::FunctionId,
    pub(super) owner: TypeRef,
    pub(super) output: TypeRef,
    pub(super) is_async: bool,
    protocol: TypeId,
    arguments: List<TypeRef>,
    source: verum_ast::source_implementation::AssociatedImplementationSource,
}

impl VbcCodegen {
    pub(super) fn declared_receiver_kind(&self, function: &FunctionInfo) -> Option<verum_ast::method_dispatch::ReceiverKind> {
        self.declared_callable_descriptors
            .get(&function.id)
            .and_then(|descriptor| descriptor.source_signature.as_deref())
            .map(verum_ast::method_dispatch::ReceiverKind::from_declaration)
    }

    pub(super) fn has_declared_method_receiver(&self, function: &FunctionInfo) -> CodegenResult<bool> {
        self.declared_receiver_kind(function).map(|role| role.meta().has_self)
            .ok_or_else(|| {
                CodegenError::new(CodegenErrorKind::InvalidSourceSignature(format!(
                    "missing declared receiver role for {:?}",
                    function.id
                )))
            })
    }
    /// Structural values retain their element and extent, while a descriptor
    /// catalogues their methods. Resolve that catalogue by kind and match its
    /// declared receiver; rendered array/slice names are not type evidence.
    pub(super) fn structural_receiver_method_key(
        &self,
        receiver: &TypeRef,
        method: &str,
        arity: usize,
        checked_source: Option<&(verum_common::Text, verum_ast::Span)>,
    ) -> CodegenResult<Option<String>> {
        let actual = pointee(receiver);
        let Some(kind) = actual.structural_receiver_kind() else { return Ok(None) };
        let mut selected: Option<(crate::module::FunctionId, String)> = None;
        let mut declared = false;
        for catalogue in self.types.iter().filter(|catalogue| catalogue.structural_method_kind() == Some(kind)) {
            let mut candidate_keys = Vec::new();
            if let Some(owner) = self.type_declaration_identity(catalogue) {
                // A synthesized structural catalogue can be registered under its
                // local name. It may supply a method only while that name still
                // denotes this exact descriptor in the caller's type table.
                if let Some(key) = self.registered_receiver_method(&owner, method).or_else(|| {
                    let name = self.ctx.strings.get(catalogue.name.0 as usize)?;
                    if self.type_name_to_id.get(name.as_str()) != Some(&catalogue.id) {
                        return None;
                    }
                    self.registered_receiver_method(name, method)
                }) {
                    candidate_keys.push(key);
                }
            }
            // Structural targets (`[T]`, `[T; N]`, tuples) may have impls
            // across multiple stdlib modules (e.g. `core.collections.slice.Slice.iter`),
            // while the catalogue descriptor carries a single `origin_module`.
            // When the catalogue's own owner misses, consult declared base keys
            // (deduped before `#implN` so `receiver_specialization` still orders
            // inherent vs protocol siblings cleanly).
            if candidate_keys.is_empty() {
                for descriptor in self.declared_callable_descriptors.values() {
                    if descriptor.parent_type != Some(catalogue.id) {
                        continue;
                    }
                    let Some(identity) = &descriptor.declaration_identity else {
                        continue;
                    };
                    if identity.lexical_parent.is_some()
                        || self.ctx.strings.get(identity.source_name.0 as usize).map(String::as_str)
                            != Some(method)
                    {
                        continue;
                    }
                    if let Some(key) = self.declared_callable_name(descriptor.id) {
                        let key = key.as_str();
                        let base = key.split_once("#impl").map_or(key, |(prefix, _)| prefix);
                        if !candidate_keys.iter().any(|existing| existing == base) {
                            candidate_keys.push(base.to_owned());
                        }
                    }
                }
            }
            for key in candidate_keys {
                let specialized = self.receiver_specialization(&key, Some(actual), arity, checked_source)?;
                let Some(function) = specialized.or_else(|| self.ctx.lookup_qualified_function(&key))
                else {
                    continue;
                };
                declared = true;
                if function.param_count != arity || !self.has_declared_method_receiver(function)? {
                    continue;
                }
                let Some(pattern) = self
                    .ctx
                    .semantic_fn_params
                    .get(&function.id)
                    .and_then(|parameters| parameters.first()?.as_ref())
                else {
                    return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                        format!("missing structural receiver declaration for {key}"),
                    )));
                };
                if !crate::mono::match_declared_types(
                    pointee(pattern),
                    actual,
                    &mut crate::mono::TypeSubstitution::empty(),
                ) {
                    continue;
                }
                if selected.as_ref().is_some_and(|(id, _)| *id != function.id) {
                    return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                        format!(
                            "receiver {actual:?} does not select a unique implementation of {method}"
                        ),
                    )));
                }
                selected = Some((function.id, key));
            }
        }
        if declared && selected.is_none() {
            return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                format!("no declared structural receiver of {method} matches {actual:?}"),
            )));
        }
        Ok(selected.map(|(_, key)| key))
    }

    /// The receiver is shared by every application of this protocol. Select
    /// its source implementation using the types of the ordinary operands.
    pub(super) fn applied_receiver_method(
        &self, family: &str, owner: &TypeRef, call: MethodCall<'_>, pinned: bool,
    ) -> CodegenResult<Option<AppliedReceiverMethod>> {
        let Some(descriptor) = owner.base_type_id().and_then(|id| self.type_by_id(id)) else { return Ok(None); };
        if descriptor.protocols.len() < 2 { return Ok(None); }
        let mut siblings = self.receiver_implementations(family).filter(|function|
            function.param_count == call.operands.len() + 1
                && function.param_names.first().is_some_and(|name| name == "self"));
        let (Some(first), Some(second)) = (siblings.next(), siblings.next()) else { return Ok(None); };
        let checked = pinned.then_some(first.id);
        let mut applications: List<(&FunctionInfo, &ProtocolImpl)> = List::new();
        let mut distinct = false;
        for function in [first, second].into_iter().chain(siblings) {
            let Some(scope) = self.declared_callable_descriptors.get(&function.id)
                .and_then(|method| method.source_definition)
                .and_then(|definition| definition.implementation_scope)
            else { return Ok(None); };
            let Some(row) = descriptor.protocols.iter().find(|row| row.methods.contains(&function.id.0)
                && row.application.as_ref().is_some_and(|applied| applied.scope == scope && !applied.arguments.is_empty()))
            else { return Ok(None); };
            if let Some((_, previous)) = applications.first() {
                if row.protocol != previous.protocol { return Ok(None); }
                distinct |= row.application.as_ref().map(|app| &app.arguments)
                    != previous.application.as_ref().map(|app| &app.arguments);
            }
            applications.push((function, row));
        }
        if !distinct { return Ok(None); }
        let invalid = |reason: &str| CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
            format!("{reason} protocol implementation matches the arguments of {family}")));
        let mut selected = None;
        for (function, row) in applications {
            // A contextual result can distinguish identical operand types.
            // Its checked declaration still has to accept these operands.
            if checked.is_some_and(|selected| selected != function.id) { continue; }
            let params = match &function.callable_signature {
                Some(TypeRef::Function { params, .. }) => std::borrow::Cow::Borrowed(params.as_slice()),
                _ => {
                    let Some(params) = self.ctx.semantic_fn_params.get(&function.id)
                        .and_then(|params| params.iter().cloned().collect::<Option<Vec<_>>>()) else { continue; };
                    std::borrow::Cow::Owned(params)
                }
            };
            let Some(mut bindings) = self.bind_source_call_operands(function, &params, Some(owner), call.explicit, call.operands, None, call.depth)
            else { continue; };
            if self.bind_overloaded_method_equations(function, row, &mut bindings).is_none() { continue; }
            let application = row.application.as_ref().expect("source-owned application");
            let Some(arguments) = application.arguments.iter().map(|arg|
                super::constructor_types::fully_bound(arg, &bindings).then(|| bindings.apply(arg).ok()).flatten()
            ).collect::<Option<List<_>>>() else { continue; };
            let output = match &function.callable_signature {
                Some(TypeRef::Function { return_type, .. }) => bindings.apply(return_type).ok(),
                // A default can call an explicit implementation before its body
                // has established an omitted result. The selected protocol slot
                // already declares that result in the caller's argument space.
                _ => self.forward_protocol_method_output(function, row, &arguments, owner, call),
            };
            let Some(output) = output else { continue; };
            if selected.is_some() { return Err(invalid("more than one")); }
            selected = Some((function, row, arguments, output));
        }
        let (function, row, arguments, output) = selected.ok_or_else(|| invalid("no"))?;
        let protocol = TypeId(row.protocol.0);
        let application = TypeRef::instantiated(protocol, arguments.iter().cloned());
        let mut remaining = crate::types::MAX_TYPE_REF_NODES;
        let output = self.applied_receiver_output(&output, owner, &application, 0, &mut remaining)?;
        let source = row.source_implementation.clone().ok_or_else(|| CodegenError::new(
            CodegenErrorKind::InvalidSourceSignature(format!("missing source of selected protocol implementation for {family}")),
        ))?;
        Ok(Some(AppliedReceiverMethod {
            function: function.id, owner: owner.clone(), output, is_async: function.is_async, protocol, arguments, source,
        }))
    }

    fn applied_receiver_output(
        &self, value: &TypeRef, owner: &TypeRef, application: &TypeRef, depth: usize, remaining: &mut usize,
    ) -> CodegenResult<TypeRef> {
        if depth >= crate::types::MAX_TYPE_REF_DEPTH || *remaining == 0 {
            return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature("protocol method result exceeds the type budget".into())));
        }
        *remaining -= 1;
        if let TypeRef::AssociatedProjection { base, qualifier: None, assoc, args } = value
            && base.as_ref() == owner && args.is_empty()
        {
            let target = self.bound_member_owner(List::from_single(application.clone().into()), owner, assoc)
                .and_then(|bound| match bound {
                    TypeRef::Instantiated { base, args } => self.projected_protocol_member(owner, base, &args, assoc),
                    TypeRef::Concrete(protocol) => self.projected_protocol_member(owner, protocol, &[], assoc),
                    _ => None,
                });
            return target.ok_or_else(|| CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                format!("missing declared equation for protocol method result Self.{assoc}"))));
        }
        super::type_equalities::map_children(value, 0, &mut |child, binders| {
            if binders == 0 { self.applied_receiver_output(child, owner, application, depth + 1, remaining) }
            else { Ok(child.clone()) }
        })
    }

    pub(super) fn prove_applied_receiver_method(
        &mut self, selected: &AppliedReceiverMethod, span: verum_ast::Span,
    ) -> CodegenResult<FunctionInfo> {
        if self.proven_member_bounds(&selected.source, &selected.owner, selected.protocol, &selected.arguments)?.is_none() {
            return Err(CodegenError::with_span(CodegenErrorKind::InvalidSourceSignature(
                "call operands do not prove the selected protocol implementation".into()), span));
        }
        self.ctx.lookup_function_by_id(selected.function).cloned()
            .ok_or_else(|| CodegenError::internal("selected protocol method has no function declaration"))
    }

    /// Sibling linkage slots identify bodies, but their ordinal says nothing
    /// about applicability. Match the declaration-owned self type in the
    /// caller's type space, including remapped archive parameter declarations.
    pub(super) fn receiver_specialization(
        &self,
        family: &str,
        receiver: Option<&TypeRef>,
        arity: usize,
        source: Option<&(verum_common::Text, verum_ast::Span)>,
    ) -> CodegenResult<Option<&FunctionInfo>> {
        self.receiver_role_specialization(family, receiver, arity, true, source)
    }

    pub(super) fn static_receiver_specialization(
        &self, family: &str, receiver: &TypeRef, arity: usize,
    ) -> CodegenResult<Option<&FunctionInfo>> {
        self.receiver_role_specialization(family, Some(receiver), arity, false, None)
    }

    pub(super) fn receiver_implementations<'s, 'k>(
        &'s self, family: &'k str,
    ) -> impl Iterator<Item = &'s FunctionInfo> + 'k where 's: 'k {
        self.ctx.functions.get(family).into_iter().chain(
            (2..).map_while(move |ordinal| self.ctx.functions.get(&format!("{family}#impl{ordinal}")))
        )
    }

    fn receiver_role_specialization(
        &self, family: &str, receiver: Option<&TypeRef>, arity: usize, takes_receiver: bool,
        source: Option<&(verum_common::Text, verum_ast::Span)>,
    ) -> CodegenResult<Option<&FunctionInfo>> {
        let actual = receiver.map(pointee);
        // A concrete self type need not distinguish siblings when their
        // *arities* already differ. The registry retains such implementations
        // under ordinal linkage, independently of the free-function arity keys.
        // Keep a checked call site and a compatible primary authoritative.
        let concrete_overload = source.is_none() && takes_receiver
            && matches!(actual, Some(TypeRef::Concrete(_)))
            && self.ctx.functions.get(family).is_some_and(|first| first.param_count != arity);
        let has_receiver_family = match actual {
            Some(TypeRef::Concrete(_)) => !takes_receiver || concrete_overload,
            Some(TypeRef::Instantiated { .. } | TypeRef::Array { .. } | TypeRef::Slice(_)) => true,
            _ => false,
        };
        if source.is_none() && !has_receiver_family { return Ok(None); }
        let mut siblings = self.receiver_implementations(family);
        let (Some(first), Some(second)) = (siblings.next(), siblings.next()) else {
            return Ok(None);
        };
        let siblings = [first, second].into_iter().chain(siblings);
        if let Some((owner, site)) = source {
            // The same receiver can implement several same-named methods.
            // The checked source location distinguishes their linkage slots.
            let member = family.rsplit('.').next().unwrap_or(family);
            let mut matches = siblings.filter(|candidate| {
                let Some(descriptor) = self.declared_callable_descriptors.get(&candidate.id) else {
                    return false;
                };
                let origin = descriptor.origin_module.and_then(|id| self.ctx.strings.get(id.0 as usize));
                candidate.param_count == arity && origin.is_some_and(|name| name.as_str() == owner.as_str())
                    && descriptor.source_signature.as_deref().is_some_and(|signature|
                        signature.is_method() && signature.name.as_str() == member
                        && signature.span.start == site.start && signature.span.end == site.end)
            });
            return match (matches.next(), matches.next()) {
                (Some(selected), None) => Ok(Some(selected)),
                _ => Err(CodegenError::with_span(CodegenErrorKind::InvalidSourceSignature(
                    format!("no unique implementation of {family} at the checked declaration in {owner}"),
                ), *site)),
            };
        }
        let Some(actual) = actual else { return Ok(None); };
        let has_local_impls = self
            .impl_method_registrations
            .get(family)
            .is_some_and(|rows| !rows.is_empty());
        let mut candidates = verum_common::List::new();
        for candidate in siblings.filter(|candidate| {
            candidate.param_count == arity
                && !(has_local_impls && crate::stub_ranges::is_stub_id(candidate.id.0))
        }) {
            if self.has_declared_method_receiver(candidate)? != takes_receiver {
                continue;
            }
            let pattern = if takes_receiver { self
                .ctx
                .semantic_fn_params
                .get(&candidate.id)
                .and_then(|params| params.first()?.as_ref())
            } else { self.declared_callable_descriptors.get(&candidate.id)
                .and_then(|descriptor| descriptor.source_receiver.as_ref()) };
            candidates.push((candidate.id, candidate, pattern));
        }
        if concrete_overload {
            let mut selected = None;
            for (id, function, pattern) in candidates {
                if pattern.map(pointee) != Some(actual) {
                    continue;
                }
                if selected.is_some_and(|prior: &FunctionInfo| prior.id != id) {
                    return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                        format!("no unique implementation of {family} for {actual:?} at arity {arity}"),
                    )));
                }
                selected = Some(function);
            }
            return Ok(selected);
        }
        select(family, actual, candidates.into_iter())
            .map_err(|message| CodegenError::new(CodegenErrorKind::InvalidSourceSignature(message)))
    }
}
