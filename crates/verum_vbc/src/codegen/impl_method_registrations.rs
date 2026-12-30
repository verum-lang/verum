use super::{CodegenError, CodegenErrorKind, CodegenResult, FunctionId, FunctionInfo, VbcCodegen};
use crate::mono::{TypeSubstitution, match_declared_types};
use crate::types::TypeRef;
use verum_ast::Span;

pub(super) struct ImplMethodRegistration {
    pub id: FunctionId,
    pub linkage: String,
    pub receiver: Option<TypeRef>,
    pub declaration: Span,
}

impl VbcCodegen {
    /// Bind a default's associated call to the exact implementation of the
    /// protocol slot in the caller's receiver and protocol argument space.
    pub(super) fn default_static_implementation(
        &mut self,
        member: &super::protocol_results::ProtocolMethod,
        name: &verum_ast::Ident,
    ) -> CodegenResult<(FunctionInfo, Vec<TypeRef>)> {
        let invalid = || {
            CodegenError::with_span(
                CodegenErrorKind::InvalidSourceSignature(format!(
                    "Self.{} has no unique declared protocol implementation",
                    name.name
                )),
                name.span,
            )
        };
        let receiver = self
            .current_impl_receiver
            .as_ref()
            .filter(|receiver| receiver.semantic)
            .map(|receiver| receiver.ty.clone())
            .ok_or_else(invalid)?;
        let owner = receiver.base_type_id().ok_or_else(invalid)?;
        let owner = if let Some(scalar) = self
            .ctx
            .current_impl_type_name
            .as_deref()
            .filter(|name| crate::types::TypeId::from_well_known_scalar_name(name) == Some(owner))
        {
            self.types.iter().find(|ty| {
                ty.id == owner
                    && self
                        .ctx
                        .strings
                        .get(ty.name.0 as usize)
                        .is_some_and(|name| name == scalar)
            })
        } else {
            self.type_by_id(owner)
        }
        .ok_or_else(invalid)?;
        let arguments = match &member.application {
            TypeRef::Concrete(_) => &[][..],
            TypeRef::Instantiated { args, .. } => args.as_slice(),
            _ => return Err(invalid()),
        };
        let rows: Vec<_> = owner
            .protocols
            .iter()
            .filter(|row| row.protocol.0 == member.owner.0)
            .map(|row| {
                (
                    row.source_implementation.clone(),
                    row.methods.get(member.slot as usize).copied(),
                )
            })
            .collect();
        let mut selected: Option<(FunctionInfo, Vec<TypeRef>)> = None;
        for (source, slot) in rows {
            let source = source.ok_or_else(invalid)?;
            if self
                .proven_member_bounds(&source, &receiver, member.owner, arguments)?
                .is_none()
            {
                continue;
            }
            let id = FunctionId(slot.filter(|id| *id != u32::MAX).ok_or_else(invalid)?);
            let function = self
                .ctx
                .lookup_function_by_id(id)
                .filter(|info| info.has_source_body)
                .ok_or_else(invalid)?;
            let descriptor = self.declared_callable_descriptors.get(&id).ok_or_else(invalid)?;
            let signature = descriptor.source_signature.as_deref().ok_or_else(invalid)?;
            if signature.name.name != name.name || signature.is_method() {
                return Err(invalid());
            }
            if self.default_method_origins.get(&id).and_then(|origin| origin.application.protocol) != Some(member.owner) {
                let declaration = source.declaration_ref().map_err(|_| invalid())?;
                if descriptor
                    .origin_module
                    .and_then(|id| self.ctx.strings.get(id.0 as usize))
                    .map(String::as_str)
                    != Some(source.origin_module())
                    || !declaration.items.iter().any(|item| {
                        matches!(&item.kind,
                        verum_ast::decl::ImplItemKind::Function(declared) if declared == signature)
                    })
                {
                    return Err(invalid());
                }
            }
            let mut bindings = TypeSubstitution::empty();
            self.bind_static_receiver_declaration(function, &receiver, &mut bindings)
                .ok_or_else(invalid)?;
            let Some(TypeRef::Function {
                params, return_type, ..
            }) = function.callable_signature.as_ref()
            else {
                return Err(invalid());
            };
            if params.len() != member.inputs.len()
                || !params.iter().zip(&member.inputs).all(|(pattern, actual)| {
                    self.bind_source_declaration(pattern, actual, &mut bindings)
                })
                || !self.bind_source_declaration(return_type, &member.output, &mut bindings)
            {
                return Err(invalid());
            }
            let witnesses = function
                .type_param_ids
                .iter()
                .map(|id| bindings.get(*id).cloned())
                .collect::<Option<Vec<_>>>()
                .ok_or_else(invalid)?;
            if selected
                .as_ref()
                .is_some_and(|(prior, args)| prior.id != id || args != &witnesses)
            {
                return Err(invalid());
            }
            selected = Some((function.clone(), witnesses));
        }
        selected.ok_or_else(invalid)
    }

    /// Sibling methods may share both name and operand types while implementing
    /// different protocols. Their source declaration chooses the operator body.
    pub(super) fn declared_operator_linkage(
        &self, family: &str, receiver: &TypeRef, operand: Option<&TypeRef>, protocol: &str, member: &str,
    ) -> CodegenResult<Option<String>> {
        let receiver = crate::receiver_methods::pointee(receiver);
        if let Some(methods) = self.impl_method_registrations.get(family).filter(|rows| rows.len() > 1) {
            let Some(owner) = receiver.base_type_id().and_then(|id| self.type_by_id(id)) else { return Ok(None) };
            let Some(protocol_id) = self.nominal_type_id(protocol) else { return Ok(None) };
            let mut selected = None;
            for row in owner.protocols.iter().filter(|row| row.protocol.0 == protocol_id.0) {
                let Some(source) = &row.source_implementation else { continue };
                let source = source.declaration_ref().map_err(|error| CodegenError::internal(error.to_string()))?;
                for item in &source.items {
                    let verum_ast::decl::ImplItemKind::Function(function) = &item.kind else { continue };
                    if function.name.as_str() != member { continue; }
                    for method in methods.iter().filter(|method| method.declaration == function.span) {
                        let Some(pattern) = &method.receiver else { continue };
                        let mut bindings = TypeSubstitution::empty();
                        if !match_declared_types(pattern, receiver, &mut bindings) { continue; }
                        if let Some(actual) = operand
                            && let Some(input) = self.ctx.semantic_fn_params.get(&method.id)
                                .and_then(|params| params.get(1)).and_then(Option::as_ref)
                            && !match_declared_types(input, actual, &mut bindings)
                        { continue; }
                        if selected.is_some_and(|previous: &ImplMethodRegistration| previous.id != method.id) {
                            return Err(CodegenError::with_span(CodegenErrorKind::InvalidSourceSignature(
                                format!("overloaded operator `{member}` has competing applicable implementations")
                            ), function.span));
                        }
                        selected = Some(method);
                    }
                }
            }
            return Ok(selected.map(|method| method.linkage.clone()));
        }
        // Imported overloaded operator families (e.g. `Instant.sub` for `Sub<Duration>`
        // and `Instant.sub#impl2` for `Sub<Instant>`) are not in `impl_method_registrations`,
        // which only records locally compiled impls. Select uniquely from `#implN`
        // siblings using their retained semantic parameter declarations, filtered by
        // the operator's declared protocol so sibling protocols (e.g. `Ord.gt` vs
        // blanket `PartialOrd.gt`) never collide while same-protocol overloads still compete.
        if self.ctx.lookup_function(&format!("{family}#impl2")).is_none() {
            return Ok(None);
        }
        let protocol_id = self.nominal_type_id(protocol);
        let owner_base_id = receiver.base_type_id();
        let belongs_to_protocol = |candidate_id: FunctionId| -> bool {
            let Some(wanted) = protocol_id else {
                return true;
            };
            if let Some(owner_proto) = self
                .default_method_origins
                .get(&candidate_id)
                .and_then(|origin| origin.application.protocol)
            {
                return owner_proto.0 == wanted.0;
            }
            let Some(base_id) = owner_base_id else {
                return true;
            };
            let mut bound_in_any_protocol = false;
            let mut bound_in_wanted = false;
            let candidate_scope = self
                .declared_callable_descriptors
                .get(&candidate_id)
                .and_then(|desc| desc.source_definition)
                .and_then(|def| def.implementation_scope);
            let mut scope_in_any_protocol = false;
            let mut scope_in_wanted = false;
            for desc in self.types.iter().filter(|ty| ty.id == base_id) {
                for row in &desc.protocols {
                    if row.methods.contains(&candidate_id.0) {
                        bound_in_any_protocol = true;
                        if row.protocol.0 == wanted.0 {
                            bound_in_wanted = true;
                        }
                    }
                    if let Some(scope) = candidate_scope
                        && row.application.as_ref().is_some_and(|app| app.scope == scope)
                    {
                        scope_in_any_protocol = true;
                        if row.protocol.0 == wanted.0 {
                            scope_in_wanted = true;
                        }
                    }
                }
            }
            if bound_in_any_protocol {
                return bound_in_wanted;
            }
            if scope_in_any_protocol {
                return scope_in_wanted;
            }
            true
        };
        let mut selected: Option<(FunctionId, String)> = None;
        let mut key = family.to_owned();
        let mut n = 1u32;
        loop {
            match self.ctx.lookup_function(&key) {
                Some(candidate) => {
                    if !belongs_to_protocol(candidate.id) {
                        n += 1;
                        key = format!("{family}#impl{n}");
                        continue;
                    }
                    if let Some(params) = self.ctx.semantic_fn_params.get(&candidate.id)
                        && let Some(Some(self_param)) = params.first()
                    {
                        let mut self_pattern = self_param;
                        while let TypeRef::Reference { inner, .. } = self_pattern {
                            self_pattern = inner;
                        }
                        let mut bindings = TypeSubstitution::empty();
                        let receiver_matches = match_declared_types(self_pattern, receiver, &mut bindings);
                        let operand_matches = match (operand, params.get(1).and_then(Option::as_ref)) {
                            (Some(actual), Some(input)) => {
                                let mut input_pattern = input;
                                let mut actual_val = actual;
                                if let TypeRef::Reference { inner, .. } = input_pattern
                                    && !matches!(actual_val, TypeRef::Reference { .. })
                                {
                                    input_pattern = inner;
                                }
                                if let TypeRef::Reference { inner, .. } = actual_val
                                    && !matches!(input_pattern, TypeRef::Reference { .. })
                                {
                                    actual_val = inner;
                                }
                                match_declared_types(input_pattern, actual_val, &mut bindings)
                            }
                            (None, _) => true,
                            (Some(_), None) => false,
                        };
                        if receiver_matches && operand_matches {
                            if let Some((prev_id, _)) = &selected
                                && *prev_id != candidate.id
                            {
                                return Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                                    format!("overloaded operator `{member}` has competing applicable implementations"),
                                )));
                            }
                            selected = Some((candidate.id, key.clone()));
                        }
                    }
                }
                None if n > 1 => break,
                None => {}
            }
            n += 1;
            key = format!("{family}#impl{n}");
        }
        Ok(selected.map(|(_, linkage)| linkage))
    }

    /// Slot order supplies the linkage spelling. Source location and the
    /// declared receiver identify the body, including a deferred default.
    pub(super) fn registered_impl_body(
        &self,
        family: &str,
        source: &verum_ast::FunctionDecl,
    ) -> CodegenResult<Option<(String, FunctionInfo)>> {
        let Some(methods) = self.impl_method_registrations.get(family) else {
            return Ok(None);
        };
        if methods.is_empty() {
            return Ok(None);
        }
        let receiver = self
            .current_impl_receiver
            .as_ref()
            .map(|witness| &witness.ty);
        if methods.len() == 1 {
            let method = &methods[0];
            if method.declaration == source.span
                && method.receiver.as_ref() == receiver
                && let Some(info) = self
                    .ctx
                    .lookup_function(&method.linkage)
                    .filter(|info| info.id == method.id)
                    .or_else(|| self.ctx.lookup_function_by_id(method.id))
            {
                return Ok(Some((method.linkage.clone(), info.clone())));
            }
            return Ok(None);
        }
        let mut candidates = methods.iter().filter(|method| {
            method.declaration == source.span && method.receiver.as_ref() == receiver
        });
        let invalid = || {
            CodegenError::with_span(
                CodegenErrorKind::InvalidSourceSignature(format!(
                    "method body has no unique declaration for {family}"
                )),
                source.span,
            )
        };
        let first = candidates.next().ok_or_else(invalid)?;
        let method = if candidates.next().is_some() {
            let signature = verum_ast::source_signature::capture_source_signature(source, true)
                .map_err(|error| {
                    CodegenError::with_span(
                        CodegenErrorKind::InvalidSourceSignature(error.into_string()),
                        source.span,
                    )
                })?;
            let scope = self.current_impl_definition.and_then(|definition| definition.implementation_scope);
            let mut exact = methods.iter().filter(|method| {
                method.declaration == source.span && method.receiver.as_ref() == receiver
                    && self.declared_callable_descriptors.get(&method.id).is_some_and(|descriptor|
                        descriptor.source_signature.as_deref() == Some(&signature) &&
                        scope.is_none_or(|scope| descriptor.source_definition.and_then(|d| d.implementation_scope) == Some(scope)))
            });
            let method = exact.next().ok_or_else(invalid)?;
            if exact.next().is_some() {
                return Err(invalid());
            }
            method
        } else {
            first
        };
        let info = self
            .ctx
            .lookup_function(&method.linkage)
            .filter(|info| info.id == method.id)
            .or_else(|| self.ctx.lookup_function_by_id(method.id))
            .ok_or_else(invalid)?;
        Ok(Some((method.linkage.clone(), info.clone())))
    }

    /// An override for another specialization does not supply this receiver's
    /// default. Imported methods retain their declared self formal in the
    /// receiving module's type space.
    pub(super) fn impl_method_for_receiver(
        &self,
        family: &str,
        receiver: &TypeRef,
        scope: Option<[u8; 32]>,
    ) -> Option<FunctionId> {
        let in_application = |id| scope.is_none_or(|scope|
            self.declared_callable_descriptors.get(&id).and_then(|method| method.source_definition)
                .and_then(|definition| definition.implementation_scope) == Some(scope));
        if let Some(methods) = self.impl_method_registrations.get(family) {
            return methods
                .iter()
                .find(|method| {
                    in_application(method.id) && method.receiver.as_ref().is_some_and(|pattern| {
                        match_declared_types(pattern, receiver, &mut TypeSubstitution::empty())
                    })
                })
                .map(|method| method.id);
        }
        let imported = self.ctx.lookup_function(family)?;
        // Reject local or unimported stage stubs so local defaults still
        // materialize and local protocol slots defer until body compilation,
        // while admitting foreign imported stage stubs from a frozen
        // bootstrap snapshot whose descriptor lives outside `unit_module_paths`.
        let is_local_or_unimported_stub = crate::stub_ranges::is_stub_id(imported.id.0)
            && !self
                .declared_callable_descriptors
                .get(&imported.id)
                .is_some_and(|desc| {
                    desc.origin_module
                        .and_then(|sid| self.ctx.strings.get(sid.0 as usize))
                        .is_some_and(|owner| !self.unit_module_paths.contains(owner.as_str()))
                });
        if is_local_or_unimported_stub || !in_application(imported.id) {
            return None;
        }
        if !matches!(receiver, TypeRef::Instantiated { .. }) {
            return Some(imported.id);
        }
        if imported.param_names.first().map(String::as_str) != Some("self") {
            return None;
        }
        let mut pattern = self
            .ctx
            .semantic_fn_params
            .get(&imported.id)?
            .first()?
            .as_ref()?;
        while let TypeRef::Reference { inner, .. } = pattern {
            pattern = inner;
        }
        match_declared_types(pattern, receiver, &mut TypeSubstitution::empty())
            .then_some(imported.id)
    }

    pub(super) fn bind_deferred_protocol_slots(&mut self) {
        let pending = std::mem::take(&mut self.pending_protocol_method_slots);
        let resolved: std::collections::HashMap<_, Vec<_>> = pending
            .into_iter()
            .map(|(source, (scope, slots))| {
                let ids = slots
                    .into_iter()
                    .filter_map(|(slot, family, receiver)| {
                        self.impl_method_for_receiver(&family, &receiver, scope)
                            .map(|id| (slot, id.0))
                    })
                    .collect();
                (source, ids)
            })
            .collect();
        let has_local_callable = |id: &u32| {
            *id != u32::MAX
                && !crate::stub_ranges::is_stub_id(*id)
                && self.declared_callable_descriptors.contains_key(&FunctionId(*id))
        };
        // Stage IDs are only a namespace. A forward and the body replacing
        // it must witness the very same source definition and receiver.
        let proves_replacement = |row: &crate::types::ProtocolImpl, before, after| {
            let Some(head) = &row.application else { return false };
            let Some(previous) = self.declared_callable_descriptors.get(&FunctionId(before)) else { return false };
            let Some(local) = self.declared_callable_descriptors.get(&FunctionId(after)) else { return false };
            previous.has_source_body && local.has_source_body
                && previous.source_definition.is_some_and(|identity| {
                    identity.implementation_scope == Some(head.scope)
                        && local.source_definition == Some(identity)
                })
                && previous.origin_module == local.origin_module
                && previous.parent_type == local.parent_type
                && previous.declaration_identity.is_some()
                && previous.declaration_identity == local.declaration_identity
                && previous.source_receiver.is_some()
                && previous.source_receiver == local.source_receiver
                && previous.source_signature.is_some()
                && previous.source_signature == local.source_signature
        };
        for ty in &mut self.types {
            if !resolved.is_empty() {
                for implementation in &mut ty.protocols {
                    let Some(slots) = implementation
                        .source_implementation
                        .as_ref()
                        .and_then(|source| resolved.get(source))
                    else {
                        continue;
                    };
                    for &(slot, id) in slots {
                        if let Some(method) = implementation.methods.get_mut(slot)
                            && *method == u32::MAX
                        {
                            *method = id;
                        }
                    }
                }
            }
            // Drop superseded bootstrap provisional rows before default-method
            // bodies resolve `Self.<method>` against `owner.protocols`.
            super::protocol_attachments::prune_superseded_provisional_protocol_rows(
                ty,
                &has_local_callable,
                &proves_replacement,
            );
        }
    }
}
