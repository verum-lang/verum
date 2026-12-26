use super::TypeChecker;
use crate::ty::{RecordReceiver, Type};
use crate::{Result, TypeError};
use verum_ast::source_signature::ScopedBorrowOperands;
use verum_ast::{Pattern, PatternKind, Span, source_signature};
use verum_common::{List, Text};

pub(super) fn invalid((span, message): (Span, Text)) -> TypeError {
    TypeError::OtherWithCodeSpanned { code: "E312".into(), msg: message, span }
}

impl TypeChecker {
    /// The selected body may return a loan, so it cannot scope its own
    /// receiver. Bound only the stores of an argument-free call on an
    /// ordinary owned place. Unknown pre-call payloads stay unknown.
    pub(super) fn archived_lending_write(
        &self, span: Span, place: &verum_ast::Expr, actual: &Type, result: &Type,
    ) -> Option<()> {
        let Type::Reference { mutable: false, inner } = result else { return None };
        if self.source_type_registration.checking_callable_evidence
            || self.type_registry.bound_member(span).is_some()
            || !matches!(&place.kind, verum_ast::ExprKind::Path(path) if path.as_ident().is_some())
            || self.deref_adjustments.contains_key(&place.span)
            || !matches!(self.type_registry.lookup_call_target(span)?, Type::Function { contexts, params, .. }
                if params.is_empty() && contexts.as_ref().is_none_or(|c| c.is_empty()))
        {
            return None;
        }
        let (owner, method) = self.type_registry.callable_declaration(span)?;
        let receiver = self.unifier.apply(actual);
        let (parent, [payload]) = self.conversion_nominal_head(&receiver)? else { return None };
        if method.body.is_some() || !self.protocol_dispatch_type_is_known(&receiver)
            || self.unifier.apply(self.type_registry.projection_receiver(span)?) != receiver
            || self.unifier.apply(inner) != *payload
        {
            return None;
        }
        let meta = self.core_metadata.as_ref()?;
        let name = verum_common::qualified_name::qualify_module_name(&parent, &method.name.name);
        let decl = meta.get_function(name.as_str())?;
        if meta.version() != crate::core_metadata::CORE_METADATA_VERSION
            || decl.name != name || decl.parent_type.as_ref() != Some(&parent)
            || decl.source_signature.as_deref() != Some(method)
            || decl.origin_module_path.as_ref().unwrap_or(&decl.module_path) != owner
        {
            return None;
        }
        // Reuse only the immutable body proof. The declaration, dispatch,
        // concrete receiver, actual return and loans are checked at each call.
        let accepted = *self.source_type_registration.lending_writes.borrow_mut()
            .entry(name.clone()).or_insert_with(|| meta.replay_lending_write(&name, &parent).is_some());
        accepted.then_some(())
    }


    /// A scoped borrow has a local lifetime. Reading the referent can still
    /// produce values with independent lifetimes.
    pub(super) fn bind_scoped_parameter(&mut self, pattern: &Pattern, span: Span) -> Result<()> {
        let PatternKind::Ident { name, .. } = &pattern.kind else {
            return Err(TypeError::UnknownRecordOrigin { span });
        };
        self.bind_scoped_name(&name.name, span)
    }

    pub(super) fn bind_scoped_name(&mut self, name: &Text, span: Span) -> Result<()> {
        if self.ctx.env.scope_parameter_borrow(name).is_none() {
            return Err(TypeError::UnknownRecordOrigin { span });
        }
        self.current_function_params.remove(name);
        Ok(())
    }

    pub(super) fn protocol_scoped_inputs(&self, protocol: &Text, member: &Text) -> ScopedBorrowOperands {
        self.protocol_checker.read().get_protocol_definition(protocol)
            .and_then(|protocol| protocol.methods.get(member))
            .and_then(|method| method.scope.as_ref())
            .map(|scope| scope.scoped_inputs.clone()).unwrap_or_default()
    }

    /// A callable's ABI type alone erases the promise. Only the selected
    /// declaration, including an open protocol's verified calling convention,
    /// can constrain what a call retains.
    pub(super) fn selected_scoped_inputs(&self, call: Span) -> Result<ScopedBorrowOperands> {
        if let Some(selected) = self.type_registry.bound_member(call) {
            return Ok(self.protocol_scoped_inputs(&selected.protocol, &selected.name));
        }
        let mut scoped = match self.type_registry.callable_declaration(call) {
            Some((_, declaration)) => source_signature::scoped_borrow_operands(declaration).map_err(invalid)?,
            None => ScopedBorrowOperands::default(),
        };
        if let Some(inherited) = self.type_registry.inherited_scoped_inputs(call) {
            scoped.receiver |= inherited.receiver;
            for &index in &inherited.arguments {
                if !scoped.arguments.contains(&index) { scoped.arguments.push(index); }
            }
        }
        Ok(scoped)
    }

    /// An open method can rearrange every loan in its receiver. Its old
    /// payload still bounds the new one if no other operand or context can
    /// supply a new loan. Check the selected, instantiated call signature.
    pub(super) fn scoped_receiver_has_no_other_loans(
        &self, span: Span, parameters: Option<&[Type]>, scoped: &ScopedBorrowOperands,
    ) -> Result<bool> {
        if !scoped.receiver || !matches!(self.type_registry.lookup_call_target(span),
            Some(Type::Function { contexts, .. }) if contexts.as_ref().is_none_or(|contexts| contexts.is_empty()))
        {
            return Ok(false);
        }
        let Some(parameters) = parameters else { return Ok(false) };
        for (index, parameter) in parameters.iter().enumerate() {
            let head = self.place_reference_head(parameter, span)?;
            let independent = match &head {
                Type::Reference { mutable: false, inner } | Type::CheckedReference { mutable: false, inner } =>
                    scoped.arguments.contains(&index) && !self.carries_stored_loan(inner),
                _ => !self.may_supply_call_borrow(&head),
            };
            if !independent { return Ok(false); }
        }
        Ok(true)
    }

    /// A scoped mutation may put any of its evaluated inputs into the receiver.
    /// The write pass retains their complete bounds in every possible destination.
    pub(super) fn scoped_receiver_has_observed_inputs(
        &mut self, call: Span, arguments: &[verum_ast::Expr], parameters: &[Type], scoped: &ScopedBorrowOperands,
    ) -> Result<bool> {
        if !scoped.receiver || arguments.len() != parameters.len()
            || !matches!(self.type_registry.lookup_call_target(call),
                Some(Type::Function { contexts, .. }) if contexts.as_ref().is_none_or(|inputs| inputs.is_empty()))
        {
            return Ok(false);
        }
        for (argument, parameter) in arguments.iter().zip(parameters) {
            let head = self.place_reference_head(parameter, argument.span)?;
            // A callback can supply additional loans via its environment,
            // invocation or result. Require evidence for all three, even
            // when the selected method scopes its receiver.
            if self.is_callable_value(&head) {
                if self.deref_adjustments.contains_key(&argument.span)
                    || !self.observed_known_owned_payload(argument)
                    || !self.observed_operand_origins(argument).is_some_and(|loans| loans.is_empty())
                    || !self.callable_has_closed_environment(argument)
                    || !self.observed_operand_type(argument)
                        .is_some_and(|ty| self.independent_callback(&ty, argument.span))
                {
                    return Ok(false);
                }
                continue;
            }
            if matches!(head, Type::Pointer { .. } | Type::VolatilePointer { .. }
                | Type::UnsafeReference { .. } | Type::DynProtocol { .. })
                || self.deref_adjustments.contains_key(&argument.span)
                || self.may_supply_call_borrow(&head) && !self.observed_known_owned_payload(argument)
            {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Identify an explicit exclusive argument whose address cannot escape.
    /// A second exclusive argument, hidden context or unrestricted loan source
    /// leaves the ordinary conservative write analysis in charge.
    pub(super) fn scoped_static_mutable_input(
        &self, call: Span, arguments: &[verum_ast::Expr], parameters: &[Type], scoped: &ScopedBorrowOperands,
    ) -> Result<Option<usize>> {
        if scoped.arguments.is_empty() || arguments.len() != parameters.len()
            || !matches!(self.type_registry.explicit_input_target(call), Some(Type::Function { contexts, .. })
                if contexts.as_ref().is_none_or(|inputs| inputs.is_empty()))
        {
            return Ok(None);
        }
        let mut destination = None;
        for (index, (parameter, argument)) in parameters.iter().zip(arguments).enumerate() {
            if self.deref_adjustments.contains_key(&argument.span) { return Ok(None); }
            let head = self.place_reference_head(parameter, argument.span)?;
            match head {
                Type::Reference { mutable: true, .. } | Type::CheckedReference { mutable: true, .. }
                    if scoped.arguments.contains(&index) && destination.is_none() => destination = Some(index),
                Type::Reference { mutable: false, ref inner } | Type::CheckedReference { mutable: false, ref inner }
                    if scoped.arguments.contains(&index) && (!self.carries_stored_loan(inner)
                        || self.observed_known_owned_payload(argument)) => {}
                _ if !self.may_supply_call_borrow(&head) => {}
                _ => return Ok(None),
            }
        }
        Ok(destination)
    }

    /// A scoped callee can return or store loans already held by the input.
    /// Results and writes use the same observed bound for each possible referent.
    pub(super) fn scoped_argument_loans(
        &mut self, places: &[RecordReceiver], payload: &Type, span: Span,
    ) -> Result<List<RecordReceiver>> {
        let mut origins = List::new();
        if !self.carries_stored_loan(payload) { return Ok(origins); }
        if places.is_empty() { return Err(TypeError::UnknownRecordOrigin { span }); }
        for place in places {
            let known = self.ctx.env.storage_has_payload_origins(place.binding)
                && self.check_payload_origin_observation(place, span);
            if known && let Some(loans) = self.ctx.env.referent_value_origins(place) {
                origins.extend(loans);
            } else {
                origins.push(place.clone());
            }
        }
        Ok(origins)
    }
}
