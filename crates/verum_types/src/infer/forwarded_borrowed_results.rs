use super::TypeChecker;
use crate::Type;
use crate::context::ReturnedValueNode as Node;
use crate::core_metadata::ReceiverKind;
use crate::ty::RecordReceiver;
use verum_ast::Span;
use verum_common::{List, Set, Shared, Text};

pub(in crate::infer) enum SelectedBorrowedResult {
    Payload(List<RecordReceiver>),
    PlaceNoExternalWrites,
}

impl TypeChecker {
    /// Proves that a concrete `&mut self` protocol method with borrowed operands
    /// (such as `Future.poll(&mut self, cx: &mut Context)`) never writes through
    /// its borrowed operands and never modifies loan-bearing receiver fields, so
    /// calling it cannot leak `self`'s storage into caller-owned operands.
    pub(in crate::infer) fn selected_borrowed_method_has_no_external_writes(
        &mut self,
        span: Span,
        kind: Option<ReceiverKind>,
        output: &Type,
        operands: &[Type],
    ) -> bool {
        if kind != Some(ReceiverKind::SelfMut) || operands.is_empty() {
            return false;
        }
        let has_writable_loan_operand = operands.iter().any(|ty| match self.unifier.apply(ty) {
            Type::Reference { mutable: true, inner }
            | Type::CheckedReference { mutable: true, inner } => self.carries_stored_loan(&inner),
            _ => false,
        });
        if !has_writable_loan_operand {
            return false;
        }
        let Some(declared) = self.type_registry.declared_receiver(span).cloned() else {
            return false;
        };
        let Type::Reference { inner, .. } = &declared else {
            return false;
        };
        let subject = self.unifier.apply(inner);
        if !self.protocol_dispatch_type_is_known(&subject) {
            return false;
        }
        let Some((owner, method)) = self.type_registry.callable_declaration(span).cloned() else {
            return false;
        };
        let Ok((premises, callables)) = self.method_dispatch_premises(span) else {
            return false;
        };
        let environment = self
            .source_type_registration
            .proof_environment(&premises, &callables);
        let protocol = {
            let catalogue = self.protocol_checker.read();
            let mut selected_protocol = None;
            for implementation in catalogue.get_implementations_in_environment(&subject, environment) {
                if !implementation.protocol_args.is_empty() { continue; }
                let Some((actual_owner, block, index)) = catalogue
                    .method_source_for_implementation(implementation, &method.name.name) else { continue };
                if actual_owner != owner { continue; }
                let Some(verum_ast::decl::ImplItemKind::Function(selected)) =
                    block.items.get(index).map(|item| &item.kind) else { continue };
                if selected.span != method.span
                    || !super::applied_source_queue::same_consuming_declaration(&owner, selected, &method, span).ok().unwrap_or(false)
                {
                    continue;
                }
                let Some((actual, _)) = catalogue
                    .find_impl_for_instantiation(&subject, &implementation.protocol, &[]) else { continue };
                if !std::ptr::eq(actual, implementation) { continue; }
                let Some(protocol) = catalogue.lookup_protocol(&actual.protocol).map(|p| p.name.clone()) else { continue };
                if selected_protocol.replace(protocol).is_some() { return false; }
            }
            let Some(protocol) = selected_protocol else { return false; };
            protocol
        };
        let mut budget = super::MAX_SOURCE_CALL_STEPS;
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        let Some(body) = self.checked_borrowed_method_result(
            &subject, &protocol, &method.name.name, ReceiverKind::SelfMut,
            operands.len(), &graph, &mut budget,
        ) else {
            return false;
        };
        self.borrowed_result_receiver_loan(&body, &subject, operands, output, span).is_some()
    }

    pub(in crate::infer) fn selected_borrowed_field_at_call(
        &mut self,
        span: Span,
        expression: &verum_ast::Expr,
        kind: Option<ReceiverKind>,
        output: &Type,
        bound: Option<&crate::type_registry::BoundMember>,
        operands: &[Type],
    ) -> Option<SelectedBorrowedResult> {
        let kind = kind?;
        if !kind.meta().is_borrowed || !self.carries_stored_loan(output) {
            return None;
        }
        let declared = self.type_registry.declared_receiver(span)?.clone();
        let Type::Reference { inner, .. } = &declared else {
            return None;
        };
        let subject = self.unifier.apply(inner);
        if !self.protocol_dispatch_type_is_known(&subject) {
            return None;
        }
        let (protocol, member) = if let Some(selected) = bound {
            if selected.kind != kind
                || !selected.arguments.is_empty()
                || !self.types_equivalent(&subject, &self.unifier.apply(&selected.receiver))
            {
                return None;
            }
            (selected.protocol.clone(), selected.name.clone())
        } else {
            let (owner, method) = self.type_registry.callable_declaration(span)?.clone();
            let (premises, callables) = self.method_dispatch_premises(span).ok()?;
            let environment = self
                .source_type_registration
                .proof_environment(&premises, &callables);
            let catalogue = self.protocol_checker.read();
            let mut selected_protocol = None;
            for implementation in catalogue.get_implementations_in_environment(&subject, environment) {
                if !implementation.protocol_args.is_empty() { continue; }
                let Some((actual_owner, block, index)) = catalogue
                    .method_source_for_implementation(implementation, &method.name.name) else { continue };
                if actual_owner != owner { continue; }
                let Some(verum_ast::decl::ImplItemKind::Function(selected)) =
                    block.items.get(index).map(|item| &item.kind) else { continue };
                if selected.span != method.span
                    || !super::applied_source_queue::same_consuming_declaration(&owner, selected, &method, span).ok()?
                {
                    continue;
                }
                let Some((actual, _)) = catalogue
                    .find_impl_for_instantiation(&subject, &implementation.protocol, &[]) else { continue };
                if !std::ptr::eq(actual, implementation) { continue; }
                let protocol = catalogue.lookup_protocol(&actual.protocol)?.name.clone();
                if selected_protocol.replace(protocol).is_some() { return None; }
            }
            let protocol = selected_protocol?;
            (protocol, method.name.name.clone())
        };
        let mut budget = super::MAX_SOURCE_CALL_STEPS;
        if !operands.is_empty() {
            let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
            let body = self.checked_borrowed_method_result(&subject, &protocol, &member,
                kind, operands.len(), &graph, &mut budget)?;
            if self.borrowed_method_returns_payload(&body, &subject, operands, output,
                kind == ReceiverKind::SelfMut, span)
            {
                return self.lexical_self_payload(expression).map(SelectedBorrowedResult::Payload);
            }
            if kind == ReceiverKind::SelfMut
                && self.borrowed_result_receiver_loan(&body, &subject, operands, output, span).is_some()
            {
                return Some(SelectedBorrowedResult::PlaceNoExternalWrites);
            }
            return None;
        }
        let fields = self.borrowed_member_field_result(
            &subject,
            &protocol,
            &member,
            kind,
            output,
            span,
            &mut budget,
        )?;
        if fields.is_empty() {
            return None;
        }
        self.selected_field_contents(expression, &declared, &fields, span)
            .map(SelectedBorrowedResult::Payload)
    }

    /// A completely selected borrower may return a previously stored shared
    /// reference through a chain of disjoint receiver/argument projections.
    /// Neither a new address of an inline field nor a reference written by an
    /// ordinary argument establishes that relation.
    pub(in crate::infer) fn borrowed_member_field_result(
        &mut self,
        receiver: &Type,
        protocol: &Text,
        name: &Text,
        kind: ReceiverKind,
        output: &Type,
        site: Span,
        remaining: &mut usize,
    ) -> Option<List<Text>> {
        use verum_ast::source_signature::ForwardedReceiver;
        use crate::infer::protocol_methods::ProtocolMethodReceiver;
        let graph = Shared::new(parking_lot::RwLock::new(
            self.module_registry.read().clone(),
        ));
        let mut current = receiver.clone();
        let mut protocol = protocol.clone();
        let mut name = name.clone();
        let mut mode = kind;
        let mut inputs: List<Type> = List::new();
        let mut path = List::new();
        let mut crossed_reference = false;
        let mut seen = Set::new();

        loop {
            *remaining = remaining.checked_sub(1)?;
            if !self.protocol_dispatch_type_is_known(&current)
                || !seen.insert((
                    self.get_exact_type_name(&current)?,
                    protocol.clone(),
                    name.clone(),
                ))
            {
                return None;
            }
            let bound = crate::protocol::ProtocolBound::simple(Self::text_to_path(&protocol));
            self.load_source_bound_implementations(
                &current,
                &bound,
                &[],
                &Default::default(),
                site,
            )
            .ok()?;
            let declarations = self
                .applied_protocol_methods_in_hierarchy(
                    &protocol,
                    &[],
                    ProtocolMethodReceiver::Call(&current),
                    &name,
                    site,
                )
                .ok()?;
            let [selected] = declarations.as_slice() else {
                return None;
            };
            if selected.owner != protocol
                || !selected.arguments.is_empty()
                || selected.method.receiver_kind() != Some(mode)
                || selected.method.is_async
                || !selected.method.context_requirements.is_empty()
                || !selected.method.type_param_names.is_empty()
                || selected.method.scope.as_ref().is_none_or(|scope| {
                    scope.requires_unsafe
                        || scope.is_generator
                        || scope.is_variadic
                        || scope.extern_abi.is_some()
                })
            {
                return None;
            }
            let Type::Function {
                params,
                return_type,
                contexts,
                ..
            } = &selected.method.ty
            else {
                return None;
            };
            if contexts.as_ref().is_some_and(|scope| !scope.is_empty())
                || params.len() != inputs.len()
                || !params
                    .iter()
                    .zip(&inputs)
                    .all(|(param, input)| self.types_equivalent(param, input))
            {
                return None;
            }
            let result =
                self.resolve_method_output_projections(return_type, &current, &bound.protocol);
            if !self.types_equivalent(&result, output) {
                return None;
            }
            let (owner, block, index) = {
                let catalogue = self.protocol_checker.read();
                let (implementation, _) =
                    catalogue.find_impl_for_instantiation(&current, &bound.protocol, &[])?;
                catalogue.method_source_for_implementation(implementation, &name)?
            };
            let verum_ast::decl::ImplItemKind::Function(function) = &block.items.get(index)?.kind
            else {
                return None;
            };
            if !super::has_explicit_source_semantics(function)
                || function.params.len() != inputs.len().checked_add(1)?
                || !function.generics.is_empty()
            {
                return None;
            }
            *remaining = remaining.checked_sub(block.items.len())?;
            let (forwarder, projected_receiver) = if function.body.is_none() {
                let (call, receiver) =
                    verum_ast::source_signature::checked_forwarded_borrowed_call(function)?;
                (call.clone(), receiver)
            } else {
                let source = self.callable_source_module(&owner)?;
                *remaining = remaining.checked_sub(source.module().items.len())?;
                let mut checker =
                    self.prepare_callable_evidence(&owner, source.module(), &graph)?;
                checker.check_selected_impl_member(&block, function).ok()?;
                if !checker.take_deferred_errors().is_empty()
                    || !checker.diagnostic_sources().is_empty()
                    || checker.diagnostics().iter().any(|d| d.is_error())
                {
                    return None;
                }
                let body = if inputs.is_empty() {
                    crate::infer::returned_values::returned_value(&checker, function)
                } else {
                    crate::infer::returned_values::borrowed_operand_body(&mut checker, function)
                }?;
                *remaining = remaining.checked_sub(body.nodes.len())?;
                if !matches!(body.nodes.get(body.result), Some(Node::SelectedCall { .. })) {
                    if let Some(leaf) =
                        self.selected_borrowed_leaf(&body, &current, mode, &inputs, &result, site)?
                    {
                        if !crossed_reference {
                            path.push(leaf);
                        }
                    } else {
                        path.clear();
                    }
                    return Some(path);
                }
                checker.forwarded_borrowed_call(&body)?
            };
            *remaining = remaining.checked_sub(forwarder.arguments.len())?;
            if forwarder.mutable_receiver && mode != ReceiverKind::SelfMut {
                return None;
            }
            let next = self.lookup_field_type(&current, &forwarder.receiver_field)?;
            let next = match projected_receiver {
                ForwardedReceiver::Field if self.reference_mode(&next, site).ok()?.is_none() => {
                    next
                }
                ForwardedReceiver::Field => return None,
                ForwardedReceiver::DereferencedField => {
                    match self.place_reference_head(&next, site).ok()? {
                        Type::Reference { mutable: true, inner }
                        | Type::CheckedReference { mutable: true, inner } => *inner,
                        _ => return None,
                    }
                }
            };
            let mut next_inputs = List::new();
            for operand in &forwarder.arguments {
                let field_ty = self.lookup_field_type(&current, &operand.field)?;
                if operand.mutable && mode != ReceiverKind::SelfMut
                    || self.reference_mode(&field_ty, site).ok()?.is_some()
                {
                    return None;
                }
                next_inputs.push(Type::reference(operand.mutable, field_ty));
            }
            // A field beyond the first reference belongs to its referent. The
            // caller must retain the origin of the stored reference itself.
            if !crossed_reference {
                path.push(forwarder.receiver_field);
            }
            crossed_reference |= projected_receiver == ForwardedReceiver::DereferencedField;
            current = next;
            inputs = next_inputs;
            protocol = forwarder.protocol;
            name = forwarder.member;
            mode = if forwarder.mutable_receiver {
                ReceiverKind::SelfMut
            } else {
                ReceiverKind::SelfRef
            };
        }
    }
}
