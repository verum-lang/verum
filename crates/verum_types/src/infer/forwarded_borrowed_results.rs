use super::TypeChecker;
use crate::Type;
use crate::context::ReturnedValueNode as Node;
use crate::core_metadata::ReceiverKind;
use crate::ty::RecordReceiver;
use verum_ast::Span;
use verum_common::{List, Set, Shared, Text};

impl TypeChecker {
    pub(in crate::infer) fn selected_borrowed_field_at_call(
        &mut self,
        span: Span,
        expression: &verum_ast::Expr,
        kind: Option<ReceiverKind>,
        output: &Type,
        bound: Option<&crate::type_registry::BoundMember>,
        operands: &[Type],
    ) -> Option<List<RecordReceiver>> {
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
            let mut candidates = catalogue
                .get_implementations_in_environment(&subject, environment)
                .into_iter()
                .filter_map(|implementation| {
                    if !implementation.protocol_args.is_empty() {
                        return None;
                    }
                    let (actual_owner, block, index) = catalogue
                        .method_source_for_implementation(implementation, &method.name.name)?;
                    if actual_owner != owner {
                        return None;
                    }
                    let verum_ast::decl::ImplItemKind::Function(selected) =
                        &block.items.get(index)?.kind
                    else {
                        return None;
                    };
                    if selected.span != method.span
                        || !super::applied_source_queue::same_consuming_declaration(
                            &owner, selected, &method,
                        )
                    {
                        return None;
                    }
                    let actual = catalogue
                        .find_impl_for_instantiation(&subject, &implementation.protocol, &[])?
                        .0;
                    if !std::ptr::eq(actual, implementation) {
                        return None;
                    }
                    Some(catalogue.lookup_protocol(&actual.protocol)?.name.clone())
                });
            let protocol = candidates.next()?;
            if candidates.next().is_some() {
                return None;
            }
            (protocol, method.name.name.clone())
        };
        let mut budget = super::MAX_SOURCE_CALL_STEPS;
        if !operands.is_empty() {
            let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
            let body = self.checked_borrowed_method_result(&subject, &protocol, &member,
                kind, operands.len(), &graph, &mut budget)?;
            if !self.borrowed_method_returns_payload(&body, &subject, operands, output,
                kind == ReceiverKind::SelfMut, span) { return None; }
            return self.lexical_self_payload(expression);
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
            let source = self.callable_source_module(&owner)?;
            *remaining = remaining
                .checked_sub(source.module().items.len().checked_add(block.items.len())?)?;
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
            let mut checker = self.prepare_callable_evidence(&owner, source.module(), &graph)?;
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
                crate::infer::returned_values::borrowed_operand_body(&checker, function)
            }?;
            *remaining = remaining.checked_sub(body.nodes.len())?;
            if !body.locals.is_empty() {
                return None;
            }
            let Some(Node::SelectedCall {
                span,
                receiver: Some(origin),
                arguments,
            }) = body.nodes.get(body.result)
            else {
                let selected =
                    self.selected_borrowed_leaf(&body, &current, mode, &inputs, &result, site)?;
                if let Some(leaf) = selected {
                    path.push(leaf);
                } else {
                    path.clear();
                }
                return Some(path);
            };
            // Every evaluated operation must be accounted for. A hidden call
            // could write a reference into the receiver before the returned call.
            if !body.writes.is_empty() || !body.nodes.iter().enumerate().all(|(index, node)| {
                index == body.result
                    || matches!(
                        node,
                        Node::Receiver
                            | Node::Parameter(_)
                            | Node::Field { .. }
                            | Node::BorrowedField { .. }
                    )
            }) {
                return None;
            }
            let member = checker.type_registry.bound_member(*span)?;
            if !member.arguments.is_empty() || !member.kind.meta().is_borrowed {
                return None;
            }
            let Node::Field {
                source: root,
                name: field,
            } = body.nodes.get(*origin)?
            else {
                return None;
            };
            if !matches!(body.nodes.get(*root), Some(Node::Receiver)) {
                return None;
            }
            let next = self.lookup_field_type(&current, field)?;
            if self.reference_mode(&next, site).ok()?.is_some() {
                return None;
            }
            let mut borrowed = Set::from_iter([field.clone()]);
            let mut next_inputs = List::new();
            for input in arguments {
                let Node::BorrowedField {
                    input,
                    fields,
                    mutable,
                } = body.nodes.get(*input)?
                else {
                    return None;
                };
                let [field] = fields.as_slice() else {
                    return None;
                };
                if !matches!(body.nodes.get(*input), Some(Node::Receiver))
                    || !borrowed.insert(field.clone())
                    || *mutable && mode != ReceiverKind::SelfMut
                {
                    return None;
                }
                let field_ty = self.lookup_field_type(&current, field)?;
                if self.reference_mode(&field_ty, site).ok()?.is_some() {
                    return None;
                }
                next_inputs.push(Type::reference(*mutable, field_ty));
            }
            path.push(field.clone());
            current = next;
            inputs = next_inputs;
            protocol = member.protocol.clone();
            name = member.name.clone();
            mode = member.kind;
        }
    }
}
