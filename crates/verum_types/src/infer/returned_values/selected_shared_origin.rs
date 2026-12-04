use super::{CallInputUse, MAX_RETURNED_VALUE_STEPS, ReturnedValueNode as Node, TypeChecker};
use crate::ty::{RecordReceiver, Type};
use verum_ast::source_signature::{
    SharedReceiverOrigin, can_publish_shared_receiver_origin, checked_shared_receiver_origin,
};
use verum_ast::{Expr, FunctionDecl, Span};
use verum_common::{List, Set, Text};

impl TypeChecker {
    pub(in crate::infer) fn prove_shared_receiver_origin(
        &mut self,
        method: &FunctionDecl,
        checked: &Type,
    ) -> Option<SharedReceiverOrigin> {
        if !can_publish_shared_receiver_origin(method) {
            return None;
        }
        let Type::Function { return_type, .. } = checked else {
            return None;
        };
        if !self.carries_stored_loan(return_type) {
            return None;
        }
        let receiver = Type::reference(false, self.current_self_type.clone()?);
        let body = super::returned_value(self, method)?;
        if !body.writes.is_empty()
            || body
                .nodes
                .iter()
                .any(|node| matches!(node, Node::SelectedCall { .. }))
        {
            return None;
        }
        let facts =
            self.returned_body_types(&body, &[], Some(&receiver), Some(return_type), method.span)?;
        if body.locals.iter().any(|&local| {
            facts
                .nodes
                .get(local)
                .is_none_or(|ty| !self.return_value_has_trivial_cleanup(ty))
        }) {
            return None;
        }
        let mut pending = List::from_single(body.result);
        let mut visited = Set::new();
        let mut shared_fields = Set::new();
        let mut borrows_receiver = false;
        let mut budget = MAX_RETURNED_VALUE_STEPS;
        while let Some(index) = pending.pop() {
            budget = budget.checked_sub(1)?;
            if !visited.insert(index) {
                continue;
            }
            let ty = facts.nodes.get(index)?;
            if !self.carries_stored_loan(ty) {
                continue;
            }
            match body.nodes.get(index)? {
                Node::ModuleCallable { .. } => {}
                Node::Field { source, name }
                    if matches!(body.nodes.get(*source), Some(Node::Receiver))
                        && matches!(
                            ty,
                            Type::Reference { mutable: false, .. }
                                | Type::CheckedReference { mutable: false, .. }
                        ) =>
                {
                    shared_fields.insert(name.clone());
                }
                Node::BorrowedField {
                    input,
                    mutable: false,
                    ..
                } if matches!(body.nodes.get(*input), Some(Node::Receiver)) => {
                    borrows_receiver = true;
                }
                Node::Closure { captures, .. }
                | Node::Tuple(captures)
                | Node::Variant {
                    fields: captures, ..
                } => {
                    if captures.len() > budget.saturating_sub(pending.len()) {
                        return None;
                    }
                    pending.extend(captures.iter().copied());
                }
                Node::Record { fields, .. } => {
                    if fields.len() > budget.saturating_sub(pending.len()) {
                        return None;
                    }
                    pending.extend(fields.iter().map(|(_, value)| *value));
                }
                Node::Choice { arms, .. } => {
                    if arms.len() > budget.saturating_sub(pending.len()) {
                        return None;
                    }
                    pending.extend(arms.iter().copied());
                }
                _ => return None,
            }
        }
        let mut fields: List<Text> = shared_fields.into_iter().collect();
        fields.sort();
        Some(SharedReceiverOrigin {
            borrows_receiver,
            shared_fields: fields,
        })
    }

    pub(in crate::infer) fn apply_archived_shared_receiver_origin(
        &mut self,
        span: Span,
        value: &Expr,
    ) -> Option<List<RecordReceiver>> {
        let declared = self.type_registry.declared_receiver(span)?.clone();
        let Type::Reference {
            mutable: false,
            inner,
        } = &declared
        else {
            return None;
        };
        let subject = self.unifier.apply(inner);
        if !self.protocol_dispatch_type_is_known(&subject) {
            return None;
        }
        let (owner, selected) = self.type_registry.callable_declaration(span)?.clone();
        if selected.body.is_some() || !can_publish_shared_receiver_origin(&selected) {
            return None;
        }
        let origin = checked_shared_receiver_origin(&selected)?;
        let (premises, callables) = self.method_dispatch_premises(span).ok()?;
        let environment = self
            .source_type_registration
            .proof_environment(&premises, &callables);
        let mut exact = false;
        {
            let catalogue = self.protocol_checker.read();
            for implementation in
                catalogue.get_implementations_in_environment(&subject, environment)
            {
                if !implementation.protocol_args.is_empty() {
                    continue;
                }
                let Some((declaring, block, index)) =
                    catalogue.method_source_for_implementation(implementation, &selected.name.name)
                else {
                    continue;
                };
                if declaring != owner {
                    continue;
                }
                let Some(verum_ast::decl::ImplItemKind::Function(function)) =
                    block.items.get(index).map(|item| &item.kind)
                else {
                    continue;
                };
                if function.span != selected.span
                    || function.body.is_some()
                    || checked_shared_receiver_origin(function) != Some(origin)
                    || !verum_ast::source_definition::equal_in_owner(
                        function,
                        &*selected,
                        owner.as_str(),
                        Default::default(),
                    )
                    .ok()?
                {
                    continue;
                }
                let Some((actual, _)) =
                    catalogue.find_impl_for_instantiation(&subject, &implementation.protocol, &[])
                else {
                    continue;
                };
                if !std::ptr::eq(actual, implementation) {
                    continue;
                }
                if exact {
                    return None;
                }
                exact = true;
            }
        }
        if !exact {
            return None;
        }
        let mut places =
            self.closed_call_input_origins(value, &declared, CallInputUse::Observed)?;
        if !origin.borrows_receiver {
            places.clear();
        }
        for field in &origin.shared_fields {
            let ty = self.lookup_field_type(&subject, field)?;
            if !matches!(
                ty,
                Type::Reference { mutable: false, .. }
                    | Type::CheckedReference { mutable: false, .. }
            ) {
                return None;
            }
            for referent in
                self.selected_field_contents(value, &declared, std::slice::from_ref(field), span)?
            {
                if !places.contains(&referent) {
                    places.push(referent);
                }
            }
        }
        Some(places)
    }
}
