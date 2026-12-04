use crate::context::{ReturnedValue, ReturnedValueNode as Node};
use crate::core_metadata::ReceiverKind;
use crate::infer::TypeChecker;
use verum_ast::source_signature::{BorrowedCallField, ForwardedBorrowedCall};
use verum_ast::{ExprKind, FunctionDecl};
use verum_common::{List, Set};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::infer) enum ForwardedReceiver {
    Field,
    DereferencedField,
}

impl TypeChecker {
    /// Resolve a single call from its checked expression graph. An argument
    /// borrowed from another receiver field belongs to that field when the
    /// selected implementation is instantiated in the importing module.
    pub(in crate::infer) fn forwarded_borrowed_call(
        &self,
        body: &ReturnedValue,
    ) -> Option<ForwardedBorrowedCall> {
        let (call, receiver) = self.source_forwarded_borrowed_call(body)?;
        // The published field-call signature describes a call on the field itself.
        (receiver == ForwardedReceiver::Field).then_some(call)
    }

    pub(in crate::infer) fn source_forwarded_borrowed_call(
        &self,
        body: &ReturnedValue,
    ) -> Option<(ForwardedBorrowedCall, ForwardedReceiver)> {
        let Node::SelectedCall {
            span,
            receiver: Some(origin),
            arguments,
        } = body.nodes.get(body.result)?
        else {
            return None;
        };
        let (field_node, receiver) = match body.nodes.get(*origin)? {
            Node::ScalarRead(field) => (*field, ForwardedReceiver::DereferencedField),
            _ => (*origin, ForwardedReceiver::Field),
        };
        if !body.locals.is_empty()
            || !body.writes.is_empty()
            || !body.nodes.iter().enumerate().all(|(index, node)| {
                index == body.result
                    || (receiver == ForwardedReceiver::DereferencedField && index == *origin)
                    || matches!(
                        node,
                        Node::Receiver
                            | Node::Parameter(_)
                            | Node::Field { .. }
                            | Node::BorrowedField { .. }
                    )
            })
        {
            return None;
        }
        let selected = self.type_registry.bound_member(*span)?;
        let mutable_receiver = match selected.kind {
            ReceiverKind::SelfMut => true,
            ReceiverKind::SelfRef => false,
            _ => return None,
        };
        if !selected.arguments.is_empty() {
            return None;
        }
        let Node::Field { source: root, name } = body.nodes.get(field_node)? else {
            return None;
        };
        if !matches!(body.nodes.get(*root), Some(Node::Receiver)) {
            return None;
        }
        let mut fields = Set::from_iter([name]);
        let mut operands = List::new();
        for index in arguments {
            let Node::BorrowedField {
                input,
                fields: path,
                mutable,
            } = body.nodes.get(*index)?
            else {
                return None;
            };
            let [field] = path.as_slice() else {
                return None;
            };
            if !matches!(body.nodes.get(*input), Some(Node::Receiver)) || !fields.insert(field) {
                return None;
            }
            operands.push(BorrowedCallField {
                field: field.clone(),
                mutable: *mutable,
            });
        }
        let call = ForwardedBorrowedCall {
            receiver_field: name.clone(),
            mutable_receiver,
            protocol: selected.protocol.clone(),
            member: selected.name.clone(),
            arguments: operands,
        };
        Some((call, receiver))
    }

    pub(in crate::infer) fn checked_field_forwarder(
        &self,
        method: &FunctionDecl,
    ) -> Option<ForwardedBorrowedCall> {
        if !matches!(method.params.as_slice(), [receiver] if matches!(receiver.kind,
            verum_ast::FunctionParamKind::SelfRef | verum_ast::FunctionParamKind::SelfRefMut))
            || !method.generics.is_empty()
            || !super::has_explicit_source_semantics(method)
            || !matches!(
                Self::source_forwarding_expression(method)?.kind,
                ExprKind::MethodCall { .. }
            )
        {
            return None;
        }
        let body = crate::infer::returned_values::returned_value(self, method)?;
        self.forwarded_borrowed_call(&body)
    }
}
