use super::TypeChecker;
use super::callable_properties::{
    MAX_SOURCE_CALL_STEPS, forwarded_parameter_index, has_explicit_source_semantics,
};
use super::protocol_methods::ProtocolMethodReceiver;
use crate::context::{ReceiverResultBinding, ReceiverResultRequirement};
use crate::core_metadata::ReceiverKind;
use crate::{Type, TypeError};
use verum_ast::Span;
use verum_ast::decl::{FunctionDecl, ImplDecl, ImplItemKind};
use verum_ast::source_signature::{
    DelegatedReceiverResult, can_delegate_receiver_result, checked_delegated_results,
    needs_checked_delegated_results,
};
use verum_ast::ty::ConsumedApplicationPart;
use verum_common::{List, Text};

fn unavailable(site: Span, why: &str) -> TypeError {
    TypeError::OtherWithCodeSpanned {
        code: "E312".into(),
        msg: why.into(),
        span: site,
    }
}

#[derive(Clone, PartialEq)]
enum Operand {
    Parameter(Text),
    Scalar(Type),
}

fn value_type(method: &FunctionDecl, ty: &verum_ast::Type) -> Option<Operand> {
    use verum_ast::ty::{GenericParamKind, TypeKind};
    let primitive = match &ty.kind {
        TypeKind::Bool => Type::Bool,
        TypeKind::Int => Type::Int,
        TypeKind::Float => Type::Float,
        TypeKind::Char => Type::Char,
        TypeKind::Path(path) => {
            let name = &path.as_ident()?.name;
            return method
                .generics
                .iter()
                .any(|binder| {
                    matches!(&binder.kind,
                GenericParamKind::Type { name: declared, .. } if &declared.name == name)
                })
                .then(|| Operand::Parameter(name.clone()));
        }
        _ => return None,
    };
    Some(Operand::Scalar(primitive))
}

fn callback_signature<'a>(
    function: &'a FunctionDecl,
    parameter: &'a verum_ast::Type,
) -> Option<(&'a [verum_ast::Type], &'a verum_ast::Type)> {
    use verum_ast::ty::{GenericParamKind, TypeBoundKind, TypeKind, WherePredicateKind};
    let signature = if let TypeKind::Path(path) = &parameter.kind {
        let name = &path.as_ident()?.name;
        let binder = function
            .generics
            .iter()
            .find_map(|parameter| match &parameter.kind {
                GenericParamKind::Type {
                    name: candidate,
                    bounds,
                    ..
                } if &candidate.name == name => Some(bounds),
                _ => None,
            })?;
        let extra = function.generic_where_clause.iter().flat_map(|clause|&clause.predicates)
            .filter_map(|predicate| match &predicate.kind {
                WherePredicateKind::Type{ty,bounds} if matches!(&ty.kind, TypeKind::Path(path) if path.as_ident().is_some_and(|id| &id.name==name)) => Some(bounds),
                _ => None,
            }).flatten();
        let mut bounds = binder
            .iter()
            .chain(extra)
            .filter_map(|bound| match &bound.kind {
                TypeBoundKind::Callable(ty) => Some(ty),
                _ => None,
            });
        let selected = bounds.next()?;
        if bounds.next().is_some() {
            return None;
        }
        selected
    } else {
        parameter
    };
    let TypeKind::Function {
        is_async: false,
        params,
        return_type,
        contexts,
        calling_convention: None,
    } = &signature.kind
    else {
        return None;
    };
    contexts
        .is_empty()
        .then_some((params.as_slice(), return_type))
}

fn parameter_type(function: &FunctionDecl, index: usize) -> Option<&verum_ast::Type> {
    match &function.params.get(index)?.kind {
        verum_ast::decl::FunctionParamKind::Regular {
            ty,
            default_value: None,
            ..
        } => Some(ty),
        _ => None,
    }
}

impl TypeChecker {
    /// Validate the sources of the arguments handed to a selected callback.
    /// A declaration-owned value parameter can move as a whole; the receiver
    /// contributes only its copied primitive fields. A callback receiving a
    /// reference therefore cannot expose the address of such a field.
    fn checked_value_callback_override(
        &mut self,
        receiver: &Type,
        owner: &Text,
        block: &ImplDecl,
        method: &FunctionDecl,
        site: Span,
    ) -> crate::Result<bool> {
        use super::write_places::{lexical_place_root, unparen};
        use verum_ast::{ExprKind, LiteralKind, expr::BinOpCategory};
        let Some(value) = Self::source_forwarding_expression(method) else {
            return Ok(false);
        };
        let Some(result) = method
            .return_type
            .as_ref()
            .and_then(|ty| value_type(method, ty))
        else {
            return Ok(false);
        };
        if self.source_type_registration.checking_callable_evidence
            || !block.generics.is_empty()
            || !has_explicit_source_semantics(method)
            || self.carries_stored_loan(receiver)
            || !self.footprint_cleanup(receiver, site)
        {
            return Ok(false);
        }
        let mut pending = List::from_single((value, result));
        let mut budget = MAX_SOURCE_CALL_STEPS;
        while let Some((value, expected)) = pending.pop() {
            let Some(left) = budget.checked_sub(1) else {
                return Ok(false);
            };
            budget = left;
            let value = unparen(value);
            match &value.kind {
                ExprKind::Path(_)
                    if forwarded_parameter_index(method, value)
                        .and_then(|i| parameter_type(method, i))
                        .and_then(|ty| value_type(method, ty))
                        .as_ref()
                        == Some(&expected) =>
                {
                    ()
                }
                ExprKind::Literal(lit)
                    if matches!((&lit.kind,&expected),
                    (LiteralKind::Int(n), Operand::Scalar(Type::Int)) if n.suffix.is_none())
                        || matches!((&lit.kind,&expected),(LiteralKind::Float(n),Operand::Scalar(Type::Float)) if n.suffix.is_none())
                        || matches!(
                            (&lit.kind, &expected),
                            (LiteralKind::Bool(_), Operand::Scalar(Type::Bool))
                                | (LiteralKind::Char(_), Operand::Scalar(Type::Char))
                        ) =>
                {
                    ()
                }
                ExprKind::Field { expr, field }
                    if lexical_place_root(expr) == Some("self")
                        && matches!(&expected,Operand::Scalar(ty) if self.lookup_field_type(receiver,&field.name).is_some_and(|field_ty| self.protocol_checker.read().types_structurally_equal(&field_ty,ty))) =>
                {
                    ()
                }
                ExprKind::Binary { op, left, right }
                    if op.category() == BinOpCategory::Arithmetic
                        && matches!(&expected, Operand::Scalar(Type::Int | Type::Float)) =>
                {
                    if budget.saturating_sub(pending.len()) < 2 {
                        return Ok(false);
                    }
                    pending.push((left.as_ref(), expected.clone()));
                    pending.push((right.as_ref(), expected));
                }
                ExprKind::Call {
                    func,
                    args,
                    type_args,
                } if type_args.is_empty() => {
                    let Some((inputs, output)) = forwarded_parameter_index(method, func)
                        .and_then(|i| parameter_type(method, i))
                        .and_then(|ty| callback_signature(method, ty))
                    else {
                        return Ok(false);
                    };
                    if value_type(method, output).as_ref() != Some(&expected)
                        || inputs.len() != args.len()
                        || args.len() > budget.saturating_sub(pending.len())
                    {
                        return Ok(false);
                    }
                    for (argument, formal) in args.iter().zip(inputs) {
                        let Some(value) = value_type(method, formal) else {
                            return Ok(false);
                        };
                        pending.push((argument, value));
                    }
                }
                _ => return Ok(false),
            }
        }
        self.selected_consuming_body_is_checked(owner, block, method, budget)
    }
}

impl TypeChecker {
    fn selected_delegate(
        &mut self,
        receiver: &Type,
        owner: &Text,
        block: &ImplDecl,
        method: &FunctionDecl,
        site: Span,
    ) -> crate::Result<Option<(Type, DelegatedReceiverResult)>> {
        if !can_delegate_receiver_result(method) || !needs_checked_delegated_results(block) {
            return Ok(None);
        }
        let fact = if let Some(header) = checked_delegated_results(block) {
            let Ok(index) = header.binary_search_by(|fact| fact.method.cmp(&method.name.name))
            else {
                return Ok(None);
            };
            header[index].clone()
        } else {
            if method.body.is_none() {
                return Err(unavailable(
                    site,
                    "a selected body-free consuming implementation lacks checked delegation",
                ));
            }
            if Self::delegated_field_call(method).is_none() {
                return Ok(None);
            }
            let facts = self.selected_source_applications(owner, method, site)?;
            let [call] = facts.as_slice() else {
                if facts.is_empty() {
                    return Ok(None);
                }
                return Err(unavailable(
                    site,
                    "the selected method has conflicting delegated results",
                ));
            };
            let [ConsumedApplicationPart::Parameter(receiver_parameter)] = call.receiver.as_slice()
            else {
                return Err(unavailable(
                    site,
                    "the delegated result does not name one receiver argument",
                ));
            };
            DelegatedReceiverResult {
                method: method.name.name.clone(),
                receiver_parameter: *receiver_parameter,
                protocol: call.protocol.clone(),
                selected_method: call.method.clone(),
                arguments: call.arguments,
            }
        };
        let selected = self.selected_implementation_receiver(receiver, owner, block, site)?;
        let (Type::Named { args, .. } | Type::Generic { args, .. }) = &selected else {
            return Err(unavailable(
                site,
                "the delegated result requires a nominal implementation receiver",
            ));
        };
        let subject = args
            .get(usize::from(fact.receiver_parameter))
            .ok_or_else(|| {
                unavailable(
                    site,
                    "the delegated result refers to an absent implementation argument",
                )
            })?;
        Ok(Some((subject.clone(), fact)))
    }

    pub(super) fn prove_delegated_receiver_result(
        &mut self,
        receiver: &Type,
        owner: &Text,
        implementation: &ImplDecl,
        method: &FunctionDecl,
        signature: &Type,
        site: Span,
    ) -> crate::Result<Option<bool>> {
        let Some(mut target) =
            self.selected_delegate(receiver, owner, implementation, method, site)?
        else {
            return Ok(None);
        };
        if !self.protocol_dispatch_type_is_known(&target.0)
            && self.source_type_registration.applied_consumption.is_some()
        {
            let selected_protocol = self
                .protocol_checker
                .read()
                .source_impl(owner, implementation)?
                .map(|selected| selected.protocol.clone());
            if let Some(selected_protocol) = selected_protocol
                && self.defer_applied_consumption(
                    receiver,
                    &selected_protocol,
                    &method.name.name,
                    signature,
                    site,
                )?
            {
                return Ok(Some(true));
            }
        }
        let signature = self.unifier.try_apply(signature, site)?;
        let mut visited = List::new();
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        loop {
            remaining = remaining
                .checked_sub(1 + visited.len())
                .ok_or_else(|| unavailable(site, "too many delegated consuming methods"))?;
            let (subject, fact) = target;
            let protocol = Self::text_to_path(&fact.protocol);
            let key = (
                subject.clone(),
                fact.protocol.clone(),
                fact.selected_method.clone(),
            );
            if visited.contains(&key) {
                return Err(unavailable(site, "cyclic delegated consuming methods"));
            }
            visited.push(key);
            let requires = ReceiverResultRequirement {
                consuming_arguments: Some(fact.arguments),
                binding: ReceiverResultBinding::Application(List::from_single(
                    ConsumedApplicationPart::Parameter(fact.receiver_parameter),
                )),
                subject: subject.clone(),
                protocol: fact.protocol.clone(),
                method: fact.selected_method.clone(),
                input_name: None,
            };
            if !self.protocol_dispatch_type_is_known(&subject) {
                self.prove_receiver_result(&requires, site)?;
                return Ok(Some(true));
            }
            let bound = crate::protocol::ProtocolBound::simple(protocol.clone());
            self.load_source_bound_implementations(
                &subject,
                &bound,
                &[],
                &Default::default(),
                site,
            )?;
            let methods = self.applied_protocol_methods_in_hierarchy(
                &fact.protocol,
                &[],
                ProtocolMethodReceiver::Call(&subject),
                &fact.selected_method,
                site,
            )?;
            let [member] = methods.as_slice() else {
                return Err(unavailable(
                    site,
                    "cannot select the delegated consuming method",
                ));
            };
            if member.owner != fact.protocol
                || !member.arguments.is_empty()
                || member.method.receiver_kind() != Some(ReceiverKind::SelfValue)
                || !matches!(&member.method.ty, Type::Function{params,..} if params.len()==usize::from(fact.arguments))
            {
                return Err(unavailable(
                    site,
                    "the selected consuming method differs from the checked delegation",
                ));
            }
            let selected = {
                let registry = self.protocol_checker.read();
                registry
                    .find_impl_for_instantiation(&subject, &protocol, &[])
                    .and_then(|(block, _)| {
                        registry.source_member_for_implementation(block, &fact.selected_method)
                    })
            };
            let Some((owner, block, index)) = selected else {
                return Err(unavailable(
                    site,
                    "cannot obtain the selected implementation of the delegated call",
                ));
            };
            if let Some(index) = index {
                let ImplItemKind::Function(function) = &block.items[index].kind else {
                    return Err(unavailable(
                        site,
                        "the delegated declaration is not a method",
                    ));
                };
                if let Some(next) =
                    self.selected_delegate(&subject, &owner, &block, function, site)?
                {
                    target = next;
                    continue;
                }
                if self.checked_consuming_parameter_return(&owner, &block, function)?
                    || self
                        .checked_value_callback_override(&subject, &owner, &block, function, site)?
                {
                    return Ok(Some(true));
                }
                return Err(unavailable(
                    site,
                    "the selected override has no checked consuming result",
                ));
            }
            if self.check_consumed_default_result(
                &subject,
                &protocol,
                &fact.selected_method,
                &signature,
                site,
            )? {
                return Ok(Some(true));
            }
            return Err(unavailable(
                site,
                "cannot establish the result of the delegated consuming default",
            ));
        }
    }
}
