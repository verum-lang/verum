use super::TypeChecker;
use super::protocol_methods::ProtocolMethodReceiver;
use crate::context::{ReceiverResultBinding, ReceiverResultRequirement, TypeScheme};
use crate::core_metadata::ReceiverKind;
use crate::protocol::ProtocolBound;
use crate::ty::TypeVar;
use crate::{Type, TypeError};
use verum_ast::source_signature::{
    checked_receiver_writes, result_mutator_parameters, unary_mutator,
};
use verum_ast::ty::{GenericParamKind, ReceiverResultCondition};
use verum_ast::{Expr, ExprKind, FunctionDecl, Span};
use verum_common::{List, Map, Text};

pub(super) fn needs_result_mutator_evidence(function: &FunctionDecl) -> bool {
    !result_mutator_parameters(function).is_empty()
        && !super::callable_properties::is_volatile_pointee_load(function)
}

fn unavailable(site: Span, message: impl Into<Text>) -> TypeError {
    TypeError::OtherWithCodeSpanned {
        code: "E312".into(),
        msg: message.into(),
        span: site,
    }
}

#[derive(Debug)]
pub(super) struct ResultMutators {
    parameters: Map<TypeVar, u16>,
    pub(super) requirements: List<ReceiverResultCondition>,
}

impl ResultMutators {
    fn require(&mut self, condition: ReceiverResultCondition) {
        if !self.requirements.contains(&condition) {
            self.requirements.push(condition);
        }
    }
}

impl TypeChecker {
    pub(super) fn result_mutator_scope(&self, function: &FunctionDecl) -> Option<ResultMutators> {
        if (function.is_method() || self.in_impl_block)
            && !self
                .source_type_registration
                .consumed_mutation_scope
                .is_some_and(|(owner, _)| owner == function.span)
        {
            return None;
        }
        let mut parameters = Map::new();
        for index in result_mutator_parameters(function) {
            let GenericParamKind::Type { name, .. } = &function.generics[usize::from(index)].kind
            else {
                return None;
            };
            let Some(Type::Var(variable)) = self.ctx.lookup_type(name.as_str()) else {
                return None;
            };
            parameters.insert(*variable, index);
        }
        (!parameters.is_empty()).then_some(ResultMutators {
            parameters,
            requirements: List::new(),
        })
    }

    /// Keep a previous receiver's loans along with the actual value's loans.
    /// A later installation of this declaration must check the same member
    /// on the actual receiver and its instantiated protocol arguments.
    pub(super) fn accumulate_result_input(
        &mut self,
        receiver: &Expr,
        args: &[Expr],
        params: Option<&[Type]>,
        output: &Type,
        selected: Option<&crate::type_registry::BoundMember>,
        site: Span,
    ) -> crate::Result<bool> {
        if self.closure_return_depth().is_some() || !self.types_equivalent(output, &Type::Unit) {
            return Ok(false);
        }
        let Some(scope) = self.source_type_registration.result_mutators.as_ref() else {
            return Ok(false);
        };
        let Some(selected) = selected else {
            return Ok(false);
        };
        let Type::Var(variable) = selected.receiver else {
            return Ok(false);
        };
        let Some(&parameter) = scope.parameters.get(&variable) else {
            return Ok(false);
        };
        let ExprKind::Path(path) = &receiver.kind else {
            return Ok(false);
        };
        if path.as_ident().is_none()
            || selected.kind != ReceiverKind::SelfMut
            || !self.unifier.is_rigid(variable)
            || self.deref_adjustments.contains_key(&receiver.span)
        {
            return Ok(false);
        }
        let ([input], Some([ty])) = (args, params) else {
            return Ok(false);
        };
        if self.deref_adjustments.contains_key(&input.span)
            || self
                .type_registry
                .lookup_expr(input.span)
                .is_none_or(|value| !self.types_equivalent(value, ty))
        {
            return Ok(false);
        }
        let requirement = ReceiverResultCondition {
            parameter,
            protocol: selected.protocol.clone(),
            method: selected.name.clone(),
        };
        if !self.retain_slot_payload(receiver, input, ty, site)? {
            return Ok(false);
        }
        self.source_type_registration
            .result_mutators
            .as_mut()
            .expect("active result binder")
            .require(requirement);
        Ok(true)
    }

    fn mutator_requirement<'a>(
        &self,
        condition: &ReceiverResultCondition,
        receiver: &Type,
        bounds: impl Iterator<Item = &'a ProtocolBound>,
        site: Span,
    ) -> crate::Result<ReceiverResultRequirement> {
        let unavailable = || {
            unavailable(
                site,
                format!(
                    "cannot select the unary mutable member {}.{} on result parameter {}",
                    condition.protocol, condition.method, condition.parameter
                ),
            )
        };
        let mut arguments = None;
        let positive_bounds: List<ProtocolBound> = bounds
            .filter(|bound| !bound.is_negative)
            .cloned()
            .collect();
        let premises = [crate::protocol::WhereClause {
            ty: receiver.clone(),
            bounds: positive_bounds.clone(),
        }];
        for bound in &positive_bounds {
            let name = self.path_to_string(&bound.protocol);
            let Ok(candidates) = self.applied_protocol_methods_in_hierarchy(
                &name,
                &bound.args,
                ProtocolMethodReceiver::DeclaredCall {
                    receiver,
                    premises: &premises,
                },
                &condition.method,
                site,
            ) else {
                continue;
            };
            for candidate in candidates {
                if candidate.owner != condition.protocol
                    || candidate.method.receiver_kind() != Some(ReceiverKind::SelfMut)
                {
                    continue;
                }
                let Type::Function {
                    params,
                    return_type,
                    contexts,
                    ..
                } = &candidate.method.ty
                else {
                    return Err(unavailable());
                };
                if params.len() != 1
                    || !self.types_equivalent(return_type, &Type::Unit)
                    || candidate.method.is_async
                    || !candidate.method.context_requirements.is_empty()
                    || contexts.as_ref().is_some_and(|c| !c.is_empty())
                    || !candidate.method.type_param_names.is_empty()
                    || candidate.method.scope.as_ref().is_none_or(|scope| {
                        scope.requires_unsafe
                            || scope.is_generator
                            || scope.is_variadic
                            || scope.extern_abi.is_some()
                    })
                {
                    return Err(unavailable());
                }
                if arguments
                    .as_ref()
                    .is_some_and(|previous| previous != &candidate.arguments)
                {
                    return Err(unavailable());
                }
                arguments = Some(candidate.arguments);
            }
        }
        Ok(ReceiverResultRequirement {
            subject: receiver.clone(),
            protocol: condition.protocol.clone(),
            method: condition.method.clone(),
            input_name: None,
            consuming_arguments: None,
            binding: ReceiverResultBinding::Mutator {
                arguments: arguments.ok_or_else(unavailable)?,
            },
        })
    }

    pub(super) fn result_mutator_requirements(
        &self,
        function: &FunctionDecl,
        scheme: &TypeScheme,
    ) -> crate::Result<List<ReceiverResultRequirement>> {
        let mut required = List::new();
        let Some(contract) = checked_receiver_writes(function).or_else(|| {
            function
                .body
                .is_some()
                .then(|| self.type_registry.receiver_write_contract(&function.name))
                .flatten()
        }) else {
            return Ok(required);
        };
        for condition in &contract.required {
            let invalid = || {
                unavailable(
                    function.span,
                    "the receiver-write requirement lacks its declared type parameter",
                )
            };
            let Some(GenericParamKind::Type { name, .. }) = function
                .generics
                .get(usize::from(condition.parameter))
                .map(|p| &p.kind)
            else {
                return Err(invalid());
            };
            let Some(Type::Var(variable)) = self.ctx.lookup_type(name.as_str()) else {
                return Err(invalid());
            };
            required.push(
                self.mutator_requirement(
                    condition,
                    &Type::Var(*variable),
                    scheme
                        .var_protocol_bounds
                        .get(variable)
                        .into_iter()
                        .flatten()
                        .chain(
                            scheme
                                .where_clauses
                                .iter()
                                .filter(|c| c.ty == Type::Var(*variable))
                                .flat_map(|c| &c.bounds),
                        ),
                    function.span,
                )?,
            );
        }
        Ok(required)
    }

    pub(super) fn default_mutator_requirements(
        &self,
        scope: &crate::protocol::ProtocolMethodScope,
        receiver: &Type,
        name: &Text,
    ) -> crate::Result<List<ReceiverResultRequirement>> {
        let mut obligations = List::new();
        let Some(source) = &scope.result_mutators else {
            return Ok(obligations);
        };
        for &parameter in &source.parameters {
            let Some(variable) = scope.binders.local.get(usize::from(parameter)) else {
                return Err(unavailable(
                    source.site,
                    "the default mutator has no such declared result parameter",
                ));
            };
            let bounds = scope
                .protocol_bounds
                .get(variable)
                .into_iter()
                .flatten()
                .chain(
                    scope
                        .where_clauses
                        .iter()
                        .filter(|clause| clause.ty == Type::Var(*variable))
                        .flat_map(|clause| &clause.bounds),
                )
                .cloned()
                .collect();
            obligations.push(ReceiverResultRequirement {
                subject: Type::Var(*variable),
                protocol: source.protocol.clone(),
                method: name.clone(),
                input_name: None,
                consuming_arguments: None,
                binding: ReceiverResultBinding::DefaultMutator {
                    parameter,
                    receiver: receiver.clone(),
                    arguments: source.arguments.clone(),
                    bounds,
                },
            });
        }
        Ok(obligations)
    }

    pub(super) fn check_default_mutator_parameter(
        &mut self,
        condition: &ReceiverResultRequirement,
        subject: &Type,
        site: Span,
    ) -> crate::Result<()> {
        let ReceiverResultBinding::DefaultMutator {
            parameter,
            receiver,
            arguments,
            bounds,
        } = &condition.binding
        else {
            return Err(unavailable(site, "invalid accumulator method requirement"));
        };
        let receiver = self.unifier.try_apply(receiver, site)?;
        let arguments = arguments
            .iter()
            .map(|arg| self.unifier.try_apply(arg, site))
            .collect::<crate::Result<List<_>>>()?;
        let declaring = &condition.protocol;
        let member = &condition.method;
        let missing = || {
            unavailable(
                site,
                format!(
                    "the selected method {declaring}.{member} for {receiver} lacks its checked accumulator requirements"
                ),
            )
        };
        let path = Self::text_to_path(declaring);
        let bound = ProtocolBound {
            args: arguments.clone(),
            ..ProtocolBound::simple(path.clone())
        };
        self.load_source_bound_implementations(&receiver, &bound, &[], &Default::default(), site)?;
        let (protocol, selected) = {
            let protocols = self.protocol_checker.read();
            let protocol = protocols
                .get_protocol_definition(declaring)
                .cloned()
                .ok_or_else(missing)?;
            let (implementation, _) = protocols
                .find_impl_for_instantiation(&receiver, &path, &arguments)
                .ok_or_else(missing)?;
            let selected = protocols
                .source_member_for_implementation(implementation, member)
                .ok_or_else(missing)?;
            (protocol, selected)
        };
        let (impl_owner, block, index) = selected;
        let writes = if let Some(index) = index {
            let Some(verum_ast::decl::ImplItemKind::Function(function)) =
                block.items.get(index).map(|row| &row.kind)
            else {
                return Err(missing());
            };
            let Some(header) = self.selected_source_method_header(&impl_owner, function, None, site)?
            else {
                return Ok(());
            };
            checked_receiver_writes(&header)
                .cloned()
                .ok_or_else(missing)?
        } else {
            let declaration = protocol.methods.get(member).ok_or_else(missing)?;
            if !declaration.has_default {
                return Err(missing());
            }
            if let Some(known) = declaration
                .scope
                .as_ref()
                .and_then(|scope| scope.result_mutators.as_ref())
                .and_then(|body| body.checked.as_ref())
            {
                known.clone()
            } else {
                let Some(header) = self.selected_default_mutator_header(&protocol, member, site)?
                else {
                    return Ok(());
                };
                checked_receiver_writes(&header)
                    .cloned()
                    .ok_or_else(missing)?
            }
        };
        for required in writes
            .required
            .iter()
            .filter(|required| required.parameter == *parameter)
        {
            let obligation = self.mutator_requirement(required, subject, bounds.iter(), site)?;
            let ReceiverResultBinding::Mutator { arguments } = &obligation.binding else {
                return Err(missing());
            };
            self.prove_result_mutator(
                subject,
                &required.protocol,
                &required.method,
                arguments,
                site,
            )?;
        }
        Ok(())
    }

    pub(super) fn prove_result_mutator(
        &mut self,
        subject: &Type,
        protocol: &Text,
        member: &Text,
        arguments: &[Type],
        site: Span,
    ) -> crate::Result<()> {
        let invalid = || {
            unavailable(
                site,
                format!(
                    "cannot establish the input write bound of selected mutator {protocol}.{member} for {subject}"
                ),
            )
        };
        let arguments: List<_> = arguments
            .iter()
            .map(|arg| {
                let applied = self.unifier.try_apply(arg, site)?;
                Ok(self.resolve_assoc_projections_deep(&applied))
            })
            .collect::<crate::Result<_>>()?;
        if let Type::Var(variable) = subject
            && self.unifier.is_rigid(*variable)
            && let Some(scope) = &self.source_type_registration.result_mutators
            && let Some(&parameter) = scope.parameters.get(variable)
        {
            let condition = ReceiverResultCondition {
                parameter,
                protocol: protocol.clone(),
                method: member.clone(),
            };
            let requirement = self.mutator_requirement(
                &condition,
                subject,
                self.get_type_var_bounds(variable).iter(),
                site,
            )?;
            if !matches!(requirement.binding,ReceiverResultBinding::Mutator{arguments:ref declared} if declared.len()==arguments.len()&&declared.iter().zip(&arguments).all(|(a,b)|self.types_equivalent(a,b)))
            {
                return Err(invalid());
            }
            self.source_type_registration
                .result_mutators
                .as_mut()
                .expect("active result binder")
                .require(condition);
            return Ok(());
        }
        if !self.protocol_dispatch_type_is_known(subject) {
            return Err(invalid());
        }
        let bound = ProtocolBound {
            args: arguments.clone(),
            ..ProtocolBound::simple(Self::text_to_path(protocol))
        };
        self.load_source_bound_implementations(subject, &bound, &[], &Default::default(), site)?;
        let (owner, block, index) = {
            let protocols = self.protocol_checker.read();
            let (selected,_)=protocols.find_impl_for_instantiation(subject,&bound.protocol,&arguments)
                .ok_or_else(||unavailable(site,format!("the result type {subject} has no selected implementation of {protocol} for the mutator {member}")))?;
            protocols.method_source_for_implementation(selected,member)
                .ok_or_else(||unavailable(site,format!("the selected implementation {protocol} for {subject} has no checked declaration for mutator {member}")))?
        };
        let Some(verum_ast::decl::ImplItemKind::Function(function)) =
            block.items.get(index).map(|row| &row.kind)
        else {
            return Err(invalid());
        };
        if !unary_mutator(function) {
            return Err(invalid());
        }
        let Some(checked) = self.selected_source_method_header(&owner, function, None, site)? else {
            return Ok(());
        };
        match checked_receiver_writes(&checked) {
            Some(verified) if verified.input_bounded => Ok(()),
            Some(_) => Err(invalid()),
            None => Err(unavailable(
                site,
                format!(
                    "the selected mutator {protocol}.{member} for {subject} lacks a checked input write bound"
                ),
            )),
        }
    }
}
