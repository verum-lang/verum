use super::TypeChecker;
use crate::context::{ReceiverResultBinding, ReceiverResultRequirement};
use crate::protocol::{FactoryForward, ProtocolMethodScope};
use crate::{Type, TypeError};
use verum_ast::source_signature::ResultFactory;
use verum_ast::{ExprKind, FunctionBody, FunctionDecl, Span};
use verum_common::{List, Shared, Text};

fn unavailable(site: Span, message: impl Into<Text>) -> TypeError {
    TypeError::OtherWithCodeSpanned {
        code: "E312".into(),
        msg: message.into(),
        span: site,
    }
}

/// Only a direct transfer of this owned receiver can certify that its selected
/// static factory determines the result. Other expressions use ordinary loan checking.
pub(super) fn source_forward(
    function: &FunctionDecl,
    body: &FunctionBody,
) -> Option<FactoryForward> {
    let parameter = verum_ast::source_signature::result_factory_parameter(function)?;
    let tail = match body {
        FunctionBody::Block(block) if block.stmts.is_empty() => block.expr.as_deref()?,
        FunctionBody::Expr(value) => value,
        _ => return None,
    };
    let ExprKind::MethodCall {
        receiver,
        method,
        args,
        ..
    } = &tail.kind
    else {
        return None;
    };
    let [input] = args.as_slice() else {
        return None;
    };
    let ExprKind::Path(input) = &input.kind else {
        return None;
    };
    if !matches!(
        input.segments.as_slice(),
        [verum_ast::PathSegment::SelfValue]
    ) && !input.as_ident().is_some_and(|id| id.as_str() == "self")
    {
        return None;
    }
    let ExprKind::Path(factory) = &receiver.kind else {
        return None;
    };
    let verum_ast::ty::GenericParamKind::Type { name, .. } =
        &function.generics[usize::from(parameter)].kind
    else {
        return None;
    };
    if factory.as_ident()?.name != name.name {
        return None;
    }
    Some(FactoryForward {
        parameter,
        member: method.name.clone(),
        protocol: None,
        site: tail.span,
    })
}

pub(super) fn method_forward(
    function: &FunctionDecl,
    body: Option<&FunctionBody>,
) -> Option<FactoryForward> {
    if let Some(known) = verum_ast::source_signature::checked_result_factory(function) {
        return known.as_ref().map(|fact| FactoryForward {
            parameter: fact.parameter,
            protocol: Some(fact.protocol.clone()),
            member: fact.member.clone(),
            site: function.span,
        });
    }
    source_forward(function, body?)
}

impl TypeChecker {
    pub(super) fn record_static_factory(
        &mut self,
        site: Span,
        subject: &Type,
        result: &Type,
        owner: &Text,
        member: &Text,
    ) -> bool {
        let Some((function, forward)) = &self.source_type_registration.result_factory_site else {
            return false;
        };
        if forward.site != site
            || member != &forward.member
            || !self.types_equivalent(subject, result)
            || self.closure_return_depth().is_some()
        {
            return false;
        }
        self.type_registry.set_result_factory(
            *function,
            ResultFactory {
                parameter: forward.parameter,
                protocol: owner.clone(),
                member: member.clone(),
            },
        );
        true
    }

    pub(super) fn result_factory_requirement(
        &self,
        scope: &ProtocolMethodScope,
        receiver: &Type,
        fact: &FactoryForward,
    ) -> crate::Result<Option<ReceiverResultRequirement>> {
        let invalid = || {
            unavailable(
                fact.site,
                "cannot select the declared result type's static factory",
            )
        };
        let variable = scope
            .binders
            .local
            .get(usize::from(fact.parameter))
            .ok_or_else(invalid)?;
        let factory = Type::Var(*variable);
        let bounds = scope
            .protocol_bounds
            .get(variable)
            .into_iter()
            .flatten()
            .chain(
                scope
                    .where_clauses
                    .iter()
                    .filter(|clause| clause.ty == factory)
                    .flat_map(|clause| &clause.bounds),
            );
        let candidates = self.static_protocol_members(&factory, bounds, &fact.member, fact.site)?;
        let [candidate] = candidates.as_slice() else {
            return Err(invalid());
        };
        let Some(declaration) = &candidate.method.scope else {
            return Err(invalid());
        };
        if !declaration.checks_implementation_inputs && fact.protocol.is_none() {
            return Ok(None);
        }
        if !declaration.checks_implementation_inputs
            || fact
                .protocol
                .as_ref()
                .is_some_and(|owner| owner != &candidate.owner)
            || !matches!(&candidate.method.ty, Type::Function { params, return_type, .. }
                if matches!(params.as_slice(), [Type::Var(input)] if declaration.binders.local.contains(input))
                    && self.types_equivalent(return_type, &factory))
        {
            return Err(invalid());
        }
        Ok(Some(ReceiverResultRequirement {
            consuming_arguments: None,
            subject: factory,
            protocol: candidate.owner.clone(),
            method: fact.member.clone(),
            input_name: None,
            binding: ReceiverResultBinding::StaticFactory {
                input: receiver.clone(),
                arguments: candidate.arguments.clone(),
            },
        }))
    }

    pub(super) fn prove_result_factory(
        &mut self,
        requirement: &ReceiverResultRequirement,
        factory: &Type,
        input: &Type,
        arguments: &[Type],
        site: Span,
    ) -> crate::Result<()> {
        let invalid = || {
            unavailable(
                site,
                format!(
                    "cannot verify the selected static factory {}.{} for {factory}",
                    requirement.protocol, requirement.method
                ),
            )
        };
        if !self.protocol_dispatch_type_is_known(factory) {
            return Err(invalid());
        }
        let input = self.unifier.try_apply(input, site)?;
        let args: List<_> = arguments
            .iter()
            .map(|arg| {
                let applied = self.unifier.try_apply(arg, site)?;
                Ok(self.resolve_assoc_projections_deep(&applied))
            })
            .collect::<crate::Result<_>>()?;
        let (owner, block, index) = {
            let protocols = self.protocol_checker.read();
            let (selected, _) = protocols
                .find_impl_for_instantiation(
                    factory,
                    &Self::text_to_path(&requirement.protocol),
                    &args,
                )
                .ok_or_else(invalid)?;
            protocols
                .method_source_for_implementation(selected, &requirement.method)
                .ok_or_else(invalid)?
        };
        let Some(verum_ast::decl::ImplItemKind::Function(function)) =
            block.items.get(index).map(|item| &item.kind)
        else {
            return Err(invalid());
        };
        let graph = Shared::new(parking_lot::RwLock::new(
            self.module_registry.read().clone(),
        ));
        let mut remaining = super::callable_properties::MAX_SOURCE_CALL_STEPS;
        let checked = self.checked_applied_source_signature(
            &owner,
            &Shared::new(function.clone()),
            true,
            &graph,
            &mut remaining,
            site,
        )?;
        self.check_static_input_results(
            &owner,
            &checked,
            std::slice::from_ref(&input),
            factory,
            site,
        )
    }
}
