//! Protocol methods retain the exact variables of their declaration telescope.

use super::TypeChecker;
use crate::{
    Result, TypeError,
    context::TypeScheme,
    protocol::{ProtocolConstraints, ProtocolMethod, ProtocolMethodScope},
    ty::{Type, TypeVar},
};
use verum_ast::{
    FunctionDecl, GenericParam, Span,
    decl::FunctionParamKind,
    ty::{GenericParamKind, TypeBoundKind},
};
use verum_common::{List, Map, Text};

/// A declaration's Self stays abstract during signature comparison. The
/// implementation receiver instantiates the arguments of its ancestors.
#[derive(Clone, Copy)]
pub(super) enum ProtocolMethodReceiver<'a> {
    Call(&'a Type),
    /// Inspecting a protocol method on a declared signature's generic receiver
    /// under that signature's own protocol premises, before a body scope
    /// installs them into `type_var_bounds`.
    DeclaredCall {
        receiver: &'a Type,
        premises: &'a [crate::protocol::WhereClause],
    },
    Conformance { declared: &'a Type, implementing: &'a Type },
}

impl<'a> ProtocolMethodReceiver<'a> {
    fn declared(self) -> &'a Type {
        match self {
            Self::Call(ty)
            | Self::DeclaredCall { receiver: ty, .. }
            | Self::Conformance { declared: ty, .. } => ty,
        }
    }

    fn implementing(self) -> &'a Type {
        match self {
            Self::Call(ty)
            | Self::DeclaredCall { receiver: ty, .. }
            | Self::Conformance { implementing: ty, .. } => ty,
        }
    }
}

pub(super) struct AppliedProtocolMethod {
    pub owner: Text,
    pub arguments: List<Type>,
    pub method: ProtocolMethod,
}

fn invalid(span: Span, message: impl Into<Text>) -> TypeError {
    TypeError::OtherWithCodeSpanned {
        code: "E405".into(),
        msg: message.into(),
        span,
    }
}

impl TypeChecker {
    pub(super) fn lexical_receiver_bounds(&self, ty: &Type) -> List<crate::protocol::ProtocolBound> {
        let mut bounds = match ty {
            Type::Var(variable) => self.get_type_var_bounds(variable),
            _ => List::new(),
        };
        let receiver = self.unifier.apply(ty);
        for premise in &self.source_type_registration.projection_assumptions {
            if self.unifier.apply(&premise.ty) == receiver {
                for bound in &premise.bounds {
                    if !bounds.contains(bound) { bounds.push(bound.clone()); }
                }
            }
        }
        bounds
    }

    pub(super) fn static_protocol_members<'a>(
        &self,
        receiver: &Type,
        bounds: impl Iterator<Item = &'a crate::protocol::ProtocolBound>,
        method: &Text,
        span: Span,
    ) -> Result<List<AppliedProtocolMethod>> {
        let mut candidates = List::new();
        for bound in bounds.filter(|bound| !bound.is_negative) {
            let owner = self.path_to_string(&bound.protocol);
            for candidate in self.applied_protocol_methods_in_hierarchy(
                &owner, &bound.args, ProtocolMethodReceiver::Call(receiver), method, span,
            )? {
                if candidate.method.receiver_kind() == Some(crate::core_metadata::ReceiverKind::None)
                    && !candidates.iter().any(|other: &AppliedProtocolMethod|
                        other.owner == candidate.owner && other.arguments == candidate.arguments)
                {
                    candidates.push(candidate);
                }
            }
        }
        Ok(candidates)
    }

    /// Select a static protocol member from the premises of the lexical type
    /// parameter or associated projection that appears before the dot.
    pub(super) fn bounded_static_call(
        &mut self, receiver: &verum_ast::Expr, method: &verum_ast::Ident,
        arguments: &List<verum_ast::GenericArg>, operands: &[verum_ast::Expr], span: Span,
    ) -> Result<Option<super::InferResult>> {
        let (ty, requires_bound) = match &receiver.kind {
            verum_ast::ExprKind::Path(path) if path.as_ident().is_some_and(|name| name.as_str() == "Self") => {
                // In a default body the declaration owns a fresh, universally
                // quantified Self with the exact applied protocol as its premise.
                let Some(ty @ Type::Var(_)) = self.current_self_type.clone() else { return Ok(None) };
                (ty, true)
            }
            verum_ast::ExprKind::Path(path) => {
                let Some(name) = path.as_ident() else { return Ok(None) };
                if self.ctx.env.is_locally_bound_value(name.as_str())
                    || self.ctx.env.get_type_param(name.as_str()).is_none()
                {
                    return Ok(None);
                }
                let Some(ty @ Type::Var(_)) = self.lookup_decl_param(name.as_str())
                    .or_else(|| self.ctx.lookup_type(name.as_str())).cloned()
                else { return Ok(None) };
                (ty, false)
            }
            _ => {
                let Some(ast) = receiver.associated_type_designator(|name| {
                    (name == "Self" && self.current_self_type.is_some())
                        || self.ctx.env.is_type_parameter_mirror(name)
                        || (!self.ctx.env.is_locally_bound_value(name)
                            && self.lookup_decl_param(name).is_some())
                }) else { return Ok(None) };
                (self.ast_to_type(&ast)?, true)
            }
        };
        let bounds = self.lexical_receiver_bounds(&ty);
        let candidates = self.static_protocol_members(&ty, bounds.iter(), &method.name, span)?;
        let selected = match candidates.as_slice() {
            [candidate] => candidate,
            [] if !requires_bound => return Ok(None),
            [] => return Err(invalid(span, format!("no bound on `{ty}` declares static member `{method}`"))),
            _ => return Err(invalid(span, format!("multiple bounds on `{ty}` declare static member `{method}`"))),
        };
        let signature = self.instantiate_applied_protocol_method(&selected.method, &ty, arguments, span)?;
        let signature = match selected.method.scope.as_ref().and_then(|scope| scope.term_owner.as_ref()) {
            Some(owner) => self.apply_term_inputs(&signature, owner, None, operands, span)?,
            None => signature,
        };
        let Type::Function { params, return_type, contexts, .. } = &signature else {
            return Err(TypeError::NotAFunction { ty: signature.to_string().into(), span });
        };
        if let Some(contexts) = contexts {
            self.check_callable_contexts(contexts, span)?;
        }
        if params.len() != operands.len() {
            return Err(self.arity_error(method.name.clone(), params.len(), operands.len(), span));
        }
        self.check_static_call_arguments(operands, params)?;
        let mut result = self.unifier.apply(return_type);
        if let verum_ast::ExprKind::Path(path) = &receiver.kind
            && let Some(ident) = path.as_ident()
            && ident.as_str() != "Self"
        {
            result.substitute_self_in_eq_types(&ident.name);
        }
        let requires_input_check = selected.method.scope.as_ref().is_some_and(|scope| scope.checks_implementation_inputs)
            && self.carries_stored_loan(&result);
        let verified_factory = requires_input_check
            && self.record_static_factory(span, &ty, &result, &selected.owner, &method.name);
        if requires_input_check && !verified_factory {
            return Err(TypeError::OtherWithCodeSpanned {
                code: "E312".into(),
                msg: format!("cannot verify input obligations of the unselected static implementation of {method} on {ty}").into(),
                span,
            });
        }
        self.register_selected_protocol_member(
            span, &signature, &selected.method, &selected.owner, &selected.arguments, &ty, receiver,
        )?;
        Ok(Some(super::InferResult {
            verified_consumed_payload: verified_factory,
            ..super::InferResult::method(result, Some(crate::core_metadata::ReceiverKind::None))
        }))
    }

    pub(super) fn elaborate_protocol_method(
        &mut self,
        owner: &[GenericParam],
        declaring_protocol: Option<&Text>,
        constraints: &ProtocolConstraints,
        method: &FunctionDecl,
        has_default: bool,
        default_body: Option<&verum_ast::FunctionBody>,
    ) -> Result<ProtocolMethod> {
        let mut frame = indexmap::IndexMap::new();
        let borrowed_callback_results = if let Some(header) = verum_ast::source_signature::checked_borrowed_callback_results(method) {
            List::from(header)
        } else if let Some(body) = method.body.as_ref().or(default_body) {
            super::borrowed_callback_results::BorrowedCallbackSites::for_body(self, method, Some(body)).conditions().collect()
        } else {
            // An abstract method does not identify a particular implementation.
            verum_ast::source_signature::borrowed_callback_parameters(method)
        };
        let mut scope = ProtocolMethodScope {
            scoped_inputs: verum_ast::source_signature::scoped_borrow_operands(method)
                .map_err(super::scoped_inputs::invalid)?,
            borrowed_callback_results,
            checks_pure_callable_results: verum_ast::source_signature::needs_pure_callable_results(method),
            nested_callback_inputs: verum_ast::source_signature::nested_callback_parameters(method)
                .into_iter().map(|condition|(condition.callback,method.span)).collect(),
            checks_consumed_result: verum_ast::source_signature::needs_checked_consumed_default(method),
            checked_receiver_borrows: method.body.is_some()
                || verum_ast::source_signature::has_checked_consumed_receiver_borrows(method),
            result_factory: super::result_factories::method_forward(method, method.body.as_ref().or(default_body)),
            checks_implementation_inputs: verum_ast::source_signature::needs_checked_consumed_results(method),
            consumed_results: verum_ast::source_signature::checked_consumed_results(method).map(List::from),
            requires_unsafe: method.is_unsafe,
            is_generator: method.is_generator,
            extern_abi: method.extern_abi.clone(),
            is_variadic: method.is_variadic,
            ..ProtocolMethodScope::default()
        };
        for (position, parameter) in owner.iter().enumerate() {
            let name = match &parameter.kind {
                GenericParamKind::Type { name, .. } | GenericParamKind::Meta { name, .. }
                | GenericParamKind::Const { name, .. } => name,
                _ => return Err(invalid(parameter.span, "protocol method owner parameter has no supported signature representation")),
            };
            let binder = match constraints {
                ProtocolConstraints::Declared { parameters, .. } => parameters[position].clone(),
                _ if matches!(parameter.kind, GenericParamKind::Type { .. }) => crate::context::GenericBinder::Type(TypeVar::fresh()),
                _ => crate::context::GenericBinder::Value(self.source_value_parameter(parameter)?),
            };
            frame.insert(name.name.clone(), binder.declaration_type().map_err(|message| invalid(parameter.span, message))?);
            scope.binders.owner.push((position, binder));
        }
        let parameters = verum_ast::source_signature::result_mutator_parameters(method);
        if has_default
            && verum_ast::source_signature::needs_checked_consumed_default(method)
            && !parameters.is_empty()
            && let Some(declaring) = declaring_protocol
        {
            let arguments = scope
                .binders
                .owner
                .iter()
                .map(|(_, binder)| {
                    binder
                        .declaration_type()
                        .map_err(|why| invalid(method.span, why))
                })
                .collect::<Result<_>>()?;
            scope.result_mutators = Some(crate::protocol::ProtocolResultMutators {
                protocol: declaring.clone(),
                site: method.span,
                arguments,
                parameters,
                checked: verum_ast::source_signature::checked_receiver_writes(method).cloned(),
            });
        }
        let mut names = List::new();
        for parameter in &method.generics {
            match &parameter.kind {
                GenericParamKind::Type { name, .. } => {
                    let variable = TypeVar::fresh();
                    frame.insert(name.name.clone(), Type::Var(variable));
                    names.push(name.name.clone());
                    scope.binders.local.push(variable);
                }
                _ => {
                    return Err(invalid(
                        parameter.span,
                        "protocol method value, higher-kinded, level and context parameters need a quantified signature carrier",
                    ));
                }
            }
        }
        // Source declaration frames take precedence over flat context aliases.
        // A single frame also ensures that local parameters shadow owner names.
        self.push_decl_param_frame(frame);
        let saved_source_scope = std::mem::replace(&mut self.resolving_source_signature, true);
        let saved_self = self.current_self_type.clone();
        let receiver = Type::Named {
            path: verum_ast::Path::single(verum_ast::Ident::new("Self", method.span)),
            args: List::new(),
        };
        self.set_current_self_type(Some(receiver));
        let assumption_base = self.source_type_registration.projection_assumptions.len();
        let callable_base = self.source_type_registration.callable_assumptions.len();
        let equality_depth = self.source_type_registration.type_equalities.len();
        let result = (|| -> Result<_> {
            let mut type_bounds: Map<Text, List<Type>> = Map::new();
            for (parameter, variable) in method.generics.iter().zip(&scope.binders.local) {
                let (name, bounds) = match &parameter.kind {
                    GenericParamKind::Type { name, bounds, .. }
                    | GenericParamKind::HigherKinded { name, bounds, .. }
                    | GenericParamKind::KindAnnotated { name, bounds, .. } => (name, bounds),
                    _ => unreachable!(),
                };
                let mut protocol_bounds = List::new();
                for bound in bounds {
                    match &bound.kind {
                        TypeBoundKind::Callable(ty)
                            if matches!(
                                ty.kind.callable_form(),
                                verum_ast::TypeKind::Function { .. }
                                    | verum_ast::TypeKind::Rank2Function { .. }
                            ) =>
                        {
                            let contract = self.ast_to_type(ty)?;
                            self.source_type_registration.callable_assumptions
                                .push((Type::Var(*variable), contract.clone()));
                            type_bounds
                                .entry(name.name.clone())
                                .or_insert_with(List::new)
                                .push(contract);
                        }
                        _ => protocol_bounds.extend(self.convert_type_bounds_for_receiver(
                            std::slice::from_ref(bound),
                            Some(&Type::Var(*variable)),
                        )?),
                    }
                }
                if !protocol_bounds.is_empty() {
                    self.source_type_registration.projection_assumptions.push(crate::protocol::WhereClause {
                        ty: Type::Var(*variable), bounds: protocol_bounds.clone(),
                    });
                    if protocol_bounds.iter().any(|bound| bound.args.iter().chain(bound.associated_types.values())
                        .any(|ty| ty.contains_type(|part| part.self_projection_name().is_some())))
                    {
                        for premise in &self.source_type_registration.projection_assumptions {
                            if premise.ty.is_declared_self() && !scope.where_clauses.contains(premise) {
                                scope.where_clauses.push(premise.clone());
                            }
                        }
                    }
                    scope.protocol_bounds.insert(*variable, protocol_bounds);
                }
            }
            for clause in [
                method.generic_where_clause.as_ref(),
                method.meta_where_clause.as_ref(),
            ]
            .into_iter()
            .flatten()
            {
                for predicate in &clause.predicates {
                    if matches!(predicate.kind, verum_ast::ty::WherePredicateKind::ConsumedResults(_)
                        | verum_ast::ty::WherePredicateKind::ConsumedReceiverResults(_)) {
                        // Retained in the declaration scope above and discharged
                        // against the selected implementation at a consuming call.
                        continue;
                    }
                    // Implementation input conditions are applied from the selected
                    // declaration, with its own method parameters in scope.
                    if matches!(predicate.kind, verum_ast::ty::WherePredicateKind::ImplementationParameterResults(_)
                        | verum_ast::ty::WherePredicateKind::PureCallableResults(_)
                        | verum_ast::ty::WherePredicateKind::ProtocolPureCallableResults
                        | verum_ast::ty::WherePredicateKind::CheckedPureWrites
                        | verum_ast::ty::WherePredicateKind::ProtocolPureWrites
                        | verum_ast::ty::WherePredicateKind::CheckedPureOutput
                        | verum_ast::ty::WherePredicateKind::BorrowedCallbackResults(_) | verum_ast::ty::WherePredicateKind::RetainedCallbackResults(_) | verum_ast::ty::WherePredicateKind::NestedCallbackResults(_) | verum_ast::ty::WherePredicateKind::CapturedCallbackResults { .. } | verum_ast::ty::WherePredicateKind::ConsumedFactoryResult(_) | verum_ast::ty::WherePredicateKind::ReceiverWrites(_)) {
                        continue;
                    }
                    // A field-forwarding summary is consumed only after selecting this
                    // implementation on the concrete receiver and checking its field types.
                    if matches!(
                        predicate.kind,
                        verum_ast::ty::WherePredicateKind::SharedReceiverOrigin(_)
                        | verum_ast::ty::WherePredicateKind::SharedReceiverMappers(_)
                        | verum_ast::ty::WherePredicateKind::PayloadOnlyInputs(_)
                        | verum_ast::ty::WherePredicateKind::ForwardedBorrowedCall(_) | verum_ast::ty::WherePredicateKind::ReborrowedFieldCall(_)
                        | verum_ast::ty::WherePredicateKind::ConsumedReceiverBorrows
                    ) {
                        continue;
                    }
                    if let verum_ast::ty::WherePredicateKind::ConsumedApplications(requirements) = &predicate.kind {
                        // Only the empty attestation on a checked consuming default
                        // belongs to a method. Its receiver conditions are in scope.
                        if !requirements.is_empty() || !scope.checks_consumed_result
                            || scope.consumed_results.is_none()
                        {
                            return Err(invalid(predicate.span, "invalid consuming default mutation evidence"));
                        }
                        continue;
                    }
                    let verum_ast::ty::WherePredicateKind::Type { ty, bounds } = &predicate.kind
                    else {
                        return Err(invalid(
                            predicate.span,
                            "method value predicates need a checked dependent call obligation",
                        ));
                    };
                    let equalities = self.declared_where_equalities(ty, bounds)?;
                    let has_equations = !equalities.is_empty();
                    self.source_type_registration.type_equalities.extend(equalities.iter().cloned());
                    scope.type_equalities.extend(equalities);
                    let subject = self.ast_to_type(ty)?;
                    let bounds = self.convert_type_bounds_for_receiver(bounds, Some(&subject))?;
                    let projects_self = |ty: &Type| ty.contains_type(|part| part.self_projection_name().is_some());
                    let uses_self_family = projects_self(&subject) || bounds.iter().any(|bound|
                        bound.args.iter().chain(bound.associated_types.values()).any(projects_self));
                    if has_equations || uses_self_family {
                        // Preserve the declaring protocol of Self.Item before
                        // replacing Self with a concrete receiver in this method.
                        for premise in &self.source_type_registration.projection_assumptions {
                            if (has_equations || premise.ty.is_declared_self())
                                && !scope.where_clauses.contains(premise)
                            {
                                scope.where_clauses.push(premise.clone());
                            }
                        }
                    }
                    let clause = crate::protocol::WhereClause { ty: subject, bounds };
                    self.source_type_registration.projection_assumptions.push(clause.clone());
                    scope.where_clauses.push(clause);
                }
            }
            let (params, output) = self.callable_term_telescope(method, false)?;
            let output = output.unwrap_or(Type::Unit);
            let output = self.wrap_return_type_for_sig_full(
                output,
                &method.throws_clause,
                method.is_async,
                method.is_generator,
            );
            let contexts = if method.contexts.is_empty() {
                None
            } else {
                let requirement = self
                    .resolve_declared_callable_contexts(&method.contexts, method.span)
                    .map_err(|error| invalid(method.span, error.to_string()))?;
                Some(crate::di::requirement::ContextExpr::Concrete(requirement))
            };
            let ty = Type::Function {
                params,
                return_type: Box::new(output),
                contexts,
                type_params: List::new(),
                properties: None,
                property_requirement:
                    crate::computational_properties::PropertyRequirement::declared_function(
                        method.is_pure,
                        method.is_meta,
                    ),
            };
            let mut signature = ProtocolMethod::with_type_bounds(
                method.name.name.clone(),
                ty,
                has_default,
                names,
                type_bounds,
            );
            if signature.ty.contains_term_parameter() {
                scope.term_owner = Some(self.term_owner(method));
            }
            signature
                .set_dispatch(verum_ast::method_dispatch::MethodDispatch::from_declaration(method));
            signature.scope = Some(scope);
            Ok(signature)
        })();
        self.source_type_registration.projection_assumptions.truncate(assumption_base);
        self.source_type_registration.callable_assumptions.truncate(callable_base);
        self.source_type_registration.type_equalities.truncate(equality_depth);
        self.set_current_self_type(saved_self);
        self.resolving_source_signature = saved_source_scope;
        self.pop_decl_param_frame();
        result
    }

    /// Instantiate owner arguments while preserving method-local quantifiers.
    pub(super) fn applied_protocol_method(
        &self,
        method: &ProtocolMethod,
        arguments: &[Type],
        receiver: &Type,
    ) -> Result<ProtocolMethod> {
        method
            .apply_owner(arguments, receiver)
            .map_err(TypeError::Other)
    }

    pub(super) fn inherited_protocol_method_scheme(
        &self,
        method: &ProtocolMethod,
        arguments: &[Type],
        receiver: &Type,
        impl_variables: &List<TypeVar>,
    ) -> Result<TypeScheme> {
        let applied = self.applied_protocol_method(method, arguments, receiver)?;
        self.scheme_from_applied_protocol_method(applied, receiver, impl_variables)
    }

    pub(super) fn scheme_from_applied_protocol_method(
        &self,
        mut applied: ProtocolMethod,
        receiver: &Type,
        impl_variables: &List<TypeVar>,
    ) -> Result<TypeScheme> {
        debug_assert!(applied.scope.as_ref().is_none_or(|s| s.binders.owner.is_empty()));
        let receiver_kind = applied.receiver_kind();
        let method_name = applied.name;
        let locals = applied
            .scope
            .as_ref()
            .map(|scope| scope.binders.local.clone())
            .unwrap_or_default();
        let mut variables = impl_variables.clone();
        variables.extend(locals.iter().copied());
        let mut scheme = TypeScheme::poly(variables, applied.ty);
        scheme.impl_var_count = impl_variables.len();
        scheme.impl_self_type = Some(receiver.clone());
        scheme.receiver_kind = receiver_kind;
        scheme.explicit_method_vars = Some(locals.iter()
            .map(|variable| Some(crate::context::GenericBinder::Type(*variable))).collect());
        for (name, variable) in applied.type_param_names.iter().zip(&locals) {
            if let Some(bound) = applied.type_param_bounds.remove(name) {
                scheme.var_type_bounds.insert(*variable, bound);
            }
        }
        if let Some(mut scope) = applied.scope {
            if !scope.scoped_inputs.is_empty() {
                scheme.inherited_scoped_inputs = Some(verum_common::Shared::new(
                    std::mem::take(&mut scope.scoped_inputs),
                ));
            }
            if scope.checks_pure_callable_results
                && let Type::Function { return_type, .. } = &scheme.ty
            {
                // A protocol default can be overridden. A bound call cannot
                // assume that its selected factory has an empty environment.
                // A returned function's input stays independent of that storage.
                let result = match return_type.as_ref() {
                    Type::Function { return_type, .. } => return_type.as_ref(),
                    other => other,
                };
                let variables = result.free_vars();
                for (position, variable) in locals.iter().enumerate() {
                    if variables.contains(variable) {
                        let parameter = u16::try_from(position).map_err(|_| TypeError::Other(
                            "captured result outside its method telescope".into()))?;
                        scheme.callable_results.push(crate::context::CallableResultRequirement {
                            condition: verum_ast::ty::CallableResultCondition { parameter, source: None },
                            subject: Type::Var(*variable),
                            borrowed_argument: None,
                            check_environment: false,
                        });
                    }
                }
            }
            for condition in &scope.borrowed_callback_results {
                let Some(variable) = locals.get(usize::from(condition.result_parameter)) else {
                    return Err(TypeError::Other("borrowed mapper result is outside its method telescope".into()));
                };
                let subject = if let Some(site) = scope.nested_callback_inputs.get(&condition.callback) {
                    self.nested_callback_subject(&scheme, *condition, false, *site)?
                } else {
                    Type::Var(*variable)
                };
                scheme.callable_results.push(super::borrowed_callback_results::mapper_requirement(*condition, subject));
            }
            let projection_site = scope.result_factory.as_ref().map(|fact|fact.site)
                .or_else(||scope.result_mutators.as_ref().map(|source|source.site));
            if let Some(site) = projection_site
                && !receiver.is_declared_self() && !receiver.has_free_vars() {
                    let substitution = crate::ty::Substitution::new();
                    let proof = super::call_obligations::CallProjectionScope {
                        declaration: &scope.where_clauses, caller: None, arguments: &substitution, span: site,
                    };
                    for bound in scope.protocol_bounds.values_mut().flat_map(|bounds| bounds.iter_mut()) {
                        for argument in bound.args.iter_mut().chain(bound.associated_types.values_mut()) {
                            if self.has_associated_projection(argument) {
                                *argument = self.resolve_call_output_projections(argument, &proof)?;
                            }
                        }
                    }
            }
            if let Some(fact) = &scope.result_factory {
                if let Some(requirement) = self.result_factory_requirement(&scope, receiver, fact)? {
                    scheme.receiver_results.push(requirement);
                }
            }
            scheme.receiver_results.extend(self.default_mutator_requirements(&scope, receiver, &method_name)?);
            scheme.var_protocol_bounds = scope.protocol_bounds;
            scheme.where_clauses = scope.where_clauses;
            scheme.type_equalities = scope.type_equalities;
        }
        Ok(scheme)
    }
    /// An explicit override still implements the declaration's conditional
    /// method contract. Rename local binders by its recorded source slots.
    pub(super) fn attach_protocol_method_requirements(
        &self,
        scheme: &mut TypeScheme,
        declaration: &ProtocolMethod,
        arguments: &[Type],
        receiver: &Type,
        span: Span,
    ) -> Result<()> {
        let applied = declaration
            .apply_owner(arguments, receiver)
            .map_err(|message| invalid(span, message))?;
        let Some(scope) = applied.scope else {
            return Ok(());
        };
        if !scope.scoped_inputs.is_empty() {
            scheme.inherited_scoped_inputs = Some(verum_common::Shared::new(scope.scoped_inputs.clone()));
        }
        let slots = scheme.explicit_method_vars.as_ref().ok_or_else(|| {
            invalid(
                span,
                "method override lacks its declared local parameter slots",
            )
        })?;
        if slots.len() != scope.binders.local.len() {
            return Err(invalid(
                span,
                "method override changes the declared generic parameter roster",
            ));
        }
        let mut substitution = crate::ty::Substitution::new();
        for (original, slot) in scope.binders.local.iter().zip(slots) {
            let Some(crate::context::GenericBinder::Type(variable)) = slot.as_ref() else {
                return Err(invalid(
                    span,
                    "method override changes a type parameter's declared kind",
                ));
            };
            substitution.insert(*original, Type::Var(*variable));
        }
        for clause in &scope.where_clauses {
            scheme.where_clauses.push(
                clause
                    .try_apply_subst(&substitution)
                    .map_err(|message| invalid(span, message))?,
            );
        }
        for equality in &scope.type_equalities {
            scheme.type_equalities.push(equality.try_apply_subst(&substitution)
                .map_err(|message| invalid(span, message))?);
        }
        for (original, bounds) in &scope.protocol_bounds {
            let Some(Type::Var(variable)) = substitution.get(original) else {
                return Err(invalid(
                    span,
                    "method bound lacks its declared local binder",
                ));
            };
            scheme
                .var_protocol_bounds
                .entry(*variable)
                .or_default()
                .extend(
                    bounds
                        .iter()
                        .map(|bound| bound.try_apply_subst(&substitution))
                        .collect::<std::result::Result<List<_>, _>>()
                        .map_err(|message| invalid(span, message))?,
                );
        }
        for (name, original) in applied.type_param_names.iter().zip(&scope.binders.local) {
            if let Some(bounds) = applied.type_param_bounds.get(name) {
                let Some(Type::Var(variable)) = substitution.get(original) else {
                    return Err(invalid(
                        span,
                        "method type bound lacks its declared local binder",
                    ));
                };
                scheme.var_type_bounds.entry(*variable).or_default().extend(
                    bounds
                        .iter()
                        .map(|bound| bound.try_apply_subst(&substitution))
                        .collect::<std::result::Result<List<_>, _>>()
                        .map_err(|message| invalid(span, message))?,
                );
            }
        }
        Ok(())
    }

    /// Resolve a method along declared super-protocol applications. Every edge
    /// transports the owner's argument roster before the next lookup.
    pub(super) fn applied_protocol_methods_in_hierarchy(
        &self,
        protocol_name: &Text,
        arguments: &[Type],
        receiver: ProtocolMethodReceiver<'_>,
        method_name: &Text,
        span: Span,
    ) -> Result<List<AppliedProtocolMethod>> {
        fn visit(
            checker: &TypeChecker,
            name: &Text,
            arguments: &[Type],
            receiver: ProtocolMethodReceiver<'_>,
            method: &Text,
            span: Span,
            active: &mut List<Text>,
        ) -> Result<List<AppliedProtocolMethod>> {
            if active.len() >= 128 || active.contains(name) {
                return Err(invalid(
                    span,
                    "cyclic or excessively deep protocol method hierarchy",
                ));
            }
            let protocol = checker
                .protocol_checker
                .read()
                .get_protocol(name)
                .cloned()
                .ok_or_else(|| {
                    invalid(
                        span,
                        format!("protocol method owner `{name}` is not registered"),
                    )
                })?;
            if let Some(method) = protocol.methods.get(method) {
                let method = checker.apply_declared_protocol_method(
                    method, &protocol.constraints, name, receiver, arguments, span,
                )?;
                return Ok(List::from_iter([AppliedProtocolMethod {
                    owner: name.clone(),
                    arguments: arguments.iter().cloned().collect(),
                    method,
                }]));
            }
            if protocol.super_protocols.is_empty() {
                return Ok(List::new());
            }
            let substitution = match &protocol.constraints {
                ProtocolConstraints::Declared { .. } => protocol.constraints.application(receiver.implementing(), arguments)
                    .map_err(|message| invalid(span, message))?,
                _ if protocol.type_params.is_empty() => crate::ty::Substitution::new(),
                _ => return Err(invalid(span, "super-protocol application lacks its declaration-owned telescope")),
            };
            active.push(name.clone());
            let mut methods: List<AppliedProtocolMethod> = List::new();
            for super_bound in &protocol.super_protocols {
                if super_bound.is_negative {
                    continue;
                }
                let bound = super_bound
                    .try_apply_subst(&substitution)
                    .map_err(|message| invalid(span, message))?;
                let owner = checker.path_to_string(&bound.protocol);
                for candidate in visit(
                    checker,
                    &owner,
                    &bound.args,
                    receiver,
                    method,
                    span,
                    active,
                )? {
                    // A diamond reaching the same declaration/application adds
                    // one obligation. Distinct declarations are never first-wins.
                    if !methods.iter().any(|prior| {
                        prior.owner == candidate.owner
                            && prior.arguments.len() == candidate.arguments.len()
                            && prior
                                .arguments
                                .iter()
                                .zip(&candidate.arguments)
                                .all(|(a, b)| {
                                    checker
                                        .protocol_checker
                                        .read()
                                        .types_structurally_equal(a, b)
                                })
                    }) {
                        methods.push(candidate);
                    }
                }
            }
            active.pop();
            Ok(methods)
        }
        visit(
            self,
            protocol_name,
            arguments,
            receiver,
            method_name,
            span,
            &mut List::new(),
        )
    }

    pub(super) fn applied_protocol_method_in_hierarchy(
        &self,
        protocol_name: &Text,
        arguments: &[Type],
        receiver: &Type,
        method_name: &Text,
        span: Span,
    ) -> Result<Option<ProtocolMethod>> {
        Ok(self.unique_applied_protocol_method(protocol_name, arguments, receiver, method_name, span)?
            .map(|selected| selected.method))
    }

    pub(super) fn unique_applied_protocol_method(
        &self, protocol_name: &Text, arguments: &[Type], receiver: &Type, method_name: &Text, span: Span,
    ) -> Result<Option<AppliedProtocolMethod>> {
        let methods = self.applied_protocol_methods_in_hierarchy(
            protocol_name,
            arguments,
            ProtocolMethodReceiver::Call(receiver),
            method_name,
            span,
        )?;
        if methods.len() > 1 {
            return Err(invalid(
                span,
                "protocol method has competing inherited declaration owners",
            ));
        }
        Ok(methods.into_iter().next())
    }

    pub(super) fn has_associated_projection(&self, ty: &Type) -> bool {
        ty.contains_type(|part| {
            super::associated_family_applications::checked_projection_parts(part).is_some()
                || matches!(part, Type::Generic { name, args }
                    if !args.is_empty() && self.ctx.lookup_type(name).is_none()
                    && self.protocol_checker.read().is_associated_type_name(name))
        })
    }

    /// Resolve projections in the declaring telescope before applying the
    /// receiver. Distinct protocol members can share a concrete receiver.
    fn apply_declared_protocol_method(
        &self,
        method: &ProtocolMethod,
        constraints: &ProtocolConstraints,
        owner: &Text,
        receiver: ProtocolMethodReceiver<'_>,
        arguments: &[Type],
        span: Span,
    ) -> Result<ProtocolMethod> {
        // Erasure binds a method's Self projections to its exact declaring
        // application. Substitute them before argument types enter the signature.
        let mut object_method;
        let method = if let ProtocolMethodReceiver::Call(subject @ Type::DynProtocol { .. })
            | ProtocolMethodReceiver::DeclaredCall {
                receiver: subject @ Type::DynProtocol { .. },
                ..
            } = receiver
            && method.ty.contains_type(|ty| ty.self_projection_name().is_some())
        {
            object_method = method.clone();
            let registry = self.protocol_checker.read();
            let path = Self::text_to_path(owner);
            object_method.ty.try_replace_types(|ty| {
                let Some(name) = ty.self_projection_name() else { return Ok(None) };
                registry.resolve_associated_type_for_instantiation(subject, &path, arguments, &name.into())
                    .map(Some).map_err(|error| invalid(span, error.to_string()))
            })?;
            &object_method
        } else { method };
        let mut applied = method
            .apply_owner(arguments, receiver.declared())
            .map_err(|message| invalid(span, message))?;
        let resolve_signature = matches!(
            receiver,
            ProtocolMethodReceiver::Call(_) | ProtocolMethodReceiver::DeclaredCall { .. }
        ) && self.has_associated_projection(&method.ty);
        if !resolve_signature && !method.type_param_bounds.values().flatten()
            .any(|bound| self.has_associated_projection(bound))
        {
            return Ok(applied);
        }
        let ProtocolConstraints::Declared {
            self_type, parameters, parameter_bounds, ..
        } = constraints else {
            return Ok(applied);
        };
        let declared_arguments: List<_> = parameters
            .iter()
            .map(|binder| binder.declaration_type())
            .collect::<std::result::Result<_, _>>()
            .map_err(|message| invalid(span, message))?;
        let declared_self = Type::Var(*self_type);
        let declared = method
            .apply_owner(&declared_arguments, &declared_self)
            .map_err(|message| invalid(span, message))?;
        let mut premises = parameter_bounds.clone();
        premises.push(crate::protocol::WhereClause {
            ty: declared_self,
            bounds: List::from_single(crate::protocol::ProtocolBound::positive(
                Self::text_to_path(owner), declared_arguments,
            )),
        });
        if let Some(scope) = &declared.scope {
            premises.extend(super::call_obligations::declaration_premises(
                &scope.protocol_bounds, &scope.where_clauses,
            ));
        }
        let substitution = constraints
            .application(receiver.declared(), arguments)
            .map_err(|message| invalid(span, message))?;
        let caller = match receiver {
            ProtocolMethodReceiver::Call(_) => None,
            ProtocolMethodReceiver::DeclaredCall { receiver, premises } => {
                let mut caller: List<_> = premises.iter().cloned().collect();
                let owner_clause = crate::protocol::WhereClause {
                    ty: receiver.clone(),
                    bounds: List::from_single(crate::protocol::ProtocolBound::positive(
                        Self::text_to_path(owner), arguments.iter().cloned().collect(),
                    )),
                };
                if !caller.contains(&owner_clause) {
                    caller.push(owner_clause);
                }
                Some(caller)
            }
            ProtocolMethodReceiver::Conformance { declared, .. } => {
                let mut premises = self.caller_protocol_premises();
                premises.push(crate::protocol::WhereClause {
                    ty: declared.clone(),
                    bounds: List::from_single(crate::protocol::ProtocolBound::positive(
                        Self::text_to_path(owner), arguments.iter().cloned().collect(),
                    )),
                });
                Some(premises)
            }
        };
        let scope = super::call_obligations::CallProjectionScope {
            declaration: &premises,
            arguments: &substitution,
            caller: caller.as_ref().map(|premises| premises.as_slice()),
            span,
        };
        let unapplied = match (&declared.scope, receiver) {
            (
                Some(method),
                ProtocolMethodReceiver::Call(_) | ProtocolMethodReceiver::DeclaredCall { .. },
            ) => method.binders.local.as_slice(),
            _ => &[],
        };
        if resolve_signature {
            applied.ty = self.resolve_call_signature_projections(&declared.ty, &scope, unapplied)?;
        }
        for (parameter, bounds) in &declared.type_param_bounds {
            let resolved: List<_> = bounds
                .iter()
                .map(|bound| self.resolve_call_signature_projections(bound, &scope, unapplied))
                .collect::<Result<_>>()?;
            applied.type_param_bounds.insert(parameter.clone(), resolved);
        }
        Ok(applied)
    }

    /// Compare applied source signatures using each distinguishing operand's
    /// own type. The final checker consumes those same synthesized values.
    pub(super) fn select_protocol_call_operands<'a>(
        &mut self, method_name: &Text, receiver: &Type, args: &[verum_ast::Expr], span: Span,
        signatures: impl Iterator<Item = &'a Type>,
    ) -> Result<Option<(usize, List<Option<super::InferResult>>)>> {
        let shapes: Option<List<_>> = signatures.map(|ty| {
            let Type::Function { params, return_type, .. } = ty else { return None; };
            Some((Self::effective_params(params, args.len(), Some(receiver))?, return_type))
        }).collect();
        if let Some(shapes) = shapes {
            let differs = |index: usize| shapes.iter().skip(1).any(|(params, _)| params[index] != shapes[0].0[index]);
            if (0..args.len()).any(differs) {
                // Common operands, including context-dependent closures,
                // are checked against the winner. Evaluate each differing
                // operand once and retain its result for the ordinary check.
                let mut overload_operands = List::with_capacity(args.len());
                for (index, expression) in args.iter().enumerate() {
                    overload_operands.push(if differs(index) { Some(self.infer_expr(expression, super::InferMode::Synth)?) } else { None });
                }
                let mut matches = List::new();
                for (position, (parameters, _)) in shapes.iter().enumerate() {
                    let mut matcher = crate::unify::Unifier::new();
                    matcher.enter_rigid_scope(overload_operands.iter().flatten().flat_map(|arg|
                        self.unifier.apply(&arg.ty).free_vars()
                    ).filter(|var| self.unifier.is_rigid(*var)).map(|var| (var, Text::from("caller"), false, None)));
                    let matches_inputs = parameters.iter().zip(&overload_operands).zip(args).all(|((formal, value), expr)| {
                        let Some(value) = value else { return true; };
                        let expected = self.unifier.normalize_aliases(&self.unifier.apply(formal));
                        let actual = self.unifier.normalize_aliases(&self.unifier.apply(&value.ty));
                        if self.check_integer_literal_fits(expr, &expected).is_err() { return false; }
                        // Ordinary calls may borrow values for a shared reference parameter.
                        let formal = match &expected {
                            Type::Reference { inner, mutable: false, .. } | Type::CheckedReference { inner, mutable: false, .. }
                                if !matches!(actual, Type::Reference { .. } | Type::CheckedReference { .. } | Type::UnsafeReference { .. }) => inner.as_ref(),
                            _ => &expected,
                        };
                        matcher.unify(&actual, formal, expr.span).is_ok()
                    });
                    if matches_inputs { matches.push(position); }
                }
                let [selected] = matches.as_slice() else {
                    let message = if matches.is_empty() { "no protocol implementation matches" }
                        else { "more than one protocol implementation matches" };
                    return Err(TypeError::OtherWithCodeSpanned {
                        code: "E405".into(), msg: format!("{message} the arguments of `{method_name}`").into(), span,
                    });
                };
                return Ok(Some((*selected, overload_operands)));
            }
            if shapes.iter().skip(1).all(|(_, out)| *out == shapes[0].1) {
                return Err(TypeError::OtherWithCodeSpanned {
                    code: "E405".into(), msg: format!("more than one protocol implementation matches the arguments of `{method_name}`").into(), span,
                });
            }
        }
        // Equal inputs and distinct outputs retain the contextual result selection.
        Ok(None)
    }

    /// Prepare a protocol candidate without granting its requirements. The
    /// selected candidate alone contributes obligations to the calling scope.
    pub(super) fn prepare_protocol_method_candidate(
        &self,
        protocol_name: &Text,
        owner_arguments: &[Type],
        receiver: &Type,
        method_name: &Text,
        span: Span,
    ) -> Result<Option<crate::context::InstantiatedScheme>> {
        let Some(method) = self.applied_protocol_method_in_hierarchy(
            protocol_name,
            owner_arguments,
            receiver,
            method_name,
            span,
        )?
        else {
            return Ok(None);
        };
        let scheme = self.scheme_from_applied_protocol_method(method, receiver, &List::new())?;
        let mut instance = scheme
            .try_instantiate()
            .map_err(|message| invalid(span, message))?;
        instance.ty = self.instantiate_method_for_receiver(&instance.ty, receiver);
        Ok(Some(instance))
    }

    /// A bounded receiver can expose an associated equality in both argument
    /// and result positions. Carry the selected protocol application through
    /// the whole method signature, including any nested nominal constructors.
    pub(super) fn instantiate_bounded_protocol_method(
        &mut self,
        method: &ProtocolMethod,
        receiver: &Type,
        bound: &crate::protocol::ProtocolBound,
        bounds: &[crate::protocol::ProtocolBound],
        arguments: &List<verum_ast::GenericArg>,
        object: &verum_ast::Expr,
        operands: &[verum_ast::Expr],
        span: Span,
    ) -> Result<Type> {
        let signature = self.instantiate_applied_protocol_method(method, receiver, arguments, span)?;
        let checker = self.protocol_checker.read();
        let selected: List<_> = bounds.iter()
            .filter(|other| !other.is_negative && checker.same_associated_owner(other, bound))
            .cloned().collect();
        drop(checker);
        let premise = crate::protocol::WhereClause { ty: receiver.clone(), bounds: selected };
        let signature = self.resolve_bounded_method_signature(&signature, &premise, span)?;
        let signature = if let Some(owner) = method.scope.as_ref().and_then(|scope| scope.term_owner.as_ref()) {
            self.apply_term_inputs(&signature, owner, Some(object), operands, span)?
        } else {
            signature
        };
        if let Type::Function { contexts: Some(contexts), .. } = &signature {
            self.check_callable_contexts(contexts, span)?;
        }
        Ok(signature)
    }

    /// Freshen method-local quantifiers only. The owner's arguments may be
    /// rigid parameters of the caller and must retain their identity.
    pub(super) fn instantiate_applied_protocol_method(
        &mut self,
        method: &ProtocolMethod,
        receiver: &Type,
        arguments: &List<verum_ast::GenericArg>,
        span: Span,
    ) -> Result<Type> {
        let scheme = self.scheme_from_applied_protocol_method(method.clone(), receiver, &List::new())?;
        let instance = self.instantiate_value_instance(&scheme, span)?;
        for (variable, bounds) in &instance.type_bounds {
            for bound in bounds {
                self.register_type_var_type_bound(*variable, bound.clone());
            }
        }
        self.bind_explicit_method_arguments(
            instance.explicit_method_vars.as_ref(),
            arguments,
            &verum_ast::Ident::new(method.name.clone(), span),
            span,
        )?;
        Ok(self.instantiate_method_for_receiver(&instance.ty, receiver))
    }
}
