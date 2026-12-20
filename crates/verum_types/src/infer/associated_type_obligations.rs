//! Check associated families in their declaring telescope, using rigid goals.
use super::TypeChecker;
use crate::{
    Result, TypeError,
    context::GenericBinder,
    protocol::{ProtocolBound, ProtocolConstraints, WhereClause},
    ty::{Substitution, Type, TypeVar},
};
use verum_ast::{
    Span,
    decl::{ImplDecl, ImplItemKind, ImplKind},
    ty::GenericParamKind,
};
use verum_common::{List, Map, Text};

impl TypeChecker {
    /// Project Output from the exact declared operator application, even when
    /// several independent bounds give a receiver a member with that name.
    pub(super) fn abstract_operator_output(
        &mut self, receiver: &Type, application: ProtocolBound, span: Span,
        refusal: impl Fn(Text) -> TypeError,
    ) -> Result<Type> {
        let (mut premises, callables) = self.method_dispatch_premises(span)?;
        self.equality_projection_premises(&mut premises, span)?;
        self.prove_associated_bounds(receiver, std::slice::from_ref(&application), &premises, &callables, span)
            .map_err(|cause| refusal(cause.to_string().into()))?;
        let registry = self.protocol_checker.read();
        let member = Text::from("Output");
        let environment = self.source_type_registration.proof_environment(&premises, &callables);
        let family = registry.resolve_owned_associated_family_in(receiver, &application, &member, &[], environment)
            .map_err(&refusal)?.ok_or_else(|| refusal("the selected application has no Output".into()))?;
        let mut output = family.result;
        if output.ordinary_projection().is_some_and(|(base, name)| base == receiver && name == member.as_str())
            && registry.unique_projection_owner(receiver, &member, &premises).map_err(&refusal)?.is_none()
        {
            // The unqualified T.Output carrier cannot distinguish two operator applications.
            // Repeated uses of the same declared application share a rigid
            // witness for this body, while distinct applications stay apart.
            let outputs = &mut self.source_type_registration.abstract_operator_outputs;
            if let Some((_, _, prior)) = outputs.iter().find(|(subject, owner, _)|
                registry.types_structurally_equal(subject, receiver) && registry.same_associated_owner(owner, &application)) {
                output = prior.clone();
            } else {
                output = crate::ty::skolem::fresh(span);
                outputs.push((receiver.clone(), application, output.clone()));
            }
        }
        Ok(output)
    }

    /// A named source record or sum has no built-in arithmetic operation.
    /// Both operands and the implementation's premises select its result.
    pub(super) fn declared_arithmetic_output(
        &mut self, op: verum_ast::BinOp, left: &Type, right: &Type, span: Span,
    ) -> Result<Option<Type>> {
        use verum_ast::{BinOp, TypeDeclBody};
        if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Pow) {
            return Ok(None);
        }
        let receiver = self.unifier.apply(Self::deref_for_binop(left));
        if !matches!(receiver, Type::Named { .. } | Type::Generic { .. }) { return Ok(None); }
        let Some(key) = self.get_type_name(&receiver) else { return Ok(None); };
        let composite = |declaration: &verum_ast::TypeDecl| matches!(declaration.body,
            TypeDeclBody::Record(_) | TypeDeclBody::Variant(_) | TypeDeclBody::Newtype(_));
        let declared = key.rsplit_once('.').and_then(|(owner, leaf)| {
            self.with_declaring_source_items(owner, |items| self.source_type_item_index(items, leaf, true)
                .is_some_and(|index| matches!(&items[index].kind, verum_ast::ItemKind::Type(declaration) if composite(declaration))))
        }).or_else(|| self.source_type_registration.declaration(&key).map(composite));
        if declared != Some(true) { return Ok(None); }
        let mapping = self.operator_protocols.get_binary_protocol(op)
            .ok_or_else(|| refusal(span, "arithmetic operator has no registered protocol"))?;
        let name = self.source_operator_in("core.base.protocols", &mapping.protocol);
        let rhs = self.unifier.apply(Self::deref_for_binop(right));
        let application = ProtocolBound::positive(Self::text_to_path(&name), List::from_single(rhs));
        self.abstract_operator_output(&receiver, application, span, |cause| refusal(span, cause)).map(Some)
    }

    pub(super) fn declared_negation_output(&mut self, operand: &Type, span: Span) -> Result<Option<Type>> {
        let abstract_receiver = match operand {
            Type::Var(variable) => self.unifier.is_rigid(*variable),
            Type::Named { .. } | Type::Generic { .. } => operand.ordinary_projection().is_some(),
            _ => return Ok(None),
        };
        if matches!(operand, Type::Var(_)) && !abstract_receiver { return Ok(None); }
        let mapping = self.operator_protocols.get_unary_protocol(verum_ast::UnOp::Neg)
            .ok_or_else(|| refusal(span, "unary negation has no registered protocol"))?;
        let name = self.source_operator_in("core.base.protocols", &mapping.protocol);
        if abstract_receiver {
            let application = ProtocolBound::simple(Self::text_to_path(&name));
            return self.abstract_operator_output(operand, application, span, |cause| refusal(span, cause)).map(Some);
        }
        self.with_source_operator(operand, name.clone(), span, |registry, protocol, environment| {
            let registry = registry.read();
            if !registry.has_protocol(&name) { return Ok(None); }
            let application = ProtocolBound::simple(protocol.clone());
            Ok(registry.resolve_owned_associated_family_in(operand, &application, &"Output".into(), &[], environment)?
                .map(|family| family.result))
        })
    }

    pub(super) fn check_associated_type_obligations(
        &mut self,
        declaration: &ImplDecl,
        identity: &Text,
    ) -> Result<()> {
        self.in_impl_proof_scope(|checker| {
            checker.check_associated_type_obligations_in_scope(declaration, identity)
        })
    }

    fn check_associated_type_obligations_in_scope(
        &mut self,
        declaration: &ImplDecl,
        identity: &Text,
    ) -> Result<()> {
        let (constraints, source_parameters, associated_types, super_protocols, has_parameter_bounds) = {
            let registry = self.protocol_checker.read();
            let protocol = registry
                .get_protocol(identity)
                .ok_or_else(|| refusal(declaration.span, "protocol declaration is unavailable"))?;
            (
                protocol.constraints.clone(),
                protocol.source_parameters.clone(),
                protocol.associated_types.clone(),
                protocol.super_protocols.clone(),
                protocol
                    .type_params
                    .iter()
                    .any(|parameter| !parameter.bounds.is_empty()),
            )
        };
        let mut provided = Map::new();
        for item in &declaration.items {
            if let ImplItemKind::Type {
                name,
                type_params,
                ty,
            } = &item.kind
            {
                let Some(associated) = associated_types.get(&name.name) else {
                    return Err(refusal(
                        item.span,
                        format!(
                            "`{identity}` does not declare associated type `{}`",
                            name.name
                        ),
                    ));
                };
                if associated.type_params.len() != type_params.len() {
                    return Err(refusal(
                        item.span,
                        format!(
                            "associated type `{}` has {} parameters; `{identity}` declares {}",
                            name.name,
                            type_params.len(),
                            associated.type_params.len()
                        ),
                    ));
                }
                if provided
                    .insert(name.name.clone(), (type_params, ty, item.span))
                    .is_some()
                {
                    return Err(refusal(
                        item.span,
                        "associated type is implemented more than once",
                    ));
                }
            }
        }
        for (name, associated) in &associated_types {
            if !provided.contains_key(name) && associated.default.is_none() {
                return Err(refusal(
                    declaration.span,
                    format!(
                        "implementation of `{identity}` omits required associated type `{name}`"
                    ),
                ));
            }
        }
        let has_associated_bounds = associated_types
            .values()
            .any(|associated| !associated.bounds.is_empty());
        // A local requirement narrows the family's domain even if its result
        // has no bounds. Prove it from the declared domain using the same rigid
        // variables and implication checker as result obligations.
        let needs_domain_check = |name: &Text| {
            associated_types.get(name).is_some_and(|associated| {
                associated
                    .binders
                    .local
                    .iter()
                    .any(|binder| matches!(binder, GenericBinder::Value(_)))
            }) || provided.get(name).is_some_and(|(parameters, _, _)| {
                parameters.iter().any(|parameter| match &parameter.kind {
                    GenericParamKind::Type { bounds, .. } => !bounds.is_empty(),
                    _ => true,
                })
            })
        };
        let has_family_domains = associated_types.keys().any(needs_domain_check);
        if let ProtocolConstraints::Unsupported(reason) = &constraints {
            return Err(refusal(declaration.span, reason.clone()));
        }
        let ProtocolConstraints::Declared {
            parameter_bounds, callable_bounds, ..
        } = &constraints
        else {
            return if has_associated_bounds
                || has_family_domains
                || has_parameter_bounds
                || !super_protocols.is_empty()
            {
                Err(refusal(
                    declaration.span,
                    "protocol obligations lack their declaration-owned telescope",
                ))
            } else {
                Ok(())
            };
        };
        if !has_associated_bounds
            && !has_family_domains
            && callable_bounds.is_empty()
            && super_protocols.is_empty()
            && parameter_bounds
                .iter()
                .all(|clause| clause.bounds.is_empty())
        {
            return Ok(());
        }
        let ImplKind::Protocol {
            protocol_args,
            for_type,
            ..
        } = &declaration.kind
        else {
            unreachable!()
        };
        let (frame, _) = self.associated_parameter_frame(&declaration.generics)?;
        self.push_decl_param_frame(frame.clone());
        let previous_self = self.current_self_type.clone();
        let result = (|| {
            let (assumptions, callables) = self.enter_source_impl_conditions(declaration, &frame)?;
            // Superprotocol and associated obligations belong to the implementation
            // receiver. A sum's payload layout cannot identify that declaration.
            let self_type = self.declared_type(for_type)?;
            self.set_current_self_type(Some(self_type.clone()));
            let arguments = match source_parameters.as_deref() {
                Some(parameters) => {
                    let owner = identity.as_str().rsplit_once('.').map_or("", |(owner, _)| owner);
                    self.elaborate_declared_arguments(parameters, owner, protocol_args, Some(&self_type), declaration.span)?
                }
                None if protocol_args.is_empty() => List::new(),
                None => return Err(refusal(declaration.span, "protocol arguments lack their declaration-owned source header")),
            };
            let substitution = constraints.application(&self_type, &arguments)
                .map_err(|message| refusal(declaration.span, message))?;
            self.protocol_checker.read().check_declared_callable_domains(callable_bounds, &substitution, &callables)
                .map_err(|message| refusal(declaration.span, message))?;
            let inherited = super_protocols.iter()
                .map(|bound| bound.try_apply_subst(&substitution))
                .collect::<std::result::Result<List<_>, _>>()
                .map_err(|message| refusal(declaration.span, message))?;
            self.prove_associated_bounds(&self_type, &inherited, &assumptions, &callables, declaration.span)?;
            for clause in parameter_bounds {
                let ty = clause
                    .ty
                    .try_apply_subst(&substitution)
                    .map_err(|error| refusal(declaration.span, error))?;
                let bounds: List<_> = clause
                    .bounds
                    .iter()
                    .map(|bound| bound.try_apply_subst(&substitution))
                    .collect::<std::result::Result<_, _>>()
                    .map_err(|error| refusal(declaration.span, error))?;
                self.prove_associated_bounds(&ty, &bounds, &assumptions, &callables, declaration.span)?;
            }
            let mut values = Map::new();
            for (name, (parameters, ty, _)) in &provided {
                if parameters.is_empty() {
                    values.insert(name.clone(), self.declared_type(ty)?);
                }
            }
            for (name, associated) in &associated_types {
                if associated.bounds.is_empty() && !needs_domain_check(name) {
                    continue;
                }
                let mut family_frame = frame.clone();
                let mut family_substitution = substitution.clone();
                let mut family_assumptions = assumptions.clone();
                let provided = provided.get(name);
                // Elaborate implementation domains before any local shadows its
                // own carrier annotation. The retained identities are then bound
                // to the declaration's rigid arguments in declaration order.
                let implementation_parameters = match provided {
                    Some((parameters, _, _)) => self.associated_parameter_frame(parameters)?.1,
                    None => List::new(),
                };
                let mut implementation_scope = Substitution::new();
                let mut family_arguments = List::new();
                for (index, parameter) in associated.type_params.iter().enumerate() {
                    let source_binder = associated.binders.local.get(index).ok_or_else(|| {
                        refusal(
                            declaration.span,
                            "family parameter lacks its declaration identity",
                        )
                    })?;
                    let argument = match source_binder {
                        GenericBinder::Type(_) => Type::Var(TypeVar::fresh()),
                        GenericBinder::Value(value) => {
                            let Type::Meta {
                                name,
                                ty,
                                refinement,
                                ..
                            } = value
                                .try_apply_subst(&family_substitution)
                                .map_err(|message| refusal(declaration.span, message))?
                            else {
                                return Err(refusal(
                                    declaration.span,
                                    "family value binder lost its domain",
                                ));
                            };
                            Type::meta(name, *ty, refinement)
                        }
                        _ => {
                            return Err(refusal(
                                declaration.span,
                                "universal family constraints require represented kind evidence",
                            ));
                        }
                    };
                    source_binder.bind_argument(
                        &argument,
                        &mut family_substitution,
                    )
                    .map_err(|message| refusal(declaration.span, message))?;
                    let local_name = if let Some((parameters, _, _)) = provided {
                        match (&parameters[index].kind, source_binder) {
                            (GenericParamKind::Type { name, .. }, GenericBinder::Type(_)) => {
                                &name.name
                            }
                            (
                                GenericParamKind::Meta { name, .. }
                                | GenericParamKind::Const { name, .. },
                                GenericBinder::Value(_),
                            ) => &name.name,
                            _ => {
                                return Err(refusal(
                                    parameters[index].span,
                                    "associated implementation parameter role differs from its declaration",
                                ));
                            }
                        }
                    } else {
                        &parameter.name
                    };
                    if let Some(parameter) = implementation_parameters.get(index) {
                        parameter.bind_argument_normalized(
                            &argument,
                            &mut implementation_scope,
                            |ty| self.normalize_type(ty),
                        )
                        .map_err(|message| refusal(declaration.span, message))?;
                    }
                    family_frame.insert(local_name.clone(), argument.clone());
                    family_arguments.push(argument);
                }
                if matches!(
                    associated.kind,
                    crate::advanced_protocols::AssociatedTypeKind::HigherKinded { .. }
                ) {
                    return Err(refusal(
                        declaration.span,
                        "universal family constraints require declared kind evidence",
                    ));
                }
                for (parameter, argument) in associated.type_params.iter().zip(&family_arguments) {
                    let bounds = parameter
                        .bounds
                        .iter()
                        .map(|bound| bound.try_apply_subst(&family_substitution))
                        .collect::<std::result::Result<List<_>, _>>()
                        .map_err(|error| refusal(declaration.span, error))?;
                    family_assumptions.push(WhereClause {
                        ty: argument.clone(),
                        bounds,
                    });
                }
                for clause in &associated.where_clauses {
                    let index = associated
                        .type_params
                        .iter()
                        .position(|parameter| parameter.name == clause.param)
                        .ok_or_else(|| {
                            refusal(
                                clause.span,
                                "family where clause has no declaring parameter",
                            )
                        })?;
                    let bounds = clause
                        .constraints
                        .iter()
                        .map(|bound| bound.try_apply_subst(&family_substitution))
                        .collect::<std::result::Result<List<_>, _>>()
                        .map_err(|error| refusal(clause.span, error))?;
                    family_assumptions.push(WhereClause {
                        ty: family_arguments[index].clone(),
                        bounds,
                    });
                }
                self.push_decl_param_frame(family_frame);
                let checked = (|| {
                    let (actual, span) = if let Some((parameters, ty, span)) = provided {
                        for (parameter, argument) in parameters.iter().zip(&family_arguments) {
                            match &parameter.kind {
                                GenericParamKind::Type { bounds, .. } => {
                                    let required = self.elaborate_family_bounds(bounds, Some(argument))?;
                                    self.prove_associated_bounds(
                                        argument,
                                        &required,
                                        &family_assumptions,
                                        &callables,
                                        *span,
                                    )?;
                                }
                                GenericParamKind::Meta { .. } | GenericParamKind::Const { .. } => {
                                    // The complete value domain was checked in its
                                    // prefix lexical scope before installing locals.
                                }
                                _ => {
                                    return Err(refusal(
                                        parameter.span,
                                        "associated implementation parameter lacks represented kind evidence",
                                    ));
                                }
                            }
                        }
                        (self.declared_type(ty)?, *span)
                    } else {
                        (
                            associated
                                .default
                                .as_ref()
                                .unwrap()
                                .try_apply_subst(&family_substitution)
                                .map_err(|error| refusal(declaration.span, error))?,
                            declaration.span,
                        )
                    };
                    let bounds: List<_> = associated
                        .bounds
                        .iter()
                        .map(|bound| {
                            bound.instantiate_family_result(
                                associated.binders.self_type, &family_substitution, |name| {
                                    values.get(&Text::from(name)).cloned().ok_or_else(|| {
                                        format!("Self projection `{name}` lacks a concrete declaration in this implementation").into()
                                    })
                                },
                            )
                        })
                        .collect::<std::result::Result<_, _>>()
                        .map_err(|error| refusal(span, error))?;
                    self.prove_associated_bounds(&actual, &bounds, &family_assumptions, &callables, span)
                })();
                self.pop_decl_param_frame();
                checked?;
            }
            Ok(())
        })();
        self.pop_decl_param_frame();
        self.set_current_self_type(previous_self);
        result
    }

    pub(super) fn prove_associated_bounds(
        &mut self,
        ty: &Type,
        bounds: &[ProtocolBound],
        assumptions: &[WhereClause],
        callables: &Map<TypeVar, Type>,
        span: Span,
    ) -> Result<()> {
        self.load_protocol_bound_sources(ty, bounds, assumptions, callables, span)?;
        self.check_instantiated_receiver_conditions(ty, bounds, span)?;
        let expanded = self.staged_proof_receiver(ty, span)?;
        let environment = self.source_type_registration.proof_environment(assumptions, callables);
        self.protocol_checker
            .read()
            .check_universal_bounds_in(expanded.as_ref().unwrap_or(ty), bounds, environment)
            .map_err(|error| refusal(span, error))
    }

    /// Load every declaration on the selected implementation's prerequisite
    /// path before a closed call or a universal obligation asks for a verdict.
    pub(super) fn load_protocol_bound_sources(
        &mut self,
        ty: &Type,
        bounds: &[ProtocolBound],
        assumptions: &[WhereClause],
        callables: &Map<TypeVar, Type>,
        span: Span,
    ) -> Result<()> {
        let mut pending: Vec<_> = bounds.iter().map(|bound| (ty.clone(), bound.clone())).collect();
        let mut seen: Vec<(Type, ProtocolBound)> = Vec::new();
        while let Some((subject, bound)) = pending.pop() {
            if seen.iter().any(|(prior, requirement)| prior == &subject && requirement == &bound) {
                continue;
            }
            if seen.len() == 4096 {
                return Err(refusal(span, "source protocol evidence budget exhausted"));
            }
            seen.push((subject.clone(), bound.clone()));
            let name = self.path_to_string(&bound.protocol);
            self.ensure_stdlib_type_loaded_transitive(&name);
            // Load published metadata implementations for the protocol's blanket
            // impls and for the subject's owner (scalar, nominal, borrowed
            // nominal, or structural) before checking whether the obligation is
            // provable. This also runs during bounded record-field elaboration
            // (`depth > 0`, e.g. `tables: Map<CatalogKey, TableMeta>` inside
            // `SchemaCache`) as long as the protocol/target itself is not
            // actively mid-registration.
            if self.core_metadata.is_some() {
                if self.protocol_checker.read().has_protocol(&name) {
                    for dependency in self.register_stdlib_impls_for_target(&name) {
                        self.ensure_stdlib_type_loaded_transitive(&dependency);
                    }
                }
                let scalar = self.protocol_checker.read().builtin_source_receiver_name(&subject);
                if let Some(scalar) = scalar {
                    let spellings = verum_common::well_known_types::type_names::primitive_identity_spellings(&scalar);
                    let names = std::iter::once(scalar.as_str())
                        .chain(spellings.iter().copied().filter(|name| *name != scalar.as_str()));
                    for name in names {
                        for dependency in self.register_stdlib_impls_for_target(&name.into()) {
                            self.ensure_stdlib_type_loaded_transitive(&dependency);
                        }
                    }
                } else {
                    let mut target = &subject;
                    while let Type::Reference { inner, .. }
                        | Type::CheckedReference { inner, .. }
                        | Type::UnsafeReference { inner, .. }
                        | Type::Pointer { inner, .. } = target
                    {
                        target = inner;
                    }
                    let owner: Option<Text> = match target {
                        Type::Named { path, .. } => Some(self.path_to_string(path)),
                        Type::Generic { name, .. } if !name.starts_with("::") => Some(name.clone()),
                        Type::Slice { .. } => Some(Text::from("Slice")),
                        Type::Array { .. } => Some(Text::from("Array")),
                        Type::Tuple(items) if !items.is_empty() => Some(
                            verum_ast::source_implementation::product_method_catalogue(items.len()),
                        ),
                        Type::Function { params, .. } => Some(
                            verum_ast::source_implementation::function_method_catalogue(params.len()),
                        ),
                        _ => None,
                    };
                    if let Some(owner) = owner
                        && !self.types_being_registered.contains(&owner)
                    {
                        for dependency in self.register_stdlib_impls_for_target(&owner) {
                            self.ensure_stdlib_type_loaded_transitive(&dependency);
                        }
                    }
                }
            }
            self.load_source_bound_implementations(&subject, &bound, assumptions, callables, span)?;
            let expanded = self.staged_proof_receiver(&subject, span)?;
            let proof_receiver = expanded.as_ref().unwrap_or(&subject);
            // A declaration assumption can already prove this goal. Otherwise
            // follow only the actual matched implementation's owned telescope,
            // never guessed protocols for a nominal argument's spelling.
            let environment = self.source_type_registration.proof_environment(assumptions, callables);
            if !bound.is_negative && self.protocol_checker.read()
                .check_universal_bounds_in(proof_receiver, std::slice::from_ref(&bound), environment).is_ok() {
                continue;
            }
            // A matched header's prerequisites can be declared in the same
            // unpublished source as the outer goal, including after its use.
            let structural = self.structural_protocol_head(proof_receiver, span)?;
            self.load_protocol_owner_candidates(
                &name, super::implementation_sources::ProtocolOwnerSelection::Obligation(structural),
            )?;
            self.load_scoped_bound_implementations(&subject, &bound, structural)?;
            let registry = self.protocol_checker.read();
            let environment = self.source_type_registration.proof_environment(assumptions, callables);
            let requirements = registry.source_bound_requirements(&subject, proof_receiver, &bound, environment)
                .map_err(|error| refusal(span, error))?;
            for clause in requirements {
                for required in clause.bounds {
                    pending.push((clause.ty.clone(), required));
                }
            }
        }
        Ok(())
    }
}

fn refusal(span: Span, message: impl Into<Text>) -> TypeError {
    TypeError::OtherWithCodeSpanned {
        code: "E405".into(),
        msg: message.into(),
        span,
    }
}
