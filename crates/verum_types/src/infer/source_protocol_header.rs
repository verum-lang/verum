//! In-progress source headers are local proof context, never published protocols.
use super::TypeChecker;
use crate::{
    Result, Type, TypeError,
    protocol::{AssociatedType, ProtocolBound, ProtocolConstraints, ProtocolMethod, WhereClause},
};
use verum_ast::{
    GenericParam, Span,
    decl::{ProtocolItem, ProtocolItemKind},
};
use verum_common::{List, Map, Text};

pub(super) type DynObligations = List<(Span, verum_common::Set<Text>)>;

#[derive(Clone, Debug)]
pub(super) struct MemberProjection {
    receiver: Type,
    name: Text,
    arguments: List<Type>,
    assumptions: List<WhereClause>,
    span: Span,
}

#[derive(Clone, Debug)]
pub(crate) struct SourceProtocolHeader {
    pub identity: Text,
    pub parameters: std::sync::Arc<List<GenericParam>>,
    pub owner: Option<List<Type>>,
    pub constraints: ProtocolConstraints,
    pub associated: Map<Text, AssociatedType>,
    pub(super) methods: Map<Text, ProtocolMethod>,
    pub supers: List<ProtocolBound>,
    pub(super) dyn_required: DynObligations,
    pub(super) pending_members: Option<Vec<MemberProjection>>,
}

impl SourceProtocolHeader {
    pub(super) fn declaration(&self) -> crate::protocol::AssociatedDeclarationHeader<'_> {
        crate::protocol::AssociatedDeclarationHeader {
            identity: &self.identity,
            constraints: &self.constraints,
            associated: &self.associated,
            supers: &self.supers,
        }
    }

    fn owns_self(&self, receiver: &Type) -> bool {
        receiver.is_declared_self() || matches!(
            (&self.constraints, receiver),
            (ProtocolConstraints::Declared { self_type, .. }, Type::Var(variable)) if variable == self_type
        )
    }

    pub(super) fn self_bound(&self, span: Span) -> Option<ProtocolBound> {
        let args = self.owner.clone()?;
        let protocol = verum_ast::Path::new(
            self.identity.as_str().split('.')
                .map(|part| verum_ast::PathSegment::Name(verum_ast::Ident::new(part, span)))
                .collect(),
            span,
        );
        Some(ProtocolBound { protocol, args, associated_types: Map::new(), is_negative: false })
    }
}

fn invalid(span: Span, message: impl Into<Text>) -> TypeError {
    TypeError::OtherWithCodeSpanned {
        code: "E405".into(),
        msg: message.into(),
        span,
    }
}

impl TypeChecker {
    /// Every source registration route uses the same two phases. A later
    /// associated declaration is available to an earlier method, but a failed
    /// method cannot publish an incomplete protocol or leak its header outward.
    pub(super) fn elaborate_protocol_members(
        &mut self,
        identity: Text,
        parameters: &[GenericParam],
        constraints: &ProtocolConstraints,
        supers: &[ProtocolBound],
        items: &[ProtocolItem],
        declared_default_methods: &[Text],
    ) -> Result<(Map<Text, ProtocolMethod>, Map<Text, AssociatedType>, DynObligations)> {
        // A recursive source load introduces a different Self. Its method
        // obligations must not inherit the caller's equally-spelled receiver.
        let previous = std::mem::take(&mut self.source_type_registration.projection_assumptions);
        let callables = std::mem::take(&mut self.source_type_registration.callable_assumptions);
        let equalities = std::mem::take(&mut self.source_type_registration.type_equalities);
        let result = self.elaborate_protocol_members_in_scope(
            identity,
            parameters,
            constraints,
            supers,
            items,
            declared_default_methods,
        );
        self.source_type_registration.projection_assumptions = previous;
        self.source_type_registration.callable_assumptions = callables;
        self.source_type_registration.type_equalities = equalities;
        result
    }

    fn elaborate_protocol_members_in_scope(
        &mut self,
        identity: Text,
        parameters: &[GenericParam],
        constraints: &ProtocolConstraints,
        supers: &[ProtocolBound],
        items: &[ProtocolItem],
        declared_default_methods: &[Text],
    ) -> Result<(
        Map<Text, ProtocolMethod>,
        Map<Text, AssociatedType>,
        DynObligations,
    )> {
        let span = items.first().map(|item| item.span).unwrap_or_default();
        let owner = match constraints {
            ProtocolConstraints::Declared { parameters, .. } => Some(
                parameters
                    .iter()
                    .map(|binder| binder.declaration_type().map_err(|message| invalid(span, message)))
                    .collect::<Result<_>>()?,
            ),
            _ if parameters.is_empty() => Some(List::new()),
            _ => None,
        };
        let header = SourceProtocolHeader {
            identity,
            parameters: std::sync::Arc::new(parameters.iter().cloned().collect()),
            owner,
            constraints: constraints.clone(),
            associated: Map::new(),
            methods: Map::new(),
            supers: supers.iter().cloned().collect(),
            dyn_required: List::new(),
            pending_members: Some(Vec::new()),
        };
        let self_bound = header.self_bound(span);
        self.source_type_registration.headers.push(header);
        let result = (|| {
            let mut associated = Map::new();
            for item in items {
                if let ProtocolItemKind::Type { name, .. } = &item.kind {
                    let declaration = self.elaborate_associated_type(parameters, constraints, &item.kind)?;
                    if associated.insert(name.name.clone(), declaration).is_some() {
                        return Err(invalid(item.span, "duplicate associated declaration"));
                    }
                }
            }
            let header = self.source_type_registration.headers.last_mut().unwrap();
            header.associated = associated;
            // Siblings share a lexical telescope irrespective of source order.
            // All uses must pass formation before any member is published.
            for usage in header.pending_members.take().unwrap() {
                self.validate_projection_with_header(self.source_type_registration.headers.last(),
                    &usage.receiver, &usage.name, &usage.arguments, &usage.assumptions, usage.span)?;
            }
            if let Some(bound) = self_bound {
                let receiver = Type::Named {
                    path: verum_ast::Path::single(verum_ast::Ident::new("Self", span)),
                    args: List::new(),
                };
                let mut bounds = List::from_iter([bound]);
                // This protocol is not published until its signatures succeed.
                // Its declared edges already constrain the local Self, including
                // when Self appears as an argument of a superprotocol.
                if let ProtocolConstraints::Declared { self_type, parameter_bounds, callable_bounds, .. } = constraints {
                    let substitution = [(*self_type, receiver.clone())].into_iter().collect();
                    for inherited in supers {
                        bounds.push(inherited.try_apply_subst(&substitution)
                            .map_err(|message| invalid(inherited.protocol.span, message))?);
                    }
                    for (subject, contract) in callable_bounds {
                        let subject = subject.try_apply_subst(&substitution).map_err(|m| invalid(span, m))?;
                        let contract = contract.try_apply_subst(&substitution).map_err(|m| invalid(span, m))?;
                        self.source_type_registration.callable_assumptions.push((subject, contract));
                    }
                    for clause in parameter_bounds {
                        self.source_type_registration.projection_assumptions.push(
                            clause.try_apply_subst(&substitution)
                                .map_err(|message| invalid(span, message))?
                        );
                    }
                }
                self.source_type_registration.projection_assumptions.push(WhereClause {
                    ty: receiver, bounds,
                });
            }
            // A value-producing type family may be declared after a consumer.
            // Register its checked signature before the remaining members.
            let methods = items.iter().filter_map(|item| match &item.kind {
                ProtocolItemKind::Function { decl, .. } => Some((item, decl)),
                _ => None,
            });
            let universe_result = |decl: &verum_ast::FunctionDecl| decl.return_type.as_ref()
                .is_some_and(|ty| matches!(ty.kind, verum_ast::TypeKind::Universe { .. }));
            for (item, _) in methods.clone().filter(|(_, decl)| universe_result(decl))
                .chain(methods.filter(|(_, decl)| !universe_result(decl))) {
                if let ProtocolItemKind::Function { decl, default_impl } = &item.kind {
                    let identity = self.source_type_registration.headers.last().unwrap().identity.clone();
                    let method = self.elaborate_protocol_method(
                        parameters, Some(&identity),
                        constraints,
                        decl,
                        decl.body.is_some() || default_impl.is_some() || declared_default_methods.contains(&decl.name.name),
                        default_impl.as_ref(),
                    )?;
                    if self.source_type_registration.headers.last_mut().unwrap().methods
                        .insert(decl.name.name.clone(), method).is_some() {
                        return Err(invalid(item.span, "duplicate protocol method"));
                    }
                }
            }
            Ok(())
        })();
        let header = self.source_type_registration.headers.pop()
            .expect("source protocol member scope remains active during elaboration");
        result.map(|()| (header.methods, header.associated, header.dyn_required))
    }

    /// A projection is a type only after its receiver proves an exact declared
    /// member. The spelling `::Name` alone carries no such authority.
    pub(super) fn validate_source_projection(
        &mut self,
        receiver: &Type,
        name: &Text,
        arguments: &[Type],
        span: Span,
    ) -> Result<()> {
        if matches!(receiver, Type::Meta { .. } | Type::Unknown) {
            return Err(invalid(span, "associated projection has no type receiver"));
        }
        let mut assumptions: List<_> = self
            .type_var_bounds
            .iter()
            .map(|(variable, bounds)| WhereClause {
                ty: self.unifier.apply(&Type::Var(*variable)),
                bounds: bounds.clone(),
            })
            .collect();
        assumptions.extend(
            self.source_type_registration
                .projection_assumptions
                .iter()
                .cloned(),
        );
        if let Some(header) = self.source_type_registration.headers.last_mut()
            && header.owns_self(receiver)
            && let Some(pending) = &mut header.pending_members
        {
            pending.push(MemberProjection {
                receiver: receiver.clone(), name: name.clone(),
                arguments: arguments.to_vec().into(), assumptions, span,
            });
            return Ok(());
        }
        self.validate_projection_with_header(
            self.source_type_registration.headers.last(),
            receiver,
            name,
            arguments,
            &assumptions,
            span,
        )
    }

    pub(super) fn validate_projection_with_header(
        &self,
        header: Option<&SourceProtocolHeader>,
        receiver: &Type,
        name: &Text,
        arguments: &[Type],
        assumptions: &[WhereClause],
        span: Span,
    ) -> Result<()> {
        let mut assumptions: List<_> = assumptions.iter().cloned().collect();
        if receiver.is_declared_self() || header.is_some_and(|header| header.owns_self(receiver)) {
            let header = header.ok_or_else(|| {
                invalid(
                    span,
                    "associated Self projection has no declaring protocol header",
                )
            })?;
            let bound = header.self_bound(span).ok_or_else(|| {
                invalid(
                    span,
                    "associated projection owner has no represented declaration telescope",
                )
            })?;
            assumptions.push(WhereClause {
                ty: receiver.clone(),
                bounds: List::from_iter([bound]),
            });
        }
        let application = self
            .protocol_checker
            .read()
            .resolve_associated_family_with_header(
                receiver,
                name,
                arguments,
                &assumptions,
                header.map(SourceProtocolHeader::declaration),
            )
            .map_err(|message| invalid(span, message))?;
        if application.is_none() {
            return Err(invalid(
                span,
                format!("associated projection `{name}` has no unique declared receiver bound"),
            ));
        }
        Ok(())
    }
}
