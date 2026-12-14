//! Check the implicit work executed by a selected source body when values leave scope.
use super::*;

/// Potentially owned locals, discarded temporaries and overwritten slots
/// can invoke Drop while a function is executing. A nested closure owns its
/// own execution scope.
pub(super) enum Retirement {
    Value(Span, Option<Span>, List<ArgumentSite>),
    Initializer(Span, Option<Span>, List<ArgumentSite>),
    ConsumedReceiver { call: Span, value: Span, receiver: Option<Span>, arguments: List<ArgumentSite> },
    Iterator(Span),
    Match(Span, Option<Span>, List<ArgumentSite>, List<ReturnedCase>),
}

/// A whole affine binding returned from this match outlives the callback.
/// The other fields of the same constructor still leave scope here.
pub(super) struct ReturnedCase {
    tag: Text,
    field: Option<ReturnedField>,
    construction: Option<(Span, crate::context::ReturnedValue)>,
}

enum ReturnedField {
    Payload,
    Position(usize),
    Name(Text),
}

pub(super) fn plain_tail(mut expr: &Expr) -> &Expr {
    loop {
        expr = match &expr.kind {
            ExprKind::Paren(inner) | ExprKind::Return(Some(inner)) => inner,
            ExprKind::Block(block) if block.stmts.is_empty() && let Some(tail) = block.expr.as_deref() => tail,
            _ => return expr,
        };
    }
}

fn temporary_owner(mut expression: &Expr) -> Option<&Expr> {
    while let ExprKind::Paren(inner) = &expression.kind { expression = inner; }
    (!matches!(expression.kind, ExprKind::Path(_) | ExprKind::TypeExpr(_) | ExprKind::Field { .. }
        | ExprKind::TupleIndex { .. } | ExprKind::Index { .. }
        | ExprKind::Unary { op: UnOp::Deref, .. })).then_some(expression)
}

impl ReturnedCase {
    fn from_arm(checker: &TypeChecker, arm: &verum_ast::pattern::MatchArm, remaining: &mut usize) -> Option<Self> {
        use verum_ast::pattern::VariantPatternData;
        let PatternKind::Variant { path, data } = &arm.pattern.kind else { return None; };
        if arm.guard.is_some() || arm.with_clause.is_some() { return None; }
        let value = plain_tail(&arm.body);
        let mut construction = None;
        let result = if let ExprKind::Path(path) = &value.kind {
            path.as_ident().map(|id| &id.name)
        } else {
            Self::enclosed_binding(value, remaining).and_then(|name| {
                let body = super::super::returned_values::enclosing_constructor(checker, value, name)?;
                construction = Some((value.span, body));
                Some(name)
            })
        };
        let returned = |pattern: &Pattern| matches!(&pattern.kind,
            PatternKind::Ident { name, by_ref: false, subpattern: None, .. } if Some(&name.name) == result);
        let field = match data {
            Some(VariantPatternData::Tuple(fields)) => fields.iter().position(returned).map(|index|
                if fields.len() == 1 { ReturnedField::Payload } else { ReturnedField::Position(index) }),
            Some(VariantPatternData::Record { fields, .. }) => fields.iter().find(|field|
                field.pattern.as_ref().map_or(Some(&field.name.name) == result, returned))
                .map(|field| ReturnedField::Name(field.name.name.clone())),
            None => None,
        };
        Some(Self { tag: path.last_segment_name().into(), field, construction })
    }

    /// Bound the total number of candidate constructor slots across the source body.
    /// A declaration-backed type proof below validates this syntactic candidate.
    fn enclosed_binding<'a>(mut value: &'a Expr, remaining: &mut usize) -> Option<&'a Text> {
        loop {
            *remaining = remaining.checked_sub(1)?;
            value = match &value.kind {
                ExprKind::Paren(inner) => inner,
                ExprKind::Path(path) => return Some(&path.as_ident()?.name),
                ExprKind::MethodCall { receiver, args, type_args, .. }
                    if type_args.is_empty() && matches!(receiver.kind, ExprKind::Path(_)) => {
                        let [argument] = args.as_slice() else { return None; };
                        argument
                    }
                ExprKind::Tuple(parts) => {
                    let [part] = parts.as_slice() else { return None; };
                    part
                }
                ExprKind::Record { fields, base: None, .. } => {
                    let [field] = fields.as_slice() else { return None; };
                    if !field.attributes.is_empty() { return None; }
                    match &field.value { Some(value) => value, None => return Some(&field.name.name) }
                }
                _ => return None,
            };
        }
    }
}

impl Retirement {
    fn value(expression: &Expr) -> Self {
        Self::Value(expression.span, method_receiver_site(expression), argument_sites(expression))
    }
}

pub(super) struct ScopeCleanup<'a> {
    checker: &'a TypeChecker,
    constructor_steps: usize,
    sites: List<Retirement>,
    returned: Set<*const Expr>,
}

impl<'a> ScopeCleanup<'a> {
    pub(super) fn for_body(
        checker: &'a TypeChecker,
        body: &verum_ast::FunctionBody,
    ) -> List<Retirement> {
        let mut scope = Self {
            checker,
            constructor_steps: MAX_SOURCE_CALL_STEPS,
            sites: List::new(),
            returned: Set::new(),
        };
        let tail = match body {
            verum_ast::FunctionBody::Block(block) => block.expr.as_deref(),
            verum_ast::FunctionBody::Expr(expression) => Some(expression),
        };
        if let Some(tail) = tail { scope.returned.insert(std::ptr::from_ref(plain_tail(tail))); }
        match body {
            verum_ast::FunctionBody::Block(block) => scope.visit_block(block),
            verum_ast::FunctionBody::Expr(expression) => scope.visit_expr(expression),
        }
        scope.sites
    }

    pub(super) fn for_expression(
        checker: &'a TypeChecker,
        expression: &Expr,
    ) -> List<Retirement> {
        let mut scope = Self {
            checker,
            constructor_steps: MAX_SOURCE_CALL_STEPS,
            sites: List::new(),
            returned: [std::ptr::from_ref(plain_tail(expression))].into_iter().collect(),
        };
        scope.visit_expr(expression);
        scope.sites
    }
}

impl Visitor for ScopeCleanup<'_> {
    fn visit_stmt(&mut self, stmt: &verum_ast::Stmt) {
        use verum_ast::StmtKind;
        if !self.checker.cfg_evaluator.should_include(&stmt.attributes) {
            return;
        }
        let value = match &stmt.kind {
            StmtKind::Let { value, .. } => value.as_ref(),
            StmtKind::LetElse { value, .. } | StmtKind::Expr { expr: value, .. } => Some(value),
            _ => None,
        };
        if let Some(value) = value {
            let immutable = match &stmt.kind {
                StmtKind::Expr { .. } => true,
                StmtKind::Let { pattern, .. } => matches!(pattern.kind,
                    PatternKind::Wildcard | PatternKind::Ident { mutable: false, by_ref: false, subpattern: None, .. }),
                _ => false,
            };
            if immutable && matches!(value.kind, ExprKind::Call { .. } | ExprKind::MethodCall { .. }) {
                self.sites.push(Retirement::Initializer(value.span, method_receiver_site(value), argument_sites(value)));
            } else {
                self.sites.push(Retirement::value(value));
            }
        }
        walk_stmt(self, stmt);
    }
    fn visit_expr(&mut self, expression: &Expr) {
        match &expression.kind {
            ExprKind::Closure { .. } => return,
            ExprKind::Return(Some(value)) => { self.returned.insert(std::ptr::from_ref(plain_tail(value))); }
            ExprKind::Match { expr, arms } if let Some(subject) = temporary_owner(expr) => {
                let cases = if arms.len() <= MAX_SOURCE_CALL_STEPS
                    && self.returned.contains(&std::ptr::from_ref(expression)) {
                    arms.iter().filter(|arm| self.checker.cfg_evaluator.should_include(&arm.attributes))
                        .map(|arm| ReturnedCase::from_arm(self.checker, arm, &mut self.constructor_steps)).collect::<Option<List<_>>>()
                } else { None };
                self.sites.push(Retirement::Match(subject.span, method_receiver_site(subject),
                    argument_sites(subject), cases.unwrap_or_default()));
            }
            ExprKind::For { iter, .. } => self.sites.push(Retirement::Iterator(iter.span)),
            ExprKind::MethodCall { receiver, args, .. }
                if args.is_empty() && self.checker.type_registry.consumes_receiver(expression.span)
                    && let Some(owner) = temporary_owner(receiver) =>
            {
                self.sites.push(Retirement::ConsumedReceiver {
                    call: expression.span,
                    value: owner.span,
                    receiver: method_receiver_site(owner),
                    arguments: argument_sites(owner),
                });
            }
            ExprKind::Field { expr: owner, .. }
            | ExprKind::TupleIndex { expr: owner, .. }
            | ExprKind::OptionalChain { expr: owner, .. }
            | ExprKind::Index { expr: owner, .. }
            | ExprKind::MethodCall {
                receiver: owner, ..
            }
            | ExprKind::Unary {
                op: UnOp::Ref | UnOp::RefMut,
                expr: owner,
            } => {
                if let Some(owner) = temporary_owner(owner) {
                    self.sites.push(Retirement::value(owner));
                }
            }
            ExprKind::Binary { op, left, .. } if op.is_assignment() => {
                self.sites.push(Retirement::value(left))
            }
            _ => (),
        }
        walk_expr(self, expression);
    }
    fn visit_item(&mut self, _: &verum_ast::Item) {}
}

impl TypeChecker {
    pub(super) fn synchronous_cleanup(
        &mut self,
        sites: List<Retirement>,
        instance: Option<&crate::unify::Unifier>,
        mut pending: Option<&mut List<CallObligation>>,
    ) -> bool {
        if sites.len() > MAX_SOURCE_CALL_STEPS {
            return false;
        }
        sites.into_iter().all(|retirement| {
            let (site, receiver, arguments) = match &retirement {
                Retirement::ConsumedReceiver { call, value, receiver, arguments } => {
                    // With no further arguments to evaluate, the selected method owns the
                    // temporary. Check that method for the transfer or destruction of self.
                    if let Some(pending) = pending.as_deref_mut()
                        && let Some(actual) = self.type_registry.lookup_expr(*value)
                        && let Some(selected) = self.type_registry.consuming_source_receiver(*call)
                        && self.returned_input_type_matches(actual, selected)
                        && let Some(mut obligation) = self.call_obligation(*call, Some(*value), &[], false, instance)
                    {
                        if pending.len() >= MAX_SOURCE_CALL_STEPS { return false; }
                        if let Some(matcher) = instance { obligation.instance.specialize(matcher); }
                        pending.push(obligation);
                        return true;
                    }
                    (*value, *receiver, arguments.as_slice())
                }
                Retirement::Initializer(site, receiver, arguments)
                | Retirement::Value(site, receiver, arguments) | Retirement::Match(site, receiver, arguments, _) =>
                    (*site, *receiver, arguments.as_slice()),
                Retirement::Iterator(site) => (*site, None, &[][..]),
            };
            let ty = self.type_registry.lookup_expr(site).map(|ty| {
                let inferred = self.unifier.apply(ty);
                match instance { Some(matcher) => matcher.apply(&inferred), None => inferred }
            });
            if !matches!(retirement, Retirement::Iterator(_)) && ty.as_ref().is_none_or(|ty| !ty.free_vars().is_empty())
                && let Some(pending) = pending.as_deref_mut()
                && let Some(mut call) = self.call_obligation(site, receiver, arguments, true, instance)
            {
                if let Some(matcher) = instance { call.instance.specialize(matcher); }
                pending.push(call);
                return true;
            }
            let Some(ty) = ty else {
                tracing::debug!(target: "verum_types::callable_contract", owner = %self.current_module_path, ?site,
                    "scope retirement has no checked type");
                return false;
            };
            let checked = if matches!(retirement, Retirement::Iterator(_)) {
                pending.as_deref_mut().is_some_and(|pending| self.iteration_cleanup(&ty, site, pending))
            } else if matches!(retirement, Retirement::Initializer(..))
                && let [argument] = arguments
                && self.source_type_registration.callable_inputs.get(&argument.span).is_some_and(Option::is_some)
                && let Some((owner, [Type::Function { .. }])) = self.conversion_nominal_head(&ty)
                && self.declared_runtime_storage_carrier(&owner) == Some(verum_common::well_known_types::WellKnownType::Heap)
                && let Some(pending) = pending.as_deref_mut()
                && let Some(mut call) = self.call_obligation(site, receiver, arguments, true, instance)
            {
                // The selected constructor must prove what it stored. Neither
                // a result type nor the argument's capture list suffices alone.
                if pending.len() >= MAX_SOURCE_CALL_STEPS { return false; }
                if let Some(matcher) = instance { call.instance.specialize(matcher); }
                if call.instance.result.as_ref().is_none_or(|result| !self.returned_input_type_matches(&ty, result)) {
                    return false;
                }
                pending.push(call);
                true
            } else if matches!(retirement, Retirement::Value(..) | Retirement::Initializer(..) | Retirement::ConsumedReceiver { .. }) && matches!(ty, Type::Function { .. })
                && self.write_value_has_no_selected_drop(&ty, site)
                && let Some(Some(captures)) = self.source_type_registration.callable_inputs.get(&site).cloned()
            {
                // Dropping a closure releases its actual captures. The code it
                // would execute on invocation is independent of that cleanup.
                captures.iter().all(|capture| {
                    let capture = instance.map_or_else(|| capture.clone(), |matcher| matcher.apply(capture));
                    self.return_value_has_trivial_cleanup(&capture)
                        || self.storage_cleanup(&capture, site, pending.as_deref_mut())
                })
            } else if let Retirement::Match(_, _, _, cases) = &retirement
                && cases.iter().any(|case| case.field.is_some())
                && let Some(pending) = pending.as_deref_mut()
            {
                self.returned_case_cleanup(&ty, site, cases, instance, pending)
            } else {
                self.return_value_has_trivial_cleanup(&ty)
                    || self.storage_cleanup(&ty, site, pending.as_deref_mut())
            };
            if !checked && pending.is_some() {
                tracing::debug!(target: "verum_types::callable_contract", owner = %self.current_module_path, ?site, %ty,
                    "scope retirement has no synchronous operation");
            }
            checked
        })
    }

    fn returned_case_cleanup(&mut self, ty: &Type, site: Span, arms: &[ReturnedCase],
        instance: Option<&crate::unify::Unifier>, pending: &mut List<CallObligation>) -> bool {
        if self.return_value_has_trivial_cleanup(ty) { return true; }
        let declared_sum = self.conversion_nominal_head(ty).and_then(|(name, _)|
            self.source_type_registration.completed_declaration(&name)).is_some_and(|source|
            matches!(source.body, verum_ast::decl::TypeDeclBody::Variant(_))
                && source.resource_modifier != Some(verum_ast::ResourceModifier::Linear));
        if !declared_sum || !self.write_value_has_no_selected_drop(ty, site) {
            return self.storage_cleanup(ty, site, Some(pending));
        }
        let Ok(Type::Variant(cases)) = self.expand_generic_to_variant(ty)
        else { return self.storage_cleanup(ty, site, Some(pending)); };
        let analyzed: Set<_> = arms.iter().map(|arm| &arm.tag).collect();
        if !cases.keys().all(|tag| analyzed.contains(&tag)) { return self.storage_cleanup(ty, site, Some(pending)); }
        for arm in arms {
            let Some(payload) = cases.get(&arm.tag) else { return false; };
            let mut field = |ty: &Type, transferred: bool| {
                if transferred && self.type_contains_affine(ty) {
                    let kept = arm.construction.as_ref().is_none_or(|(span, body)| {
                        let Some(result) = self.type_registry.lookup_expr(*span) else { return false; };
                        let result = self.unifier.apply(result);
                        let result = match instance { Some(matcher) => matcher.apply(&result), None => result };
                        self.constructor_accepts_match_payload(body, ty, &result, *span)
                    });
                    if kept { return true; }
                }
                self.storage_cleanup(ty, site, Some(pending))
            };
            let complete = match (&arm.field, payload) {
                (Some(ReturnedField::Payload), ty) => field(ty, true),
                (Some(ReturnedField::Position(index)), Type::Tuple(parts)) =>
                    parts.iter().enumerate().all(|(i, ty)| field(ty, i == *index)),
                (Some(ReturnedField::Name(name)), Type::Record(parts)) =>
                    parts.iter().all(|(key, ty)| field(ty, key == name)),
                _ => field(payload, false),
            };
            if !complete { return false; }
        }
        true
    }

    /// Owned iteration invokes the selected IntoIterator and Iterator methods
    /// and retires the cursor, including on an early loop exit.
    fn iteration_cleanup(
        &mut self,
        ty: &Type,
        site: Span,
        pending: &mut List<CallObligation>,
    ) -> bool {
        use verum_common::well_known_types::WellKnownProtocol as Role;
        let Ok(Some(iteration)) = self.resolve_into_iterator_with_loading(ty, site) else {
            return false;
        };
        // A yielded value may be retired by the loop binding on any iteration.
        if !self.storage_cleanup(&iteration.item, site, Some(pending)) {
            return false;
        }
        let cursor = &iteration.iter;
        for (role, name, receiver) in [
            (Role::IntoIterator, "into_iter", ty),
            (Role::Iterator, "next", cursor),
        ] {
            let Some(call) = self.implicit_protocol_call(role, name, receiver, site) else {
                return false;
            };
            pending.push(call);
        }
        self.storage_cleanup(cursor, site, Some(pending))
    }

    pub(super) fn implicit_protocol_call(
        &mut self,
        role: verum_common::well_known_types::WellKnownProtocol,
        name: &str,
        receiver: &Type,
        site: Span,
    ) -> Option<CallObligation> {
        let protocol = crate::protocol::ProtocolBound::simple(
            Self::text_to_path(&self.source_operator_name(role)?),
        );
        let instance = CallInstance {
            retired_slot: false,
            caller_records: List::new(),
            default_arguments: List::new(),
            supplied_arguments: 0,
            protocol_arguments: List::new(),
            parameters: List::new(),
            environments: List::new(),
            result: None,
            receiver: None,
        };
        self.protocol_source_call(&protocol, &name.into(), receiver, None, site, instance)
    }

    pub(super) fn protocol_source_call(
        &mut self,
        bound: &crate::protocol::ProtocolBound,
        name: &Text,
        receiver: &Type,
        kind: Option<crate::core_metadata::ReceiverKind>,
        site: Span,
        mut instance: CallInstance,
    ) -> Option<CallObligation> {
        use verum_ast::decl::{FunctionParamKind as Param, ImplItemKind};
        if matches!(receiver, Type::DynProtocol { .. } | Type::Exists { .. })
            || !std::iter::once(receiver).chain(bound.types()).all(|ty| self.protocol_dispatch_type_is_known(ty))
        {
            return None;
        }
        self.load_source_bound_implementations(receiver, bound, &[], &Default::default(), site).ok()?;
        let (owner, selected, declaration) = {
            let protocols = self.protocol_checker.read();
            let implementation = protocols
                .find_impl_for_instantiation(receiver, &bound.protocol, &bound.args)?
                .0;
            let (owner, block, member) = protocols.source_member_for_implementation(implementation, name)?;
            if let Some(member) = member {
                let method = block.items.get(member)?;
                let ImplItemKind::Function(function) = &method.kind else { return None; };
                if !self.cfg_evaluator.should_include(&method.attributes)
                    || !self.cfg_evaluator.should_include(&function.attributes)
                {
                    return None;
                }
                let source = self.callable_source_module(&owner)?;
                let mut matches = source.module().items.iter().enumerate().filter(|(_, item)| {
                    self.cfg_evaluator.should_include(&item.attributes)
                        && matches!(&item.kind, ItemKind::Impl(candidate) if candidate == block.as_ref())
                });
                let (item, _) = matches.next()?;
                if matches.next().is_some() { return None; }
                (owner, SourceFunction { source, item, member: Some(member) }, function.clone())
            } else {
                let protocol = protocols.lookup_protocol(&bound.protocol)?;
                if !protocol.methods.get(name)?.has_default { return None; }
                instance.default_arguments = bound.args.clone();
                self.protocol_default_source(protocol, name)?
            }
        };
        let declared_kind = crate::core_metadata::ReceiverKind::from_declaration(&declaration);
        let static_call = kind == Some(crate::core_metadata::ReceiverKind::None);
        if kind.is_some_and(|kind| kind != declared_kind)
            || declaration.params.len() != instance.parameters.len() + usize::from(!static_call) {
            return None;
        }
        if !static_call {
            instance.receiver = Some(match declaration.params.first()?.kind {
                Param::SelfValue | Param::SelfValueMut | Param::SelfOwn | Param::SelfOwnMut => receiver.clone(),
                Param::SelfRef => Type::reference(false, receiver.clone()),
                Param::SelfRefMut => Type::reference(true, receiver.clone()),
                _ => return None,
            });
        }
        Some(CallObligation {
            span: site,
            target: (owner, Shared::new(declaration)),
            source: selected,
            instance,
            retire_result: false,
        })
    }

    pub(super) fn protocol_default_source(
        &self, protocol: &crate::protocol::Protocol, name: &Text,
    ) -> Option<(Text, SourceFunction, verum_ast::FunctionDecl)> {
        let (owner, declared_name) = protocol.name.rsplit_once('.')?;
        let owner = Text::from(owner);
        let source = self.callable_source_module(&owner)?;
        let items = &source.module().items;
        if items.len() > MAX_SOURCE_CALL_STEPS { return None; }
        let mut declarations = items.iter().enumerate().filter_map(|(position, item)| {
            let source = SourceFunction::protocol(&item.kind)?;
            (source.name.as_str() == declared_name && source.span == protocol.span && self.cfg_evaluator.should_include(&item.attributes))
                .then_some((position, source.members))
        });
        let (item, members) = declarations.next()?;
        if declarations.next().is_some() || members.len() > MAX_SOURCE_CALL_STEPS { return None; }
        let mut methods = members.iter().enumerate().filter_map(|(position, method)| match &method.kind {
            verum_ast::decl::ProtocolItemKind::Function { decl, default_impl }
                if &decl.name.name == name && self.cfg_evaluator.should_include(&decl.attributes) =>
                    Some((position, decl, default_impl)),
            _ => None,
        });
        let (member, header, default_body) = methods.next()?;
        if methods.next().is_some() { return None; }
        let mut declaration = header.clone();
        declaration.body = Some(header.body.as_ref().or(default_body.as_ref())?.clone());
        Some((owner, SourceFunction { source, item, member: Some(member) }, declaration))
    }
}
