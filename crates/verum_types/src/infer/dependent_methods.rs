//! A type-valued call is a neutral term in a value telescope. Its receiver
//! and each index belong to that telescope even when their types coincide.
use super::{
    TypeChecker,
    protocol_methods::{AppliedProtocolMethod, ProtocolMethodReceiver},
};
use crate::{
    Result, Type, TypeError,
    computational_properties::PropertyRequirement,
    ty::{NeutralHead, NeutralTerm},
};
use verum_ast::{
    Expr, ExprKind, FunctionDecl, Ident, Span, TypeKind, decl::FunctionParamKind,
    method_dispatch::ReceiverKind, pattern::PatternKind, ty::PathSegment,
};
use verum_common::{List, Map, Text};

fn invalid(span: Span, message: impl Into<Text>) -> TypeError {
    TypeError::OtherWithCodeSpanned {
        code: "E405".into(),
        msg: message.into(),
        span,
    }
}

fn neutral(head: NeutralHead, operands: List<Type>, sort: Type) -> Type {
    Type::Neutral(Box::new(NeutralTerm {
        head,
        operands,
        sort,
    }))
}

fn type_valued_method(result: Type, member: &Ident, span: Span) -> Result<Type> {
    if !matches!(result.type_of(), Type::Universe { .. }) {
        return Err(invalid(
            span,
            format!("method `{member}` does not return a type"),
        ));
    }
    Ok(result)
}

fn instantiate_term_slots(
    ty: &Type,
    owner: &Text,
    mut at: impl FnMut(usize) -> Result<Type>,
) -> Result<Type> {
    let mut result = ty.clone();
    result.try_replace_types(|node| -> Result<Option<Type>> {
        if let Type::Neutral(term) = node
            && let NeutralHead::Parameter {
                owner: declared,
                slot,
            } = &term.head
            && declared == owner
        {
            return at(*slot).map(Some);
        }
        Ok(None)
    })?;
    Ok(result)
}

impl TypeChecker {
    pub(super) fn term_owner(&self, declaration: &FunctionDecl) -> Text {
        Self::term_owner_in(&self.current_module_path, declaration)
    }

    pub(super) fn term_owner_in(module: &Text, declaration: &FunctionDecl) -> Text {
        format!("{module}.{}@{}", declaration.name, declaration.span.start).into()
    }
    /// Every domain sees exactly the value parameters preceding it.
    pub(super) fn callable_term_telescope(
        &mut self,
        declaration: &FunctionDecl,
        include_receiver: bool,
    ) -> Result<(List<Type>, Option<Type>)> {
        let prior = self
            .source_type_registration
            .term_parameters
            .replace(Map::new());
        let result = (|| {
            let owner = self.term_owner(declaration);
            let mut params = List::new();
            for (slot, param) in declaration.params.iter().enumerate() {
                let (name, ty) = match &param.kind {
                    FunctionParamKind::Regular { pattern, ty, .. } => {
                        let ty = self.declared_type(ty)?;
                        params.push(ty.clone());
                        match &pattern.kind {
                            PatternKind::Ident {
                                name,
                                by_ref: false,
                                mutable: false,
                                subpattern: None,
                            } => (name.name.clone(), ty),
                            PatternKind::Ident { name, .. } => {
                                self.source_type_registration
                                    .term_parameters
                                    .as_mut()
                                    .unwrap()
                                    .insert(name.name.clone(), None);
                                continue;
                            }
                            _ => continue,
                        }
                    }
                    receiver => {
                        if include_receiver {
                            params.push(Type::Unit);
                        }
                        if !matches!(
                            receiver,
                            FunctionParamKind::SelfRef
                                | FunctionParamKind::SelfRefChecked
                                | FunctionParamKind::SelfValue
                        ) {
                            continue;
                        }
                        let Some(ty) = self.current_self_type.clone() else {
                            continue;
                        };
                        ("self".into(), ty)
                    }
                };
                self.source_type_registration
                    .term_parameters
                    .as_mut()
                    .unwrap()
                    .insert(
                        name,
                        Some(neutral(
                            NeutralHead::Parameter {
                                owner: owner.clone(),
                                slot,
                            },
                            List::new(),
                            ty,
                        )),
                    );
            }
            let output = declaration
                .return_type
                .as_ref()
                .map(|ty| self.declared_type(ty))
                .transpose()?;
            self.check_fixed_scalar_declaration(declaration, &params, output.as_ref())?;
            Ok((params, output))
        })();
        self.source_type_registration.term_parameters = prior;
        result
    }

    fn stable_index(&self, term: Type, span: Span) -> Result<Type> {
        let mut sort = term.type_of();
        for _ in 0..64 {
            match self.place_reference_head(&sort, span)? {
                Type::Reference { mutable: true, .. }
                | Type::CheckedReference { mutable: true, .. } => {
                    return Err(invalid(span, "a mutable reference cannot index a type"));
                }
                Type::UnsafeReference { .. } => {
                    return Err(invalid(span, "an unchecked reference cannot index a type"));
                }
                Type::Reference { inner, .. } | Type::CheckedReference { inner, .. } => {
                    sort = *inner
                }
                _ => return Ok(term),
            }
        }
        Err(invalid(
            span,
            "dependent index exceeds the reference nesting limit",
        ))
    }

    fn index_slot(&self, name: &str) -> Option<&Option<Type>> {
        self.source_type_registration
            .term_parameters
            .as_ref()?
            .get(&Text::from(name))
    }

    pub(super) fn index_binding(&self, name: &str) -> Option<Type> {
        self.index_slot(name)?.clone()
    }

    /// A first-class field or closure can refer to its caller's own formal
    /// input. Only a free input from some other declaration needs opening.
    pub(super) fn has_unbound_callable_input(&self, callable: &Type) -> bool {
        if !callable.contains_term_parameter() { return false; }
        let body = &self.source_type_registration.body_terms;
        let active: List<_> = self.ctx.env.visible_names().into_iter()
            .filter_map(|name| self.ctx.env.visible_flow_id(&name))
            .filter_map(|id| body.get(&id))
            .collect();
        callable.contains_type(|part| {
            let Type::Neutral(term) = part else { return false };
            if !matches!(term.head, NeutralHead::Parameter { .. }) { return false; }
            !active.iter().any(|bound| {
                matches!(*bound, Type::Neutral(actual) if actual.head == term.head
                    && self.types_equivalent(&actual.sort, &term.sort))
            })
        })
    }

    pub(super) fn bind_body_term(&mut self, name: &Text, owner: &Text, slot: usize, sort: Type) {
        if let Some(id) = self.ctx.env.flow_binding(name) {
            self.source_type_registration.body_terms.insert(
                id,
                neutral(
                    NeutralHead::Parameter {
                        owner: owner.clone(),
                        slot,
                    },
                    List::new(),
                    sort,
                ),
            );
        }
    }

    /// Substitute only this declaration's formal positions. Inputs inserted
    /// by a generic instantiation belong to the caller and keep their scope.
    pub(super) fn apply_term_inputs(
        &mut self,
        ty: &Type,
        owner: &Text,
        receiver: Option<&Expr>,
        args: &[Expr],
        span: Span,
    ) -> Result<Type> {
        let mut actuals = Map::new();
        instantiate_term_slots(ty, owner, |slot| {
            if let Some(actual) = actuals.get(&slot) {
                return Ok(Type::clone(actual));
            }
            let expression = match receiver {
                Some(object) if slot == 0 => Some(object),
                Some(_) => args.get(slot - 1),
                None => args.get(slot),
            }
            .ok_or_else(|| invalid(span, "dependent method refers to an unavailable argument"))?;
            let actual = self.index_expression(expression)?;
            actuals.insert(slot, actual.clone());
            Ok(actual)
        })
    }

    /// A term binder used as a type family is the same pure application
    /// as in an index expression. Keep the head and every argument rigid
    /// until the enclosing callable is opened with its actual arguments.
    pub(super) fn dependent_family_application(
        &mut self,
        carrier: &verum_ast::Type,
        args: &[Expr],
        span: Span,
    ) -> Result<Option<Type>> {
        let base = match &carrier.kind {
            TypeKind::Generic { base, .. } => base.as_ref(),
            _ => carrier,
        };
        let TypeKind::Path(path) = &base.kind else { return Ok(None) };
        let Some(name) = path.as_ident() else { return Ok(None) };
        if self.index_slot(name.as_str()).is_none()
            && !(self.source_type_registration.term_parameters.is_none()
                && self.ctx.env.flow_binding(&name.name).is_some())
        {
            return Ok(None);
        }
        if matches!(carrier.kind, TypeKind::Generic { .. }) {
            return Err(invalid(span, "a bound type family expects value arguments"));
        }
        let function = self.index_leaf(&Expr::path(path.clone()))?;
        let actuals = args
            .iter()
            .map(|arg| self.index_expression(arg))
            .collect::<Result<List<_>>>()?;
        let term = self.indexed_callable_application(function, &actuals, args, span)?;
        if !matches!(term.type_of(), Type::Universe { .. }) {
            return Err(invalid(span, format!("indexed callable `{name}` does not return a type")));
        }
        Ok(Some(term))
    }

    pub(super) fn dependent_method_application(
        &mut self,
        carrier: &verum_ast::Type,
        args: &[Expr],
        span: Span,
    ) -> Result<Option<Type>> {
        if let TypeKind::Qualified {
            self_ty,
            trait_ref,
            assoc_name,
        } = &carrier.kind
        {
            if !trait_ref.segments.is_empty() {
                return Err(invalid(
                    span,
                    "qualified value application needs a selected method and its term indices",
                ));
            }
            let subject = self.declared_type(self_ty)?;
            let term = self.project_index_method(&subject, None, assoc_name, args, span)?;
            return type_valued_method(term, assoc_name, span).map(Some);
        }
        let (root, member) = match &carrier.kind {
            TypeKind::Path(path) => match path.segments.as_slice() {
                [root, PathSegment::Name(member)] => (root, member),
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
        let name = match root {
            PathSegment::SelfValue => "self",
            PathSegment::Name(name) => name.as_str(),
            _ => return Ok(None),
        };
        let result = if let Some(ty) = self.lookup_decl_param(name).cloned()
            && self.index_slot(name).is_none()
        {
            self.project_index_method(&ty, None, member, args, span)?
        } else if matches!(root, PathSegment::SelfValue)
            || self.index_slot(name).is_some()
            || self.source_type_registration.term_parameters.is_none()
                && self.ctx.env.lookup(name).is_some()
        {
            let root = Expr::path(verum_ast::Path::new(
                List::from_single(root.clone()),
                carrier.span,
            ));
            let receiver = self.index_expression(&root)?;
            self.project_index_method(&receiver.type_of(), Some(receiver), member, args, span)?
        } else if member.as_str().starts_with(char::is_lowercase) {
            return Err(invalid(
                span,
                format!("no declared stable receiver for indexed method `{name}.{member}`"),
            ));
        } else {
            return Ok(None);
        };
        type_valued_method(result, member, span).map(Some)
    }

    fn index_method(
        &self,
        subject: &Type,
        member: &Ident,
        span: Span,
    ) -> Result<AppliedProtocolMethod> {
        let mut candidates = List::new();
        for clause in self.caller_protocol_premises() {
            if !self.types_equivalent(&clause.ty, subject) {
                continue;
            }
            for bound in clause.bounds.iter().filter(|bound| !bound.is_negative) {
                let owner = self.path_to_string(&bound.protocol);
                if let Some(header) = self.source_type_registration.headers.last()
                    && owner == header.identity
                {
                    if let Some(method) = header.methods.get(&member.name) {
                        let method = method
                            .apply_owner(&bound.args, subject)
                            .map_err(|message| invalid(span, message))?;
                        candidates.push(AppliedProtocolMethod {
                            owner,
                            arguments: bound.args.clone(),
                            method,
                        });
                    }
                    continue;
                }
                candidates.extend(self.applied_protocol_methods_in_hierarchy(
                    &owner,
                    &bound.args,
                    ProtocolMethodReceiver::Call(subject),
                    &member.name,
                    span,
                )?);
            }
        }
        let Some(selected) = candidates.pop() else {
            return Err(invalid(
                span,
                format!("no declared method `{member}` on indexed receiver `{subject}`"),
            ));
        };
        if candidates.iter().any(|other| {
            other.owner != selected.owner
                || other.arguments.len() != selected.arguments.len()
                || other
                    .arguments
                    .iter()
                    .zip(&selected.arguments)
                    .any(|(a, b)| !self.types_equivalent(a, b))
        }) {
            return Err(invalid(
                span,
                format!("ambiguous method `{member}` on indexed receiver `{subject}`"),
            ));
        }
        Ok(selected)
    }

    fn project_index_method(
        &mut self,
        subject: &Type,
        value: Option<Type>,
        member: &Ident,
        args: &[Expr],
        span: Span,
    ) -> Result<Type> {
        let actuals = args
            .iter()
            .map(|arg| self.index_expression(arg))
            .collect::<Result<List<_>>>()?;
        self.index_call(subject, value, member, args, &actuals, span)
    }

    fn index_call(
        &mut self,
        subject: &Type,
        value: Option<Type>,
        member: &Ident,
        args: &[Expr],
        actuals: &[Type],
        span: Span,
    ) -> Result<Type> {
        let subject = self.unwrap_references(subject);
        let selected = self.index_method(&subject, member, span)?;
        let expected = if value.is_some() {
            ReceiverKind::SelfRef
        } else {
            ReceiverKind::None
        };
        if selected.method.receiver_kind() != Some(expected) {
            return Err(invalid(
                span,
                format!("indexed method `{member}` requires its declared receiver"),
            ));
        }
        let signature;
        let declared = if let Some(owner) = selected
            .method
            .scope
            .as_ref()
            .and_then(|s| s.term_owner.as_ref())
        {
            signature = instantiate_term_slots(&selected.method.ty, owner, |slot| {
                match value.as_ref() {
                    Some(object) if slot == 0 => Some(object),
                    Some(_) => actuals.get(slot - 1),
                    None => actuals.get(slot),
                }
                .cloned()
                .ok_or_else(|| {
                    invalid(
                        span,
                        "dependent method has no value at this argument position",
                    )
                })
            })?;
            &signature
        } else {
            &selected.method.ty
        };
        let Type::Function {
            params,
            return_type,
            contexts,
            property_requirement,
            properties,
            ..
        } = declared
        else {
            return Err(invalid(span, "indexed method has no callable signature"));
        };
        let pure = PropertyRequirement::declared_function(true, false);
        if contexts.is_some() || !pure.satisfied_by(property_requirement, properties.as_ref()) {
            return Err(invalid(
                span,
                format!("type index requires a pure method `{member}`"),
            ));
        }
        if !selected.method.type_param_names.is_empty()
            || selected.method.scope.as_ref().is_some_and(|scope| {
                scope.requires_unsafe
                    || scope.is_variadic
                    || !scope.where_clauses.is_empty()
                    || !scope.type_equalities.is_empty()
            })
        {
            return Err(invalid(
                span,
                "indexed method requires uninstantiated declaration obligations",
            ));
        }
        if args.len() != params.len() {
            return Err(self.arity_error(member.name.clone(), params.len(), args.len(), span));
        }
        let mut operands = List::from_single(subject);
        operands.extend(selected.arguments);
        operands.extend(value);
        for ((arg, actual), expected) in args.iter().zip(actuals).zip(params) {
            if !self.accepts_index_argument(actual, expected, arg.span)? {
                return Err(invalid(
                    arg.span,
                    format!(
                        "index of `{member}` expects `{expected}`, found `{}`",
                        actual.type_of()
                    ),
                ));
            }
            operands.push(actual.clone());
        }
        Ok(neutral(
            NeutralHead::Method {
                protocol: selected.owner,
                method: member.name.clone(),
            },
            operands,
            return_type.as_ref().clone(),
        ))
    }

    fn indexed_callable_application(
        &self, function: Type, actuals: &[Type], args: &[Expr], span: Span,
    ) -> Result<Type> {
        // Aliases describe the callable contract. Its index identity still
        // belongs to the selected value, even for two inputs of one alias.
        let mut signature = self.unifier.normalize_aliases(&function.type_of());
        Self::open_callable_parameters(&mut signature, |slot, _| {
            actuals.get(slot).cloned().ok_or_else(|| invalid(span, "missing argument to dependent callable"))
        })?;
        let Type::Function { params, return_type, contexts, properties, property_requirement, .. } = signature else {
            return Err(invalid(span, "a type index requires a checked function value"));
        };
        if contexts.is_some() || !PropertyRequirement::declared_function(true, false)
            .satisfied_by(&property_requirement, properties.as_ref())
        {
            return Err(invalid(span, "a function applied in a type index must have a context-free pure contract"));
        }
        if params.len() != actuals.len() {
            return Err(invalid(span, format!("indexed callable expects {} inputs, found {}", params.len(), actuals.len())));
        }
        let mut operands = List::from_single(function);
        for ((actual, param), expr) in actuals.iter().zip(&params).zip(args) {
            if !self.accepts_index_argument(actual, param, expr.span)? {
                return Err(invalid(expr.span, format!("indexed callable expects `{param}`, found `{}`", actual.type_of())));
            }
            operands.push(actual.clone());
        }
        Ok(neutral(NeutralHead::PureApplication, operands, *return_type))
    }

    fn qualified_index_source(
        &mut self,
        receiver: &Expr,
        member: &Ident,
        span: Span,
    ) -> Result<Option<(Text, FunctionDecl)>> {
        let mut root = receiver;
        let mut suffix = List::new();
        while let ExprKind::Field { expr, field } = &root.kind {
            if suffix.len() == 32 {
                return Err(invalid(span, "indexed namespace nesting limit exceeded"));
            }
            suffix.push(field.as_str());
            root = expr;
        }
        let ExprKind::Path(path) = &root.kind else { return Ok(None) };
        let Some(first) = path.segments.first() else { return Ok(None) };
        let (mut namespace, used): (Text, usize) = match first {
            PathSegment::Name(name) => {
                if self.index_slot(name.as_str()).is_some()
                    || self.lookup_decl_param(name.as_str()).is_some()
                    || self.ctx.env.lookup(name.as_str()).is_some()
                {
                    return Ok(None);
                }
                (self.module_aliases.get(&name.name).unwrap_or(&name.name).clone(), 1)
            }
            PathSegment::Cog => {
                let Some(unit) = self.current_module_path.as_str().split('.').next()
                    .filter(|name| !name.is_empty()) else { return Ok(None) };
                (unit.into(), 1)
            }
            PathSegment::Super => {
                let Some(parent) = self.compute_parent_module_path(&self.current_module_path, &path.segments)
                    else { return Ok(None) };
                (parent.into(), path.segments.iter().take_while(|part| matches!(part, PathSegment::Super)).count())
            }
            _ => return Ok(None),
        };
        for segment in path.segments.iter().skip(used) {
            let PathSegment::Name(name) = segment else { return Ok(None) };
            namespace.push_str(".");
            namespace.push_str(name.as_str());
        }
        for name in suffix.into_iter().rev() {
            namespace.push_str(".");
            namespace.push_str(name);
        }
        let Some(module) =
            self.get_module_with_path_aliases(&namespace, &self.module_registry.read())
        else {
            return Ok(None);
        };
        let key: Text = format!("{}.{}", module.path, member).into();
        if self.source_type_registration.index_declarations.len() >= 16
            || self
                .source_type_registration
                .index_declarations
                .contains(&key)
        {
            return Err(invalid(
                span,
                "cyclic or over-nested indexed function signature",
            ));
        }
        self.source_type_registration.index_declarations.push(key);
        let selected = self.source_qualified_callable(module, member.name.clone());
        self.source_type_registration.index_declarations.pop();
        let Some((scheme, _)) = selected else {
            return Err(invalid(span, "unavailable indexed module function"));
        };
        self.check_value_declaration_visibility(&scheme, span)?;
        let Some((owner, source)) = scheme.callable_source else {
            return Err(invalid(span, "missing indexed module function declaration"));
        };
        if source.is_method()
            || scheme.declared_inherent
            || scheme.protocol_implementation.is_some()
        {
            return Err(invalid(
                span,
                "indexed module function must be a free declaration",
            ));
        }
        let header = verum_ast::source_signature::capture_source_signature(&source, false)
            .map_err(|msg| invalid(span, msg))?;
        Ok(Some((owner, header)))
    }

    fn declared_index_application(
        &mut self,
        source: &(Text, FunctionDecl),
        type_args: &[verum_ast::GenericArg],
        actuals: &[Type],
        args: &[Expr],
        span: Span,
    ) -> Result<Type> {
        let (module, declaration) = source;
        if !declaration.is_pure
            || declaration.is_async
            || declaration.is_unsafe
            || declaration.is_generator
            || declaration.is_variadic
            || declaration.extern_abi.is_some()
            || !declaration.contexts.is_empty()
        {
            return Err(invalid(
                span,
                "a declared function in a type index must be synchronous, safe and context-free pure",
            ));
        }
        let key = Self::term_owner_in(module, declaration);
        if self.source_type_registration.index_declarations.len() >= 16
            || self
                .source_type_registration
                .index_declarations
                .contains(&key)
        {
            return Err(invalid(
                span,
                "cyclic or over-nested indexed function signature",
            ));
        }
        self.source_type_registration
            .index_declarations
            .push(key.clone());
        let scheme = self.scheme_from_source_function(declaration, module.as_str());
        self.source_type_registration.index_declarations.pop();
        let scheme = scheme?;
        let instance = scheme
            .try_instantiate()
            .map_err(|message| invalid(span, message))?;
        if !instance.value_parameters.is_empty() || !scheme.universe_params.is_empty() {
            return Err(invalid(
                span,
                "indexed function needs explicit value or universe arguments",
            ));
        }
        let signature = instantiate_term_slots(&instance.ty, &key, |slot| {
            actuals
                .get(slot)
                .cloned()
                .ok_or_else(|| invalid(span, "missing argument to a declared indexed function"))
        })?;
        let Type::Function { params, .. } = &signature else {
            return Err(invalid(
                span,
                "index declaration does not have a function signature",
            ));
        };
        if params.len() != actuals.len()
            || (!type_args.is_empty() && type_args.len() != instance.fresh_vars.len())
        {
            return Err(invalid(
                span,
                "wrong number of type or value arguments in indexed function",
            ));
        }
        let mut explicit = List::new();
        for arg in type_args {
            let verum_ast::GenericArg::Type(ty) = arg else {
                return Err(invalid(
                    span,
                    "expected a type argument in indexed function",
                ));
            };
            explicit.push(self.declared_type(ty)?);
        }
        let saved = self.unifier.save_substitution();
        let specialized = self.with_value_obligation_scope(true, |checker| {
            checker.retain_value_instance_obligations(&instance, span)?;
            for (&variable, ty) in instance.fresh_vars.iter().zip(&explicit) {
                checker.unifier.unify(&Type::Var(variable), ty, span)?;
            }
            for (domain, actual) in params.iter().zip(actuals) {
                if matches!(actual, Type::Neutral(term) if term.head == NeutralHead::TupleValue)
                    && let Type::Tuple(parts) = domain && parts.iter().any(Self::tuple_domain_has_inputs)
                {
                    let domain = checker.unifier.try_apply(domain, span)?;
                    if !checker.accepts_index_argument(actual, &domain, span)? {
                        return Err(invalid(span, "tuple argument does not inhabit the declared dependent domain"));
                    }
                } else {
                    checker.unifier.unify(domain, &actual.type_of(), span)?;
                }
            }
            let mut types = List::new();
            for &variable in &instance.fresh_vars {
                let argument = checker.unifier.try_apply(&Type::Var(variable), span)?;
                if argument == Type::Var(variable) {
                    return Err(invalid(
                        span,
                        "undetermined type argument of indexed function",
                    ));
                }
                types.push(argument);
            }
            Ok((types, checker.unifier.try_apply(&signature, span)?))
        });
        self.unifier.restore_substitution(saved);
        let (types, signature) = specialized?;
        let operator = neutral(
            NeutralHead::DeclaredFunction {
                module: module.clone(),
                name: declaration.name.name.clone(),
            },
            types,
            signature,
        );
        self.indexed_callable_application(operator, actuals, args, span)
    }

    pub(super) fn index_expression(&mut self, expr: &Expr) -> Result<Type> {
        enum Step<'a> {
            Read(&'a Expr, usize),
            TupleMember(usize, Span),
            Tuple(usize),
            Call(&'a [Expr], Span),
            Declared(Box<(Text, FunctionDecl)>, &'a [verum_ast::GenericArg], &'a [Expr], Span),
            Apply(Option<Type>, &'a Ident, &'a [Expr], Span),
        }
        let mut work = vec![Step::Read(expr, 0)];
        let mut values = Vec::new();
        while let Some(step) = work.pop() {
            match step {
                Step::TupleMember(slot, span) => {
                    let receiver = values.pop().ok_or_else(|| invalid(span, "missing indexed tuple receiver"))?;
                    values.push(self.tuple_index_term(receiver, slot, span)?);
                }
                Step::Tuple(arity) => {
                    let operands = values.split_off(values.len() - arity);
                    let sort = Type::tuple(operands.iter().map(Type::type_of).collect());
                    values.push(neutral(NeutralHead::TupleValue, operands.into_iter().collect(), sort));
                }
                Step::Declared(source, type_args, args, span) => {
                    let actuals = values.split_off(values.len() - args.len());
                    values.push(self.declared_index_application(
                        &source, type_args, &actuals, args, span,
                    )?);
                }
                Step::Call(args, span) => {
                    let actuals = values.split_off(values.len() - args.len());
                    let function = values.pop().ok_or_else(|| invalid(span, "missing indexed callable"))?;
                    values.push(self.indexed_callable_application(function, &actuals, args, span)?);
                }
                Step::Apply(subject, method, args, span) => {
                    let actuals = values.split_off(values.len() - args.len());
                    let value = if subject.is_none() {
                        values.pop()
                    } else {
                        None
                    };
                    let subject = subject
                        .or_else(|| value.as_ref().map(Type::type_of))
                        .ok_or_else(|| invalid(span, "missing indexed receiver"))?;
                    values.push(self.index_call(&subject, value, method, args, &actuals, span)?);
                }
                Step::Read(expr, depth) => {
                    if depth >= 32 {
                        return Err(invalid(
                            expr.span,
                            "dependent method index nesting limit exceeded",
                        ));
                    }
                    match &expr.kind {
                        ExprKind::Paren(inner) => work.push(Step::Read(inner, depth + 1)),
                        ExprKind::TupleIndex { expr: receiver, index } => {
                            work.push(Step::TupleMember(*index as usize, expr.span));
                            work.push(Step::Read(receiver, depth + 1));
                        }
                        ExprKind::Tuple(parts) => {
                            work.push(Step::Tuple(parts.len()));
                            work.extend(parts.iter().rev().map(|part| Step::Read(part, depth + 1)));
                        }
                        ExprKind::Call { func, args, type_args } => {
                            if let ExprKind::Path(path) = &func.kind
                                && let Some(name) = path.as_ident()
                                && self.index_slot(name.as_str()).is_none()
                                && let Some(source) = self.declared_index_source(&name.name, func.span)?
                            {
                                work.push(Step::Declared(Box::new(source), type_args, args, expr.span));
                                work.extend(args.iter().rev().map(|arg| Step::Read(arg, depth + 1)));
                                continue;
                            }
                            if !type_args.is_empty() {
                                return Err(invalid(expr.span, "an indexed call requires a fully instantiated function value"));
                            }
                            work.push(Step::Call(args, expr.span));
                            work.extend(args.iter().rev().map(|arg| Step::Read(arg, depth + 1)));
                            work.push(Step::Read(func, depth + 1));
                        }
                        ExprKind::MethodCall {
                            receiver,
                            method,
                            type_args,
                            args,
                        } => {
                            if let Some(source) = self.qualified_index_source(receiver, method, expr.span)? {
                                work.push(Step::Declared(Box::new(source), type_args, args, expr.span));
                                work.extend(args.iter().rev().map(|arg| Step::Read(arg, depth + 1)));
                                continue;
                            }
                            if !type_args.is_empty() {
                                return Err(invalid(expr.span, "an indexed method requires fully instantiated arguments"));
                            }
                            let subject = if let ExprKind::Path(path) = &receiver.kind
                                && let Some(name) = path.as_ident()
                                && self.index_slot(name.as_str()).is_none()
                            {
                                self.lookup_decl_param(name.as_str()).cloned()
                            } else {
                                None
                            };
                            let instance = subject.is_none();
                            work.push(Step::Apply(subject, method, args, expr.span));
                            work.extend(args.iter().rev().map(|arg| Step::Read(arg, depth + 1)));
                            if instance {
                                work.push(Step::Read(receiver, depth + 1))
                            }
                        }
                        _ => values.push(self.index_leaf(expr)?),
                    }
                }
            }
        }
        values
            .pop()
            .ok_or_else(|| invalid(expr.span, "missing value index"))
    }

    fn index_leaf(&mut self, expr: &Expr) -> Result<Type> {
        match &expr.kind {
            ExprKind::Path(path) if path.segments.len() == 1 => {
                let name = path.as_ident().map(|id| id.as_str()).unwrap_or("self");
                if let Some(binding) = self.index_slot(name) {
                    let term = binding.as_ref().ok_or_else(|| {
                        invalid(expr.span, "dependent index requires an immutable value parameter")
                    })?;
                    return self.stable_index(term.clone(), expr.span);
                }
                if let Some(ty) = self.lookup_decl_param(name)
                    && (self.ctx.env.lookup(name).is_none() || self.ctx.env.is_type_parameter_mirror(name))
                {
                    return Ok(ty.clone());
                }
                if self.source_type_registration.term_parameters.is_none() {
                    if let Some(id) = self.ctx.env.flow_binding(&Text::from(name))
                        && let Some(term) = self.source_type_registration.body_terms.get(&id)
                    {
                        return self.stable_index(term.clone(), expr.span);
                    }
                    if let Some(scheme) = self.ctx.env.lookup(name).cloned() {
                        let is_ref = matches!(
                            self.place_reference_head(&scheme.ty, expr.span)?,
                            Type::Reference { .. }
                        );
                        let place = self
                            .ctx
                            .env
                            .project_record_source(name, is_ref, expr.span)
                            .ok_or_else(|| {
                                invalid(
                                    expr.span,
                                    "dependent index requires an immutable source binding",
                                )
                            })?;
                        return self.stable_index(
                            neutral(NeutralHead::Place(place), List::new(), scheme.ty),
                            expr.span,
                        );
                    }
                }
                Err(invalid(
                    expr.span,
                    format!("unbound or unstable method index `{name}`"),
                ))
            }
            ExprKind::Literal(_) => {
                let constant = self
                    .source_argument_value(expr)
                    .map_err(|_| invalid(expr.span, "value index has no checked constant"))?;
                let sort = self.synth_expr(expr)?.ty;
                Ok(neutral(
                    NeutralHead::Constant(crate::ty::IndexConstant(constant)),
                    List::new(),
                    sort,
                ))
            }
            _ => Err(invalid(
                expr.span,
                "value index needs a stable, declared term",
            )),
        }
    }
}
