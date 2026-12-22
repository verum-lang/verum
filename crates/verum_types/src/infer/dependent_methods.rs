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
    Expr, ExprKind, FunctionDecl, Ident, Span, TypeKind,
    decl::FunctionParamKind,
    method_dispatch::ReceiverKind,
    pattern::PatternKind,
    ty::{GenericArg, GenericParamKind, PathSegment, TypeBound, TypeBoundKind, WherePredicateKind},
};
use verum_common::{List, Map, Set, Text};

const MAX_INDEX_DECLARATION_DEPTH: usize = 16;
const MAX_INDEX_EXPRESSION_DEPTH: usize = 32;

fn is_valid_indexed_declaration(declaration: &FunctionDecl) -> bool {
    declaration.is_pure
        && !declaration.is_async
        && !declaration.is_unsafe
        && !declaration.is_generator
        && !declaration.is_variadic
        && declaration.extern_abi.is_none()
        && declaration.contexts.is_empty()
}

fn dependent_app_scans_value_args(
    carrier: &verum_ast::Type,
    value_scope: &[Text],
    type_scope: &[Text],
) -> bool {
    let mut current = carrier;
    while let TypeKind::Generic { base, .. } = &current.kind {
        current = base;
    }
    match &current.kind {
        TypeKind::Qualified { trait_ref, .. } => trait_ref.segments.is_empty(),
        TypeKind::Path(path) => match path.segments.as_slice() {
            [PathSegment::SelfValue, PathSegment::Name(_)] => true,
            [PathSegment::Name(head), PathSegment::Name(_)] => {
                type_scope.iter().any(|t| t == &head.name)
                    || value_scope.iter().any(|v| v == &head.name)
            }
            [PathSegment::Name(head)] => {
                value_scope.iter().any(|v| v == &head.name) || head.name.as_str() == "@builtin_glue"
            }
            _ => false,
        },
        _ => false,
    }
}

struct IndexedDeclarationNode {
    key: Text,
    module: Text,
    declaration: FunctionDecl,
    children: List<Text>,
    max_depth: usize,
    ancestor_path: List<Text>,
}

struct DiscoveryFrame {
    key: Text,
    module: Text,
    declaration: FunctionDecl,
    deps: List<(Text, Text, FunctionDecl, Span)>,
    next_dep: usize,
    max_child_depth: usize,
    child_keys: List<Text>,
}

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
        let lexical = std::mem::take(&mut self.source_type_registration.lexical_telescope);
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
        self.source_type_registration.lexical_telescope = lexical;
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

    /// Only a checked, pure closure with a single type literal as its
    /// entire body computes definitionally. Never execute arbitrary source
    /// during type checking, even if its result happens to be a universe.
    pub(super) fn constant_family_body(&mut self, value: &Expr, signature: &Type) -> Option<Type> {
        let ExprKind::Closure { body, params, async_: false, .. } = &value.kind else { return None };
        let Type::Function { return_type, property_requirement, properties, contexts: None, .. } = signature
            else { return None };
        if !matches!(return_type.as_ref(), Type::Universe { .. })
            || !PropertyRequirement::declared_function(true, false)
                .satisfied_by(property_requirement, properties.as_ref())
        {
            return None;
        }
        let mut term = body.as_ref();
        loop {
            match &term.kind {
                ExprKind::Block(block) if block.stmts.is_empty() => term = block.expr.as_deref()?,
                ExprKind::Paren(inner) => term = inner,
                _ => break,
            }
        }
        let ExprKind::Path(path) = &term.kind else { return None };
        let ident = path.as_ident()?;
        if !params.iter().all(|param| matches!(&param.pattern.kind,
            PatternKind::Ident { name, .. } if name.name != ident.name))
        {
            return None;
        }
        self.carrier_value(term, return_type).ok()
    }

    pub(super) fn reduce_local_families(&self, result: &Type) -> Result<Option<Type>> {
        let definitions = &self.source_type_registration.constant_families;
        if definitions.is_empty() || !result.contains_value_projection() {
            return Ok(None);
        }
        let mut reduced = result.clone();
        let mut changed = false;
        reduced.try_replace_types(|node| -> Result<Option<Type>> {
            if let Type::Neutral(term) = node
                && term.head == NeutralHead::PureApplication
                && matches!(term.sort, Type::Universe { .. })
                && let Some(Type::Neutral(source)) = term.operands.first()
                && let NeutralHead::Place(place) = &source.head
                && place.fields.is_empty()
            {
                if let Some(carrier) = definitions.get(&place.binding) {
                    changed = true;
                    return Ok(Some(carrier.clone()));
                }
            }
            Ok(None)
        })?;
        Ok(changed.then_some(reduced))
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
            && !((self.source_type_registration.term_parameters.is_none()
                || self.source_type_registration.lexical_telescope)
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
        self.qualified_index_source_with_locals(receiver, member, span, |this, name| {
            this.index_slot(name).is_some()
                || this.lookup_decl_param(name).is_some()
                || this.ctx.env.lookup(name).is_some()
        })
    }

    fn qualified_index_source_with_locals(
        &mut self,
        receiver: &Expr,
        member: &Ident,
        span: Span,
        is_local_binding: impl Fn(&Self, &str) -> bool,
    ) -> Result<Option<(Text, FunctionDecl)>> {
        let mut root = receiver;
        let mut suffix = List::new();
        while let ExprKind::Field { expr, field } = &root.kind {
            if suffix.len() == MAX_INDEX_EXPRESSION_DEPTH {
                return Err(invalid(span, "indexed namespace nesting limit exceeded"));
            }
            suffix.push(field.as_str());
            root = expr;
        }
        let ExprKind::Path(path) = &root.kind else { return Ok(None) };
        let Some(first) = path.segments.first() else { return Ok(None) };
        let (mut namespace, used): (Text, usize) = match first {
            PathSegment::Name(name) => {
                if is_local_binding(self, name.as_str()) {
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
        let Some(module) = self.registered_module_with_path_aliases(&namespace) else {
            return Ok(None);
        };
        self.source_qualified_function_header(module, member, span).map(Some)
    }

    fn indexed_declaration_scheme(
        &mut self,
        module: &Text,
        declaration: &FunctionDecl,
        key: &Text,
        span: Span,
    ) -> Result<crate::context::TypeScheme> {
        let active_len = self.source_type_registration.index_declarations.len();
        if active_len >= MAX_INDEX_DECLARATION_DEPTH
            || self
                .source_type_registration
                .index_declarations
                .contains(key)
        {
            return Err(invalid(
                span,
                "cyclic or over-nested indexed function signature",
            ));
        }
        if let Some(cache) = &self.source_type_registration.prepared_index_schemes
            && let Some((scheme, max_depth)) = cache.get(key)
        {
            if active_len + *max_depth >= MAX_INDEX_DECLARATION_DEPTH {
                return Err(invalid(
                    span,
                    "cyclic or over-nested indexed function signature",
                ));
            }
            return Ok(scheme.clone());
        }
        self.prepare_indexed_declaration_scheme(module, declaration, key, span)
    }

    fn prepare_indexed_declaration_scheme(
        &mut self,
        module: &Text,
        declaration: &FunctionDecl,
        key: &Text,
        span: Span,
    ) -> Result<crate::context::TypeScheme> {
        let plan = self.discover_indexed_declaration_order(module, declaration, key, span)?;
        let owned_cache = self
            .source_type_registration
            .prepared_index_schemes
            .is_none();
        if owned_cache {
            self.source_type_registration.prepared_index_schemes = Some(Map::new());
        }
        let saved_active = self.source_type_registration.index_declarations.clone();
        let mut outcome: Result<Option<crate::context::TypeScheme>> = Ok(None);
        for node in &plan {
            self.source_type_registration.index_declarations = node.ancestor_path.clone();
            match self.scheme_from_source_function(&node.declaration, node.module.as_str()) {
                Ok(scheme) => {
                    if let Some(cache) =
                        self.source_type_registration.prepared_index_schemes.as_mut()
                    {
                        cache.insert(node.key.clone(), (scheme.clone(), node.max_depth));
                    }
                    if &node.key == key {
                        outcome = Ok(Some(scheme));
                    }
                }
                Err(error) => {
                    outcome = Err(error);
                    break;
                }
            }
        }
        self.source_type_registration.index_declarations = saved_active;
        if owned_cache {
            self.source_type_registration.prepared_index_schemes = None;
        }
        match outcome? {
            Some(scheme) => Ok(scheme),
            None => Err(invalid(
                span,
                "missing prepared indexed function signature",
            )),
        }
    }

    fn discover_indexed_declaration_order(
        &mut self,
        root_module: &Text,
        root_decl: &FunctionDecl,
        root_key: &Text,
        span: Span,
    ) -> Result<Vec<IndexedDeclarationNode>> {
        let base_active = self.source_type_registration.index_declarations.clone();
        if base_active.len() >= MAX_INDEX_DECLARATION_DEPTH || base_active.contains(root_key) {
            return Err(invalid(
                span,
                "cyclic or over-nested indexed function signature",
            ));
        }

        let mut active = base_active.clone();
        active.push(root_key.clone());

        let mut completed_depth: Map<Text, usize> = Map::new();
        if let Some(cache) = &self.source_type_registration.prepared_index_schemes {
            for (cached_key, (_, depth)) in cache.iter() {
                completed_depth.insert(cached_key.clone(), *depth);
            }
        }

        let root_deps = self.collect_indexed_declaration_deps(root_module, root_decl);
        let mut stack = vec![DiscoveryFrame {
            key: root_key.clone(),
            module: root_module.clone(),
            declaration: root_decl.clone(),
            deps: root_deps,
            next_dep: 0,
            max_child_depth: 0,
            child_keys: List::new(),
        }];
        let mut plan: Vec<IndexedDeclarationNode> = Vec::new();

        while let Some(frame) = stack.last_mut() {
            self.check_analysis_control()?;
            if frame.next_dep < frame.deps.len() {
                let (dep_key, dep_module, dep_decl, dep_span) = frame.deps[frame.next_dep].clone();
                frame.next_dep += 1;

                if active.contains(&dep_key) {
                    return Err(invalid(
                        dep_span,
                        "cyclic or over-nested indexed function signature",
                    ));
                }
                if let Some(&child_depth) = completed_depth.get(&dep_key) {
                    if active.len() + child_depth >= MAX_INDEX_DECLARATION_DEPTH {
                        return Err(invalid(
                            dep_span,
                            "cyclic or over-nested indexed function signature",
                        ));
                    }
                    let needed = child_depth + 1;
                    if needed > frame.max_child_depth {
                        frame.max_child_depth = needed;
                    }
                    if !frame.child_keys.contains(&dep_key) {
                        frame.child_keys.push(dep_key);
                    }
                    continue;
                }
                if active.len() >= MAX_INDEX_DECLARATION_DEPTH {
                    return Err(invalid(
                        dep_span,
                        "cyclic or over-nested indexed function signature",
                    ));
                }
                if !frame.child_keys.contains(&dep_key) {
                    frame.child_keys.push(dep_key.clone());
                }
                active.push(dep_key.clone());
                let child_deps = self.collect_indexed_declaration_deps(&dep_module, &dep_decl);
                stack.push(DiscoveryFrame {
                    key: dep_key,
                    module: dep_module,
                    declaration: dep_decl,
                    deps: child_deps,
                    next_dep: 0,
                    max_child_depth: 0,
                    child_keys: List::new(),
                });
            } else {
                let Some(finished) = stack.pop() else {
                    break;
                };
                active.pop();
                let node_depth = finished.max_child_depth;
                completed_depth.insert(finished.key.clone(), node_depth);
                plan.push(IndexedDeclarationNode {
                    key: finished.key,
                    module: finished.module,
                    declaration: finished.declaration,
                    children: finished.child_keys,
                    max_depth: node_depth,
                    ancestor_path: List::new(),
                });
                if let Some(parent) = stack.last_mut() {
                    let needed = node_depth + 1;
                    if needed > parent.max_child_depth {
                        parent.max_child_depth = needed;
                    }
                }
            }
        }

        // Compute the deepest ancestor path for each planned node in reverse
        // post-order (topological order from root to leaves) so that any dynamic
        // cache miss during Phase 2 enforces exact global cycle and depth limits.
        let mut index_by_key: Map<Text, usize> = Map::new();
        for (idx, node) in plan.iter().enumerate() {
            index_by_key.insert(node.key.clone(), idx);
        }
        if let Some(&root_idx) = index_by_key.get(root_key) {
            let mut root_path = base_active;
            root_path.push(root_key.clone());
            plan[root_idx].ancestor_path = root_path;
        }
        for idx in (0..plan.len()).rev() {
            let parent_path = plan[idx].ancestor_path.clone();
            if parent_path.is_empty() {
                continue;
            }
            let children = plan[idx].children.clone();
            for child_key in &children {
                if let Some(&child_idx) = index_by_key.get(child_key) {
                    let mut candidate = parent_path.clone();
                    candidate.push(child_key.clone());
                    if candidate.len() > plan[child_idx].ancestor_path.len() {
                        plan[child_idx].ancestor_path = candidate;
                    }
                }
            }
        }

        Ok(plan)
    }

    fn collect_indexed_declaration_deps(
        &mut self,
        module: &Text,
        declaration: &FunctionDecl,
    ) -> List<(Text, Text, FunctionDecl, Span)> {
        enum ScanStep<'a> {
            Type(&'a verum_ast::Type),
            Bound(&'a TypeBound),
            Expr(&'a Expr, usize),
            BindValue(Text),
            RestoreValues(usize),
            BindType(Text),
            RestoreTypes(usize),
        }

        let prepared = self
            .source_type_registration
            .prepared_source
            .as_ref()
            .filter(|(path, ast)| {
                path == module
                    && path == &self.current_module_path
                    && ast.file_id == declaration.span.file_id
                    && !self
                        .source_type_registration
                        .local_declarations
                        .iter()
                        .any(|(path, _)| path == module)
            })
            .cloned();
        let entered = prepared.is_some();
        if let Some(snapshot) = prepared {
            self.source_type_registration
                .local_declarations
                .push(snapshot);
        }

        let deps = self.with_source_signature_scope(module.as_str(), |checker| {
            let mut value_scope: Vec<Text> = Vec::new();
            let mut type_scope: Vec<Text> = Vec::new();
            let mut work: Vec<ScanStep<'_>> = Vec::new();
            let mut found: List<(Text, Text, FunctionDecl, Span)> = List::new();
            let mut seen: Set<Text> = Set::new();

            // Seed generic parameter names into scope before scanning bounds,
            // where clauses, parameter types, and return type.
            for generic in &declaration.generics {
                match &generic.kind {
                    GenericParamKind::Type { name, .. }
                    | GenericParamKind::HigherKinded { name, .. }
                    | GenericParamKind::KindAnnotated { name, .. } => {
                        type_scope.push(name.name.clone());
                    }
                    GenericParamKind::Const { name, .. }
                    | GenericParamKind::Meta { name, .. } => {
                        value_scope.push(name.name.clone());
                    }
                    _ => {}
                }
            }

            // Push in reverse execution order (LIFO stack).
            for ctx_req in declaration.contexts.iter().rev() {
                for arg in ctx_req.args.iter().rev() {
                    work.push(ScanStep::Type(arg));
                }
            }
            if let Some(throws) = &declaration.throws_clause {
                for ty in throws.error_types.iter().rev() {
                    work.push(ScanStep::Type(ty));
                }
            }
            if let Some(where_clause) = &declaration.generic_where_clause {
                for pred in where_clause.predicates.iter().rev() {
                    if let WherePredicateKind::Type { ty, bounds } = &pred.kind {
                        for bound in bounds.iter().rev() {
                            work.push(ScanStep::Bound(bound));
                        }
                        work.push(ScanStep::Type(ty));
                    }
                }
            }
            if let Some(ret) = &declaration.return_type {
                work.push(ScanStep::Type(ret));
            }
            // Parameter telescope: each parameter's type is scanned before its
            // name enters value_scope for subsequent parameters & return_type.
            for param in declaration.params.iter().rev() {
                if let FunctionParamKind::Regular { pattern, ty, .. } = &param.kind {
                    if let PatternKind::Ident { name, .. } = &pattern.kind {
                        work.push(ScanStep::BindValue(name.name.clone()));
                    }
                    work.push(ScanStep::Type(ty));
                }
            }
            for generic in declaration.generics.iter().rev() {
                match &generic.kind {
                    GenericParamKind::Type {
                        bounds, default, ..
                    } => {
                        if let Some(def_ty) = default {
                            work.push(ScanStep::Type(def_ty));
                        }
                        for bound in bounds.iter().rev() {
                            work.push(ScanStep::Bound(bound));
                        }
                    }
                    GenericParamKind::HigherKinded { bounds, .. }
                    | GenericParamKind::KindAnnotated { bounds, .. } => {
                        for bound in bounds.iter().rev() {
                            work.push(ScanStep::Bound(bound));
                        }
                    }
                    GenericParamKind::Const { ty, .. } | GenericParamKind::Meta { ty, .. } => {
                        work.push(ScanStep::Type(ty));
                    }
                    _ => {}
                }
            }

            let mut record = |dep_module: Text, dep_decl: FunctionDecl, dep_span: Span| {
                if !is_valid_indexed_declaration(&dep_decl) {
                    return;
                }
                let dep_key = Self::term_owner_in(&dep_module, &dep_decl);
                if seen.insert(dep_key.clone()) {
                    found.push((dep_key, dep_module, dep_decl, dep_span));
                }
            };

            while let Some(step) = work.pop() {
                match step {
                    ScanStep::BindValue(name) => value_scope.push(name),
                    ScanStep::RestoreValues(len) => value_scope.truncate(len),
                    ScanStep::BindType(name) => type_scope.push(name),
                    ScanStep::RestoreTypes(len) => type_scope.truncate(len),
                    ScanStep::Bound(bound) => match &bound.kind {
                        TypeBoundKind::Equality(ty)
                        | TypeBoundKind::GenericProtocol(ty)
                        | TypeBoundKind::Callable(ty) => work.push(ScanStep::Type(ty)),
                        TypeBoundKind::AssociatedTypeBound { bounds, .. } => {
                            for inner in bounds.iter().rev() {
                                work.push(ScanStep::Bound(inner));
                            }
                        }
                        TypeBoundKind::AssociatedTypeEquality { eq_type, .. } => {
                            work.push(ScanStep::Type(eq_type));
                        }
                        TypeBoundKind::Protocol(_) | TypeBoundKind::NegativeProtocol(_) => {}
                    },
                    ScanStep::Type(ty) => match &ty.kind {
                        TypeKind::DependentApp {
                            carrier,
                            value_args,
                        } => {
                            if dependent_app_scans_value_args(carrier, &value_scope, &type_scope) {
                                for arg in value_args.iter().rev() {
                                    work.push(ScanStep::Expr(arg, 0));
                                }
                            }
                            work.push(ScanStep::Type(carrier));
                        }
                        TypeKind::PathType { carrier, .. } => {
                            work.push(ScanStep::Type(carrier));
                        }
                        TypeKind::Tuple(parts) => {
                            let saved = value_scope.len();
                            work.push(ScanStep::RestoreValues(saved));
                            for part in parts.iter().rev() {
                                if let TypeKind::CallableInput { name, domain } = &part.kind {
                                    work.push(ScanStep::BindValue(name.name.clone()));
                                    work.push(ScanStep::Type(domain));
                                } else {
                                    work.push(ScanStep::Type(part));
                                }
                            }
                        }
                        TypeKind::Function {
                            params,
                            return_type,
                            ..
                        } => {
                            let saved = value_scope.len();
                            work.push(ScanStep::RestoreValues(saved));
                            work.push(ScanStep::Type(return_type));
                            for param in params.iter().rev() {
                                if let TypeKind::CallableInput { name, domain } = &param.kind {
                                    work.push(ScanStep::BindValue(name.name.clone()));
                                    work.push(ScanStep::Type(domain));
                                } else {
                                    work.push(ScanStep::Type(param));
                                }
                            }
                        }
                        TypeKind::Rank2Function {
                            type_params,
                            params,
                            return_type,
                            where_clause,
                            ..
                        } => {
                            let saved_vals = value_scope.len();
                            let saved_types = type_scope.len();
                            work.push(ScanStep::RestoreValues(saved_vals));
                            work.push(ScanStep::RestoreTypes(saved_types));
                            if let Some(wc) = where_clause {
                                for pred in wc.predicates.iter().rev() {
                                    if let WherePredicateKind::Type { ty, bounds } = &pred.kind {
                                        for b in bounds.iter().rev() {
                                            work.push(ScanStep::Bound(b));
                                        }
                                        work.push(ScanStep::Type(ty));
                                    }
                                }
                            }
                            work.push(ScanStep::Type(return_type));
                            for param in params.iter().rev() {
                                if let TypeKind::CallableInput { name, domain } = &param.kind {
                                    work.push(ScanStep::BindValue(name.name.clone()));
                                    work.push(ScanStep::Type(domain));
                                } else {
                                    work.push(ScanStep::Type(param));
                                }
                            }
                            for gp in type_params.iter().rev() {
                                match &gp.kind {
                                    GenericParamKind::Type {
                                        name,
                                        bounds,
                                        default,
                                    } => {
                                        if let Some(def_ty) = default {
                                            work.push(ScanStep::Type(def_ty));
                                        }
                                        for b in bounds.iter().rev() {
                                            work.push(ScanStep::Bound(b));
                                        }
                                        work.push(ScanStep::BindType(name.name.clone()));
                                    }
                                    GenericParamKind::HigherKinded { name, bounds, .. }
                                    | GenericParamKind::KindAnnotated { name, bounds, .. } => {
                                        for b in bounds.iter().rev() {
                                            work.push(ScanStep::Bound(b));
                                        }
                                        work.push(ScanStep::BindType(name.name.clone()));
                                    }
                                    GenericParamKind::Const { name, ty }
                                    | GenericParamKind::Meta { name, ty, .. } => {
                                        work.push(ScanStep::Type(ty));
                                        work.push(ScanStep::BindValue(name.name.clone()));
                                    }
                                    _ => {}
                                }
                            }
                        }
                        TypeKind::TypeLambda { params, body } => {
                            let saved = value_scope.len();
                            work.push(ScanStep::RestoreValues(saved));
                            work.push(ScanStep::Type(body));
                            for param in params.iter().rev() {
                                work.push(ScanStep::BindValue(param.name.clone()));
                            }
                        }
                        TypeKind::CallableInput { domain, .. } => {
                            work.push(ScanStep::Type(domain));
                        }
                        TypeKind::PureCallable(inner)
                        | TypeKind::Slice(inner)
                        | TypeKind::GenRef { inner }
                        | TypeKind::Meta { inner }
                        | TypeKind::Reference { inner, .. }
                        | TypeKind::CheckedReference { inner, .. }
                        | TypeKind::UnsafeReference { inner, .. }
                        | TypeKind::Pointer { inner, .. }
                        | TypeKind::VolatilePointer { inner, .. }
                        | TypeKind::Ownership { inner, .. } => {
                            work.push(ScanStep::Type(inner));
                        }
                        TypeKind::Array { element, .. } | TypeKind::Tensor { element, .. } => {
                            work.push(ScanStep::Type(element));
                        }
                        TypeKind::Generic { base, args } => {
                            for arg in args.iter().rev() {
                                match arg {
                                    GenericArg::Type(t) => work.push(ScanStep::Type(t)),
                                    GenericArg::Binding(b) => work.push(ScanStep::Type(&b.ty)),
                                    _ => {}
                                }
                            }
                            work.push(ScanStep::Type(base));
                        }
                        TypeKind::Qualified { self_ty, .. } => {
                            work.push(ScanStep::Type(self_ty));
                        }
                        TypeKind::Refined { base, .. }
                        | TypeKind::TypeConstructor { base, .. }
                        | TypeKind::AssociatedType { base, .. }
                        | TypeKind::CapabilityRestricted { base, .. } => {
                            work.push(ScanStep::Type(base));
                        }
                        TypeKind::Bounded { base, bounds } => {
                            for b in bounds.iter().rev() {
                                work.push(ScanStep::Bound(b));
                            }
                            work.push(ScanStep::Type(base));
                        }
                        TypeKind::DynProtocol { bounds, bindings } => {
                            if let Some(list) = bindings {
                                for binding in list.iter().rev() {
                                    work.push(ScanStep::Type(&binding.ty));
                                }
                            }
                            for b in bounds.iter().rev() {
                                work.push(ScanStep::Bound(b));
                            }
                        }
                        TypeKind::Existential { bounds, .. } => {
                            for b in bounds.iter().rev() {
                                work.push(ScanStep::Bound(b));
                            }
                        }
                        TypeKind::Record { fields, .. } => {
                            for field in fields.iter().rev() {
                                work.push(ScanStep::Type(&field.ty));
                            }
                        }
                        _ => {}
                    },
                    ScanStep::Expr(expr, depth) => {
                        if depth >= MAX_INDEX_EXPRESSION_DEPTH {
                            continue;
                        }
                        match &expr.kind {
                            ExprKind::Paren(inner) => work.push(ScanStep::Expr(inner, depth + 1)),
                            ExprKind::TupleIndex { expr: receiver, .. } => {
                                work.push(ScanStep::Expr(receiver, depth + 1));
                            }
                            ExprKind::Tuple(parts) => {
                                for part in parts.iter().rev() {
                                    work.push(ScanStep::Expr(part, depth + 1));
                                }
                            }
                            ExprKind::Call {
                                func,
                                args,
                                type_args,
                            } => {
                                for arg in type_args.iter().rev() {
                                    match arg {
                                        GenericArg::Type(t) => work.push(ScanStep::Type(t)),
                                        GenericArg::Binding(b) => work.push(ScanStep::Type(&b.ty)),
                                        _ => {}
                                    }
                                }
                                let mut matched_declared = false;
                                if let ExprKind::Path(path) = &func.kind
                                    && let Some(name) = path.as_ident()
                                    && !value_scope.iter().any(|v| v == &name.name)
                                    && !type_scope.iter().any(|t| t == &name.name)
                                    && let Ok(Some((dep_mod, dep_decl))) =
                                        checker.declared_index_source(&name.name, func.span)
                                {
                                    record(dep_mod, dep_decl, expr.span);
                                    matched_declared = true;
                                }
                                for arg in args.iter().rev() {
                                    work.push(ScanStep::Expr(arg, depth + 1));
                                }
                                if !matched_declared {
                                    work.push(ScanStep::Expr(func, depth + 1));
                                }
                            }
                            ExprKind::MethodCall {
                                receiver,
                                method,
                                type_args,
                                args,
                            } => {
                                for arg in type_args.iter().rev() {
                                    match arg {
                                        GenericArg::Type(t) => work.push(ScanStep::Type(t)),
                                        GenericArg::Binding(b) => work.push(ScanStep::Type(&b.ty)),
                                        _ => {}
                                    }
                                }
                                let mut matched_declared = false;
                                if let Ok(Some((dep_mod, dep_decl))) =
                                    checker.qualified_index_source_with_locals(
                                        receiver,
                                        method,
                                        expr.span,
                                        |this, name| {
                                            value_scope.iter().any(|v| v.as_str() == name)
                                                || type_scope.iter().any(|t| t.as_str() == name)
                                                || this.ctx.env.lookup(name).is_some()
                                        },
                                    )
                                {
                                    record(dep_mod, dep_decl, expr.span);
                                    matched_declared = true;
                                }
                                for arg in args.iter().rev() {
                                    work.push(ScanStep::Expr(arg, depth + 1));
                                }
                                if !matched_declared {
                                    work.push(ScanStep::Expr(receiver, depth + 1));
                                }
                            }
                            _ => {}
                        }
                    }
                }
            }
            found
        });

        if entered {
            self.source_type_registration.local_declarations.pop();
        }
        deps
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
        if !is_valid_indexed_declaration(declaration) {
            return Err(invalid(
                span,
                "a declared function in a type index must be synchronous, safe and context-free pure",
            ));
        }
        let key = Self::term_owner_in(module, declaration);
        let scheme = self.indexed_declaration_scheme(module, declaration, &key, span)?;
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
                    if depth >= MAX_INDEX_EXPRESSION_DEPTH {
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
            ExprKind::MetaFunction { name, args, parenthesized }
                if matches!(name.as_str(), "builtin_i0" | "builtin_i1") =>
            {
                use crate::cubical::IntervalEndpoint;
                self.validate_meta_function_call(name, args, *parenthesized, expr.span)?;
                let endpoint = if name.as_str() == "builtin_i0" {
                    IntervalEndpoint::I0
                } else {
                    IntervalEndpoint::I1
                };
                Ok(neutral(NeutralHead::IntervalEndpoint(endpoint), List::new(), Type::Interval))
            }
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
                if self.source_type_registration.term_parameters.is_none()
                    || self.source_type_registration.lexical_telescope
                {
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
