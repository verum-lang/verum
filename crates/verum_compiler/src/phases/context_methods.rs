//! Positive forwarding evidence for the unused-context lint only. Never use
//! this syntactic index to validate a call or discharge a negative obligation.
use super::imports::positive_contexts;
use verum_ast::{
    Block, Expr, ExprKind, FunctionDecl, FunctionParamKind, GenericArg, GenericParam, ImplDecl,
    Item, ItemKind, Module, PathSegment, Pattern, PatternKind, Span, StmtKind, Type, TypeDecl,
    TypeDeclBody, TypeKind, VariantPatternData, Visibility,
    decl::{FunctionBody, ImplItemKind, ImplKind, ProtocolItemKind, RecordField, VariantData},
    source_definition::{Limits, equal_generic_parameters, equal_method_interface},
    source_signature::declared_where_predicates,
    ty::{GenericParamKind, TypeBoundKind},
    visitor::{IterativeCallbacks, IterativeVisitor, VisitControl},
};
use verum_common::{List, Map, Maybe, Set, Text};
use verum_modules::ModulePath;

struct Member<'a> {
    block: &'a ImplDecl,
    func: &'a FunctionDecl,
    whole_owner: bool,
}
type Methods<'a> = Map<Text, Maybe<Member<'a>>>;
pub(super) struct Index<'a> {
    types: Map<Text, &'a TypeDecl>,
    methods: Map<Text, Methods<'a>>,
    checked: Maybe<(&'a verum_types::TypeRegistry, &'a Map<Text, Text>)>,
}

impl Index<'_> {
    pub(super) fn is_empty(&self) -> bool {
        self.checked.is_none()
            && self.methods.is_empty()
            && !self
                .types
                .values()
                .any(|ty| matches!(ty.body, TypeDeclBody::Protocol(_)))
    }
}

// Keep only the dispatch shape and re-bound requirements of mounted methods.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Receiver {
    Static,
    Value,
    Bound,
}
pub(super) struct Signature {
    pub(super) receiver: Receiver,
    pub(super) arity: usize,
    pub(super) owner_arity: usize,
    pub(super) contexts: Set<Text>,
}
#[derive(Default)]
pub(super) struct MountedOwner {
    pub(super) list: bool,
    pub(super) signatures: Map<Text, Signature>,
    pub(super) reexports: Map<ModulePath, (usize, Set<Text>)>,
}
pub(super) type Mounted = Map<Text, MountedOwner>;

fn nominal(ty: &Type) -> Maybe<(&Text, usize)> {
    let (base, arity) = match &ty.kind {
        TypeKind::Generic { base, args } => (base.as_ref(), args.len()),
        _ => (ty, 0),
    };
    let TypeKind::Path(path) = &base.kind else {
        return None;
    };
    Some((&path.as_ident()?.name, arity))
}

fn owner_type(block: &ImplDecl) -> &Type {
    match &block.kind {
        ImplKind::Inherent(ty) | ImplKind::Protocol { for_type: ty, .. } => ty,
    }
}

pub(super) fn target(block: &ImplDecl) -> Maybe<&Text> {
    let (name, _) = nominal(owner_type(block))?;
    (!block.generics.iter().any(|p| generic_name(p) == Some(name))).then_some(name)
}

fn generic_name(parameter: &GenericParam) -> Maybe<&Text> {
    use GenericParamKind::*;
    match &parameter.kind {
        Type { name, .. }
        | HigherKinded { name, .. }
        | KindAnnotated { name, .. }
        | Const { name, .. }
        | Meta { name, .. }
        | Context { name }
        | Level { name } => Some(&name.name),
        Lifetime { .. } => None,
    }
}

// Only a direct implementation over the declaration's whole parameter
// telescope is evidence. A restricted Shape<Int> is not a Shape<T> method.
fn covers_owner(block: &ImplDecl, decl: &TypeDecl) -> bool {
    let arity = decl.generics.len();
    if block.specialize_attr.is_some()
        || declared_where_predicates(block.generic_where_clause.as_ref())
            .next()
            .is_some()
        || block.meta_where_clause.is_some()
        || block.generics.len() != arity
        || (arity != 0
            && equal_generic_parameters(
                block.generics.as_slice(),
                decl.generics.as_slice(),
                Limits::default(),
            ) != Ok(true))
    {
        return false;
    }
    match &owner_type(block).kind {
        TypeKind::Path(_) => arity == 0,
        TypeKind::Generic { args, .. } => {
            args.len() == arity
                && args.iter().zip(block.generics.iter()).all(|(arg, param)| {
                    let name = match arg {
                        GenericArg::Type(ty) => {
                            nominal(ty).filter(|(_, n)| *n == 0).map(|(name, _)| name)
                        }
                        GenericArg::Const(expr) => match &expr.kind {
                            ExprKind::Path(path) => path.as_ident().map(|id| &id.name),
                            _ => None,
                        },
                        _ => None,
                    };
                    name.is_some() && name == generic_name(param)
                })
        }
        _ => false,
    }
}

pub(super) fn index<'a>(
    module: &'a Module,
    targets: Maybe<&'a verum_types::TypeRegistry>,
    bindings: &'a Map<Text, Text>,
) -> Index<'a> {
    let mut index = selected(module, |_| true);
    index.checked = targets.map(|registry| (registry, bindings));
    index
}

fn selected(module: &Module, include: impl Fn(&TypeDecl) -> bool) -> Index<'_> {
    let mut types = Map::new();
    let mut ambiguous = Set::new();
    let mut methods = Map::<Text, Methods<'_>>::new();
    for item in &module.items {
        if let ItemKind::Type(ty) = &item.kind
            && include(ty)
            && !matches!(ty.body, TypeDeclBody::Alias(_))
        {
            if types.insert(ty.name.name.clone(), ty).is_some() {
                ambiguous.insert(ty.name.name.clone());
            }
        }
    }
    types.retain(|name, _| !ambiguous.contains(name));
    for item in &module.items {
        let ItemKind::Impl(block) = &item.kind else {
            continue;
        };
        let Some(name) = target(block) else {
            continue;
        };
        let Some(declaration) = types.get(name) else {
            continue;
        };
        let mut whole_owner = None;
        let entries = methods.entry(name.clone()).or_default();
        for item in &block.items {
            let ImplItemKind::Function(func) = &item.kind else {
                continue;
            };
            // Even an overload without requirements makes this name ambiguous.
            let eligible = block.specialize_attr.is_none()
                && declared_where_predicates(func.generic_where_clause.as_ref())
                    .next()
                    .is_none()
                && func.meta_where_clause.is_none();
            entries
                .entry(func.name.name.clone())
                .and_modify(|slot| *slot = None)
                .or_insert_with(|| {
                    eligible.then(|| Member {
                        block,
                        func,
                        whole_owner: *whole_owner
                            .get_or_insert_with(|| covers_owner(block, declaration)),
                    })
                });
        }
    }
    Index { types, methods, checked: None }
}

fn has_self(func: &FunctionDecl) -> bool {
    func.params
        .first()
        .is_some_and(|p| p.kind.receiver_type_spelling().is_some())
}

fn protocol_member<'a>(decl: &'a TypeDecl, name: &Text) -> Maybe<&'a FunctionDecl> {
    let TypeDeclBody::Protocol(p) = &decl.body else {
        return None;
    };
    if p.is_context || !p.extends.is_empty() {
        return None;
    }
    let mut matches = p.items.iter().filter_map(|item| match &item.kind {
        ProtocolItemKind::Function { decl, .. } if decl.name.name == *name => Some(decl),
        _ => None,
    });
    let first = matches.next()?;
    (matches.next().is_none() && has_self(first)).then_some(first)
}

/// A local protocol owns its method's context clause even when a particular
/// implementation can produce the result without consulting the provider.
/// Do not infer this from a method name, a suffix, or a partial signature.
pub(super) fn repeats_protocol_interface(
    index: &Index<'_>,
    block: &ImplDecl,
    func: &FunctionDecl,
) -> bool {
    let ImplKind::Protocol { protocol, protocol_args, .. } = &block.kind else {
        return false;
    };
    if !block.generics.is_empty() || !protocol_args.is_empty() || !func.generics.is_empty() {
        return false;
    }
    let Some(decl) = protocol.as_ident().and_then(|id| index.types.get(&id.name)) else {
        return false;
    };
    decl.generics.is_empty()
        && protocol_member(decl, &func.name.name).is_some_and(|member| {
            equal_method_interface(member, func, Limits::default()) == Ok(true)
        })
}

// A protocol implementation need not spell 'public' on the method. Require
// the contract and receiver to be uniquely mounted from this same provider.
fn exposed_method(types: &Map<Text, &TypeDecl>, block: &ImplDecl, func: &FunctionDecl) -> bool {
    let ImplKind::Protocol {
        protocol,
        protocol_args,
        ..
    } = &block.kind
    else {
        return func.visibility == Visibility::Public;
    };
    let Some(decl) = protocol.as_ident().and_then(|id| types.get(&id.name)) else {
        return false;
    };
    let Some(member) = protocol_member(decl, &func.name.name) else {
        return false;
    };
    let contract = positive_contexts(member).collect::<Set<_>>();
    has_self(func)
        && member.generics.is_empty()
        && member.params.len() == func.params.len()
        && protocol_args.len() == decl.generics.len()
        && positive_contexts(func).all(|ctx| contract.contains(&ctx))
}

pub(super) fn public_methods<'a>(
    module: &'a Module,
    owners: &Set<Text>,
) -> List<(Text, Receiver, usize, &'a FunctionDecl)> {
    let index = selected(module, |ty| {
        ty.visibility == Visibility::Public && owners.contains(&ty.name.name)
    });
    let mut found = List::new();
    for (name, ty) in &index.types {
        if let TypeDeclBody::Protocol(p) = &ty.body {
            for item in &p.items {
                if let ProtocolItemKind::Function { decl, .. } = &item.kind
                    && let Some(func) = protocol_member(*ty, &decl.name.name)
                    && !func.contexts.is_empty()
                    && func.generics.is_empty()
                {
                    found.push((name.clone(), Receiver::Bound, ty.generics.len(), func));
                }
            }
        }
    }
    for (name, methods) in index.methods {
        for Member {
            block,
            func,
            whole_owner,
        } in methods.values().flatten()
        {
            if *whole_owner
                && index
                    .types
                    .get(&name)
                    .is_some_and(|ty| ty.generics.is_empty())
                && func.generics.is_empty()
                && !func.contexts.is_empty()
                && exposed_method(&index.types, block, func)
            {
                let receiver = if has_self(func) {
                    Receiver::Value
                } else {
                    Receiver::Static
                };
                found.push((name.clone(), receiver, 0, *func));
            }
        }
    }
    found
}

struct Binding {
    owner: Text,
    arity: usize,
    declaration: Span,
    scope: Span,
}

struct Calls<'a> {
    methods: &'a Index<'a>,
    mounted: &'a Mounted,
    owner: Maybe<&'a ImplDecl>,
    caller: &'a FunctionDecl,
    bindings: Map<Text, Binding>,
    generic_names: Set<Text>,
    shadowed: Set<Text>,
    // A later pattern can make an earlier syntactic match ambiguous. Keep
    // both names until the complete body has been walked.
    candidates: List<(Maybe<Text>, Maybe<Text>, &'a Text)>,
}

fn bare(expr: &Expr) -> Maybe<&Text> {
    let ExprKind::Path(path) = &expr.kind else {
        return None;
    };
    Some(&path.as_ident()?.name)
}

fn self_path(expr: &Expr) -> bool {
    matches!(&expr.kind,ExprKind::Path(path) if matches!(path.segments.as_slice(), [PathSegment::SelfValue]))
}

impl<'a> Calls<'a> {
    fn bind(&mut self, pattern: &Pattern, ty: Maybe<&Type>, value: Maybe<&Expr>, scope: Span) {
        let PatternKind::Ident {
            name,
            subpattern: None,
            by_ref: false,
            ..
        } = &pattern.kind
        else {
            return;
        };
        let ty = if let Some(ty) = ty {
            nominal(ty)
        } else {
            value
                .and_then(|v| self.constructor(v))
                .map(|owner| (owner, 0))
        };
        let Some((owner, arity)) = ty else { return };
        self.bind_name(&name.name, owner, arity, pattern.span, scope);
    }

    fn bind_name(
        &mut self,
        name: &Text,
        owner: &Text,
        arity: usize,
        declaration: Span,
        scope: Span,
    ) {
        let binding = Binding {
            owner: owner.clone(),
            arity,
            declaration,
            scope,
        };
        if self.bindings.insert(name.clone(), binding).is_some() {
            self.shadowed.insert(name.clone());
        }
    }

    // Infer an unannotated let solely for a unique local static declaration
    // whose return type is literally Self. Names such as new carry no weight.
    fn constructor<'b>(&self, value: &'b Expr) -> Maybe<&'b Text> {
        let ExprKind::MethodCall {
            receiver,
            method,
            args,
            type_args,
        } = &value.kind
        else {
            return None;
        };
        let owner = bare(receiver)?;
        let Member {
            block,
            func: f,
            whole_owner,
        } = self
            .methods
            .methods
            .get(owner)?
            .get(&method.name)?
            .as_ref()?;
        if !matches!(block.kind, ImplKind::Inherent(_))
            || !whole_owner
            || !block.generics.is_empty()
            || has_self(f)
            || !f.generics.is_empty()
            || !type_args.is_empty()
            || args.len() != f.params.len()
        {
            return None;
        }
        let TypeKind::Path(path) = &f.return_type.as_ref()?.kind else {
            return None;
        };
        (matches!(path.segments.as_slice(), [PathSegment::SelfValue])
            || path.as_ident().is_some_and(|id| id.as_str() == "Self"))
        .then_some(owner)
    }

    fn bound(&self, name: &Text) -> Maybe<&Text> {
        let mut generics = self
            .caller
            .generics
            .iter()
            .chain(
                self.owner
                    .into_iter()
                    .flat_map(|block| block.generics.iter()),
            )
            .filter(|p| generic_name(p) == Some(name));
        let GenericParamKind::Type { bounds, .. } = &generics.next()?.kind else {
            return None;
        };
        let [bound] = bounds.as_slice() else {
            return None;
        };
        let TypeBoundKind::Protocol(path) = &bound.kind else {
            return None;
        };
        if generics.next().is_some() {
            return None;
        }
        Some(&path.as_ident()?.name)
    }

    fn field_type(decl: &TypeDecl, fields: &'a [RecordField], name: &Text) -> Maybe<&'a Type> {
        let mut matching = fields.iter().filter(|field| field.name.name == *name);
        let ty = &matching.next()?.ty;
        let (head, _) = nominal(ty)?;
        // The field belongs to the type's lexical scope. Its binder
        // can be renamed in the impl, or shadow a concrete type here.
        if matching.next().is_some() || decl.generics.iter().any(|p| generic_name(p) == Some(head))
        {
            return None;
        }
        Some(ty)
    }

    fn field(&self, name: &Text) -> Maybe<(&'a TypeDecl, &'a Type)> {
        let decl = *self.methods.types.get(target(self.owner?)?)?;
        let TypeDeclBody::Record(fields) = &decl.body else {
            return None;
        };
        Some((decl, Self::field_type(decl, fields, name)?))
    }

    // Only simple shorthand fields of the exact variant of self. The whole
    // pattern is the declaration seen by enter_pattern, not a nested let.
    fn bind_variant(&mut self, pattern: &Pattern, scope: Span) -> Maybe<()> {
        let PatternKind::Variant {
            path,
            data: Some(VariantPatternData::Record { fields, .. }),
        } = &pattern.kind
        else {
            return None;
        };
        let [PathSegment::Name(owner), PathSegment::Name(case)] = path.segments.as_slice() else {
            return None;
        };
        if target(self.owner?)? != &owner.name || fields.iter().any(|f| f.pattern.is_some()) {
            return None;
        }
        let decl = *self.methods.types.get(&owner.name)?;
        let TypeDeclBody::Variant(variants) = &decl.body else {
            return None;
        };
        let mut matches = variants.iter().filter(|v| v.name.name == case.name);
        let variant = matches.next()?;
        if matches.next().is_some()
            || !variant.generic_params.is_empty()
            || variant.where_clause.is_some()
            || variant.path_endpoints.is_some()
        {
            return None;
        }
        let Some(VariantData::Record(members)) = &variant.data else {
            return None;
        };
        for field in fields {
            if let Some((ty, arity)) =
                Self::field_type(decl, members, &field.name.name).and_then(nominal)
                && !self.generic_names.contains(ty)
            {
                self.bind_name(&field.name.name, ty, arity, pattern.span, scope);
            }
        }
        Some(())
    }

    fn list_item(&self, iter: &Expr) -> Maybe<&'a Type> {
        use verum_ast::UnOp;
        let ExprKind::Unary {
            op: UnOp::Ref | UnOp::RefMut,
            expr,
        } = &iter.kind
        else {
            return None;
        };
        let ExprKind::Field { expr, field } = &expr.kind else {
            return None;
        };
        if !has_self(self.caller) || !self_path(expr) {
            return None;
        }
        let (decl, ty) = self.field(&field.name)?;
        let TypeKind::Generic { base, args } = &ty.kind else {
            return None;
        };
        let (list, 0) = nominal(base)? else {
            return None;
        };
        let [GenericArg::Type(item)] = args.as_slice() else {
            return None;
        };
        let (owner, _) = nominal(item)?;
        (self.mounted.get(list)?.list
            && !decl.generics.iter().any(|p| generic_name(p) == Some(owner)))
        .then_some(item)
    }

    fn requirements(
        &self,
        owner: &Text,
        arity: usize,
        kind: Receiver,
        method: &Text,
        args: usize,
        type_args: usize,
        on_self: bool,
    ) -> Maybe<List<&'a Text>> {
        if !on_self && self.generic_names.contains(owner) {
            return None;
        }
        if let Some(mounted) = self.mounted.get(owner) {
            let signature = mounted.signatures.get(method)?;
            return (!on_self
                && arity == 0
                && type_args == 0
                && signature.receiver == kind
                && signature.arity == args
                && signature.owner_arity == arity)
                .then(|| signature.contexts.iter().collect());
        }
        let ty = self.methods.types.get(owner)?;
        if ty.generics.len() != arity && !on_self {
            return None;
        }
        let func = if kind == Receiver::Bound {
            protocol_member(ty, method)?
        } else {
            let Member {
                block,
                func,
                whole_owner,
            } = self.methods.methods.get(owner)?.get(method)?.as_ref()?;
            if on_self {
                if !self
                    .owner
                    .is_some_and(|caller| std::ptr::eq(caller, *block))
                {
                    return None;
                }
            } else if !whole_owner {
                return None;
            }
            if let ImplKind::Protocol {
                protocol,
                protocol_args,
                ..
            } = &block.kind
            {
                // A protocol method on a field needs both the exact local
                // implementation and its protocol contract in scope.
                let protocol = &protocol.as_ident()?.name;
                if kind != Receiver::Value {
                    return None;
                }
                let contract = if let Some(decl) = self.methods.types.get(protocol) {
                    let member = protocol_member(decl, method)?;
                    if member.params.len() != func.params.len()
                        || decl.generics.len() != protocol_args.len()
                    {
                        return None;
                    }
                    positive_contexts(member).collect::<Set<_>>()
                } else {
                    let signature = self.mounted.get(protocol)?.signatures.get(method)?;
                    if signature.receiver != Receiver::Bound
                        || signature.arity != args
                        || signature.owner_arity != protocol_args.len()
                    {
                        return None;
                    }
                    signature.contexts.iter().collect()
                };
                if !positive_contexts(func).all(|ctx| contract.contains(&ctx)) {
                    return None;
                }
            }
            *func
        };
        let instance = kind != Receiver::Static;
        (has_self(func) == instance
            && func.params.len() == args + usize::from(instance)
            && (type_args == 0 || type_args == func.generics.len()))
        .then(|| positive_contexts(func).collect())
    }

    // A dotted free call is parsed as a field receiver ending in a
    // MethodCall. Compare every segment, including the lexical root.
    fn reexport(&mut self, receiver: &Expr, method: &Text, args: usize) -> Maybe<()> {
        let mut cursor = receiver;
        let mut fields = List::new();
        while let ExprKind::Field { expr, field } = &cursor.kind {
            fields.push(&field.name);
            cursor = expr;
        }
        let root = bare(cursor)?;
        let mounted = self.mounted.get(root)?;
        if mounted.reexports.is_empty()
            || self.generic_names.contains(root)
            || self.bindings.contains_key(root)
        {
            return None;
        }
        let mut path = ModulePath::single(root.clone());
        for field in fields.iter().rev() {
            path.push((*field).clone());
        }
        path.push(method.clone());
        let (arity, contexts) = mounted.reexports.get(&path)?;
        if *arity != args {
            return None;
        }
        for ctx in contexts {
            self.candidates.push((Some(root.clone()), None, ctx));
        }
        Some(())
    }

    fn observe(
        &mut self,
        receiver: &Expr,
        method: &Text,
        args: usize,
        type_args: usize,
    ) -> Maybe<()> {
        let (owner, arity, kind, on_self, variable) = match &receiver.kind {
            ExprKind::Path(_) if self_path(receiver) && has_self(self.caller) => {
                (target(self.owner?)?, 0, Receiver::Value, true, None)
            }
            ExprKind::Path(_) => {
                let name = bare(receiver)?;
                if name.as_str() == "Self" {
                    (target(self.owner?)?, 0, Receiver::Static, true, None)
                } else if let Some(binding) = self.bindings.get(name) {
                    if !binding.scope.contains(receiver.span) {
                        return None;
                    }
                    if let Some(protocol) = self.bound(&binding.owner) {
                        (protocol, 0, Receiver::Bound, false, Some(name))
                    } else {
                        (
                            &binding.owner,
                            binding.arity,
                            Receiver::Value,
                            false,
                            Some(name),
                        )
                    }
                } else {
                    (name, 0, Receiver::Static, false, None)
                }
            }
            ExprKind::TypeExpr(ty) => {
                let (name, arity) = nominal(ty)?;
                (name, arity, Receiver::Static, false, None)
            }
            ExprKind::Field { expr, field } if has_self(self.caller) && self_path(expr) => {
                let (name, arity) = nominal(self.field(&field.name)?.1)?;
                (name, arity, Receiver::Value, false, None)
            }
            _ => return None,
        };
        let requirements =
            self.requirements(owner, arity, kind, method, args, type_args, on_self)?;
        let owner = (!on_self).then(|| owner.clone());
        for ctx in requirements {
            self.candidates
                .push((owner.clone(), variable.cloned(), ctx));
        }
        Some(())
    }
}

impl IterativeCallbacks for Calls<'_> {
    fn enter_item(&mut self, _: &Item) -> VisitControl {
        VisitControl::Prune
    }

    fn enter_block(&mut self, block: &Block) -> VisitControl {
        for stmt in &block.stmts {
            if let StmtKind::Let { pattern, ty, value } = &stmt.kind {
                let mut scope = block.span;
                scope.start = stmt.span.end;
                self.bind(pattern, ty.as_ref(), value.as_ref(), scope);
            }
        }
        VisitControl::Descend
    }

    fn enter_pattern(&mut self, pat: &Pattern) -> VisitControl {
        // Conservatively reject the whole function on any local shadow,
        // including destructuring, closures and match arms.
        if let PatternKind::Ident {
            name,
            subpattern: None,
            ..
        } = &pat.kind
        {
            if self.methods.types.contains_key(&name.name)
                || self.mounted.contains_key(&name.name)
                || self
                    .bindings
                    .get(&name.name)
                    .is_some_and(|binding| binding.declaration != pat.span)
            {
                self.shadowed.insert(name.name.clone());
            }
            return VisitControl::Prune;
        }
        for name in self.methods.types.keys().chain(self.mounted.keys()) {
            if pat.binds_name(name.as_str()) {
                self.shadowed.insert(name.clone());
            }
        }
        for (name, binding) in &self.bindings {
            if binding.declaration != pat.span && pat.binds_name(name.as_str()) {
                self.shadowed.insert(name.clone());
            }
        }
        VisitControl::Prune
    }

    fn enter_expr(&mut self, expr: &Expr) -> VisitControl {
        if let ExprKind::Match { expr, arms } = &expr.kind
            && has_self(self.caller)
            && self_path(expr)
        {
            for arm in arms {
                self.bind_variant(&arm.pattern, arm.body.span);
            }
        }
        if let ExprKind::For {
            pattern,
            iter,
            body,
            ..
        } = &expr.kind
            && let Some(item) = self.list_item(iter)
        {
            self.bind(pattern, Some(item), None, body.span);
        }
        if let ExprKind::MethodCall {
            receiver,
            method,
            args,
            type_args,
        } = &expr.kind
        {
            // A checked call identifies its exact method, including on
            // borrowed generic receivers and implementations from the SDK.
            // Translate the requirement back through the caller's bindings.
            // Never match by a method spelling or a context's last segment.
            if let Some((targets, bindings)) = self.methods.checked
                && let Some(verum_types::Type::Function { contexts: Some(required), .. }) =
                    targets.lookup_call_target(expr.span)
            {
                for name in positive_contexts(self.caller) {
                    if let Some(key) = bindings.get(name)
                        && required.iter().any(|ctx| !ctx.is_negative && &ctx.name == key)
                    {
                        self.candidates.push((None, None, name));
                    }
                }
                return VisitControl::Descend;
            }
            if !self.mounted.is_empty()
                && type_args.is_empty()
                && expr.resolved_call_target.is_none()
            {
                self.reexport(receiver, &method.name, args.len());
            }
            self.observe(receiver, &method.name, args.len(), type_args.len());
        }
        VisitControl::Descend
    }
}

pub(super) fn forwarded(
    methods: &Index<'_>,
    mounted: &Mounted,
    caller: &FunctionDecl,
    owner: Maybe<&ImplDecl>,
    body: &FunctionBody,
) -> Set<Text> {
    let generic_names = caller
        .generics
        .iter()
        .chain(owner.into_iter().flat_map(|block| block.generics.iter()))
        .filter_map(generic_name)
        .cloned()
        .collect();
    let mut calls = Calls {
        methods,
        mounted,
        owner,
        caller,
        generic_names,
        bindings: Map::new(),
        shadowed: Set::new(),
        candidates: List::new(),
    };
    for param in &caller.params {
        if let FunctionParamKind::Regular { pattern, ty, .. } = &param.kind {
            calls.bind(pattern, Some(ty), None, caller.span);
            calls.enter_pattern(pattern);
        }
    }
    let mut walker = IterativeVisitor::new(calls);
    let result = match body {
        FunctionBody::Block(block) => walker.traverse_block(block),
        FunctionBody::Expr(expr) => walker.traverse_expr(expr),
    };
    if result.is_err() {
        return Set::new();
    }
    let calls = walker.into_inner();
    calls
        .candidates
        .into_iter()
        .filter(|(owner, variable, _)| {
            owner
                .iter()
                .chain(variable.iter())
                .all(|name| !calls.shadowed.contains(name))
        })
        .map(|(_, _, ctx)| ctx.clone())
        .collect()
}
