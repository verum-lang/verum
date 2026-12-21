//! Bounded, simultaneous substitution with an explicit postorder work stack.
//!
//! Source trees are borrowed. Only binder scopes and results own new data.
//! Application reduction re-enters the same queue with owned intermediate
//! nodes; neither ordinary nesting nor reduction consumes the Rust call stack.
use super::{Substitution, Type, TypeVar};
use std::rc::Rc;
use verum_common::{List, Map, Text};

enum Node<'a> {
    Borrowed(&'a Type),
    Owned(Box<Type>),
}

impl Node<'_> {
    fn ty(&self) -> &Type {
        match self {
            Self::Borrowed(ty) => ty,
            Self::Owned(ty) => ty,
        }
    }
}

#[derive(Clone)]
enum Scope<'a> {
    Borrowed(&'a Substitution),
    Owned(Rc<Substitution>),
    Names(&'a Map<Text, Type>, NameAuthority, bool),
    ScopedNames(Rc<Map<Text, Type>>, NameAuthority, bool),
    SelfReplacement(&'a Type),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum NameAuthority {
    Alias,
    DeclaredSlot,
}

fn names_have_var_display_keys(names: &Map<Text, Type>) -> bool {
    names.keys().any(|key| {
        matches!(
            key.as_str(),
            "α" | "β" | "γ" | "δ" | "ε" | "ζ" | "η" | "θ" | "_"
        )
    })
}

impl Scope<'_> {
    fn substitution(&self) -> Option<&Substitution> {
        match self {
            Self::Borrowed(substitution) => Some(substitution),
            Self::Owned(substitution) => Some(substitution),
            Self::Names(..) | Self::ScopedNames(..) | Self::SelfReplacement(_) => None,
        }
    }

    fn names(&self) -> Option<(&Map<Text, Type>, NameAuthority, bool)> {
        match self {
            Self::Names(names, authority, has_var_keys) => Some((names, *authority, *has_var_keys)),
            Self::ScopedNames(names, authority, has_var_keys) => {
                Some((names, *authority, *has_var_keys))
            }
            _ => None,
        }
    }

    fn is_declared_slot(&self) -> bool {
        matches!(
            self,
            Self::Names(_, NameAuthority::DeclaredSlot, _)
                | Self::ScopedNames(_, NameAuthority::DeclaredSlot, _)
        )
    }

    fn replacement(&self, ty: &Type) -> Option<&Type> {
        if let Self::SelfReplacement(receiver) = self {
            return match ty {
                Type::Generic { name, args } if args.is_empty() && name.as_str() == "Self" => {
                    Some(receiver)
                }
                Type::Named { path, args }
                    if args.is_empty()
                        && path.as_ident().is_some_and(|name| name.as_str() == "Self") =>
                {
                    Some(receiver)
                }
                _ => None,
            };
        }
        if let Some((names, authority, has_var_keys)) = self.names() {
            return match ty {
                Type::Var(variable) if authority == NameAuthority::Alias && has_var_keys => {
                    names.get(&Text::from(variable.display_str()))
                }
                Type::Generic { name, args } if args.is_empty() => names.get(name),
                Type::Named { path, args } if args.is_empty() => {
                    path.as_ident().and_then(|name| names.get(&name.name))
                }
                // A value binder's diagnostic name is never its identity.
                _ => None,
            };
        }
        let substitution = self.substitution()?;
        match ty {
            Type::Var(variable) => substitution.get(variable),
            Type::Meta { value, .. } => value
                .id()
                .and_then(|id| substitution.value_bindings.get(&id)),
            _ => None,
        }
    }

    fn under_binders(
        &self,
        binders: &[TypeVar],
        body: &Type,
        depth: usize,
    ) -> Result<(List<TypeVar>, Self), Text> {
        if let Self::SelfReplacement(receiver) = self {
            let mut single = Map::new();
            single.insert(Text::from("Self"), (*receiver).clone());
            let (renamed, scoped) =
                Type::named_substitution_under_binders(binders, body, &single, depth)?;
            let has_var_keys = names_have_var_display_keys(&scoped);
            return Ok((
                renamed,
                Self::ScopedNames(Rc::new(scoped), NameAuthority::Alias, has_var_keys),
            ));
        }
        if let Some((names, authority, has_var_keys)) = self.names() {
            // Declaration slots become fresh variables. Only the following
            // simultaneous substitution inserts the caller's actual arguments.
            if authority == NameAuthority::DeclaredSlot {
                return Ok((binders.iter().copied().collect(), self.clone()));
            }
            let (renamed, scoped) =
                Type::named_substitution_under_binders(binders, body, names, depth)?;
            let scoped_var_keys = has_var_keys || names_have_var_display_keys(&scoped);
            Ok((
                renamed,
                Self::ScopedNames(Rc::new(scoped), authority, scoped_var_keys),
            ))
        } else {
            let (renamed, scoped) = body.substitution_under_binders(
                binders,
                self.substitution().expect("variable substitution"),
                depth,
            )?;
            Ok((renamed, Self::Owned(Rc::new(scoped))))
        }
    }

    /// Scope a declaration's named slots over this node. The common child
    /// visitor transports type operands. Separate obligations need their own
    /// checked representation before they may cross this boundary.
    fn enter_declaration(&mut self, ty: &Type) -> Result<(), Text> {
        let Some((names, NameAuthority::DeclaredSlot, _)) = self.names() else {
            return Ok(());
        };
        match ty {
            Type::Function {
                type_params,
                contexts,
                ..
            } => {
                if type_params.iter().any(|parameter| {
                    parameter.is_meta || !parameter.bounds.is_empty() || parameter.default.is_some()
                }) {
                    return Err("declared function carrier requires checked transport of generic parameter obligations".into());
                }
                if contexts.as_ref().is_some_and(|context| match context {
                    crate::di::requirement::ContextExpr::Variable(_) => true,
                    crate::di::requirement::ContextExpr::Concrete(requirements) => {
                        requirements.iter().any(|context| {
                            !context.type_args.is_empty()
                                || context.condition.is_some()
                                || context
                                    .transforms
                                    .iter()
                                    .any(|transform| !transform.args.is_empty())
                        })
                    }
                }) {
                    return Err("declared function carrier requires checked transport of context dependencies".into());
                }
                if type_params
                    .iter()
                    .any(|local| names.contains_key(&local.name))
                {
                    let mut scoped = names.clone();
                    for local in type_params {
                        scoped.remove(&local.name);
                    }
                    *self = Self::ScopedNames(Rc::new(scoped), NameAuthority::DeclaredSlot, false);
                }
            }
            Type::Neutral(_)
            | Type::Meta { .. }
            | Type::Refined { .. }
            | Type::Named { .. }
            | Type::Generic { .. }
            | Type::Record(_)
            | Type::DynProtocol { .. }
            | Type::Tuple(_)
            | Type::Variant(_)
            | Type::Reference { .. }
            | Type::CheckedReference { .. }
            | Type::UnsafeReference { .. }
            | Type::Pointer { .. }
            | Type::VolatilePointer { .. }
            | Type::Future { .. }
            | Type::Array { .. }
            | Type::Slice { .. }
            | Type::Forall { .. }
            | Type::Exists { .. }
            | Type::TypeApp { .. }
            | Type::Unit
            | Type::Never
            | Type::Unknown
            | Type::Bool
            | Type::Int
            | Type::Float
            | Type::Char
            | Type::Text
            | Type::Var(_)
            | Type::Lifetime { .. }
            | Type::Universe { .. }
            | Type::Prop
            | Type::Interval
            | Type::Eq { .. }
            | Type::PathType { .. }
            | Type::Partial { .. }
            | Type::Pi { .. }
            | Type::Sigma { .. } => {}
            _ => return Err("declared carrier has no supported named-slot traversal".into()),
        }
        Ok(())
    }
}

enum Work<'a> {
    Visit {
        node: Node<'a>,
        scope: Scope<'a>,
        depth: usize,
    },
    Finish {
        shape: Box<Type>,
        children: usize,
        depth: usize,
        reduce: bool,
    },
}

pub(super) fn apply(
    ty: &Type,
    substitution: &Substitution,
    max_depth: usize,
) -> Result<Type, Text> {
    apply_scoped(ty, Scope::Borrowed(substitution), max_depth)
}

pub(super) fn apply_named(
    ty: &Type,
    names: &Map<Text, Type>,
    max_depth: usize,
) -> Result<Type, Text> {
    let has_var_keys = names_have_var_display_keys(names);
    apply_scoped(
        ty,
        Scope::Names(names, NameAuthority::Alias, has_var_keys),
        max_depth,
    )
}

pub(super) fn apply_self(ty: &Type, receiver: &Type, max_depth: usize) -> Result<Type, Text> {
    apply_scoped(ty, Scope::SelfReplacement(receiver), max_depth)
}

pub(super) fn apply_declared_slots(
    ty: &Type,
    parameters: &indexmap::IndexMap<Text, Type>,
    max_depth: usize,
) -> Result<Type, Text> {
    let mut slots = Map::new();
    let mut arguments = Substitution::new();
    for (name, actual) in parameters {
        let variable = TypeVar::fresh();
        slots.insert(name.clone(), Type::Var(variable));
        arguments.insert(variable, actual.clone());
    }
    let bound = apply_scoped(
        ty,
        Scope::Names(&slots, NameAuthority::DeclaredSlot, false),
        max_depth,
    )?;
    bound.try_apply_subst(&arguments)
}

fn is_primitive_leaf(ty: &Type) -> bool {
    matches!(
        ty,
        Type::Unit
            | Type::Never
            | Type::Unknown
            | Type::Bool
            | Type::Int
            | Type::Float
            | Type::Char
            | Type::Text
            | Type::Lifetime { .. }
            | Type::Interval
            | Type::Prop
    )
}

/// Iterative read-only pre-scan that preserves every depth, `TypeApp`,
/// `ArrayLength::Value`, `DeclaredSlot`, and universe validation invariant
/// while bypassing `Work`/`Box`/`map_children`/`for_each_child_mut` when no
/// node in `ty` requires rewriting.
fn needs_rewrite(ty: &Type, scope: &Scope<'_>, max_depth: usize) -> Result<bool, Text> {
    if max_depth == 0 {
        return Err("type substitution exceeds its structural depth budget".into());
    }
    if is_primitive_leaf(ty) {
        return Ok(false);
    }
    if let Type::Var(_) = ty {
        return Ok(scope.replacement(ty).is_some());
    }
    if !scope.is_declared_slot()
        && matches!(
            ty,
            Type::Named { args, .. } | Type::Generic { args, .. } if args.is_empty()
        )
    {
        return Ok(scope.replacement(ty).is_some());
    }
    let reduce = scope.substitution().is_some();
    let declared_slot = scope.is_declared_slot();
    let mut stack = smallvec::SmallVec::<[(&Type, usize); 32]>::new();
    stack.push((ty, 0));
    while let Some((node, depth)) = stack.pop() {
        if depth >= max_depth {
            return Err("type substitution exceeds its structural depth budget".into());
        }
        if declared_slot {
            let mut probe = scope.clone();
            probe.enter_declaration(node)?;
            if let Type::Function { type_params, .. } = node
                && let Some((names, _, _)) = scope.names()
                && type_params.iter().any(|local| names.contains_key(&local.name))
            {
                return Ok(true);
            }
        }
        if scope.replacement(node).is_some() {
            return Ok(true);
        }
        match node {
            Type::TypeApp { .. } if reduce => return Ok(true),
            Type::Array {
                size: Some(super::ArrayLength::Value(_)),
                ..
            } => return Ok(true),
            Type::RecordField { .. } | Type::Universe { .. } | Type::Inductive { .. }
                if reduce =>
            {
                return Ok(true);
            }
            Type::ExtensibleRecord {
                row_var: Some(v), ..
            } if scope.substitution().is_some_and(|s| s.get(v).is_some()) => {
                return Ok(true);
            }
            Type::Eq { .. }
                if matches!(scope, Scope::SelfReplacement(_))
                    || scope
                        .names()
                        .is_some_and(|(names, _, _)| names.contains_key(&Text::from("Self"))) =>
            {
                return Ok(true);
            }
            Type::Forall { .. } | Type::Exists { .. } => return Ok(true),
            _ => {}
        }
        let next_depth = depth + 1;
        node.for_each_child(|child| stack.push((child, next_depth)));
    }
    Ok(false)
}

fn apply_scoped<'a>(ty: &'a Type, scope: Scope<'a>, max_depth: usize) -> Result<Type, Text> {
    if !needs_rewrite(ty, &scope, max_depth)? {
        return Ok(ty.clone());
    }
    let mut work = List::from_iter([Work::Visit {
        node: Node::Borrowed(ty),
        scope,
        depth: 0,
    }]);
    let mut results = List::new();
    let mut children = List::new();
    while let Some(task) = work.pop() {
        match task {
            Work::Visit {
                node,
                mut scope,
                depth,
            } => {
                if depth >= max_depth {
                    return Err("type substitution exceeds its structural depth budget".into());
                }
                scope.enter_declaration(node.ty())?;
                // Replacement ranges remain untouched: this is simultaneous
                // substitution, including value-indexed type replacements.
                if let Some(replacement) = scope.replacement(node.ty()) {
                    results.push(replacement.clone());
                    continue;
                }
                if is_primitive_leaf(node.ty())
                    || matches!(node.ty(), Type::Var(_))
                    || matches!(
                        node.ty(),
                        Type::Named { args, .. } | Type::Generic { args, .. } | Type::Tuple(args)
                            if args.is_empty()
                    )
                {
                    results.push(match node {
                        Node::Borrowed(ty) => ty.clone(),
                        Node::Owned(ty) => *ty,
                    });
                    continue;
                }

                let binders = match node.ty() {
                    Type::Forall { vars, body } => Some((vars.as_slice(), body)),
                    Type::Exists { var, body } => Some((std::slice::from_ref(var), body)),
                    _ => None,
                };
                let renamed = if let Some((binders, body)) = binders {
                    let (renamed, scoped) =
                        scope.under_binders(binders, body, max_depth - depth - 1)?;
                    scope = scoped;
                    Some(renamed)
                } else {
                    None
                };

                children.clear();
                let mut shape = match node {
                    Node::Borrowed(ty) => Box::new(ty.map_children(|child| {
                        children.push(Node::Borrowed(child));
                        Type::Unit
                    })),
                    Node::Owned(mut ty) => {
                        ty.for_each_child_mut(|child| {
                            children
                                .push(Node::Owned(Box::new(std::mem::replace(child, Type::Unit))));
                        });
                        ty
                    }
                };
                apply_node_metadata(&mut shape, &scope, renamed)?;
                if children.is_empty() {
                    results.push(*shape);
                    continue;
                }
                work.push(Work::Finish {
                    shape,
                    children: children.len(),
                    depth,
                    reduce: scope.substitution().is_some(),
                });
                while let Some(node) = children.pop() {
                    work.push(Work::Visit {
                        node,
                        scope: scope.clone(),
                        depth: depth + 1,
                    });
                }
            }
            Work::Finish {
                mut shape,
                children,
                depth,
                reduce,
            } => {
                let mut values = results.drain(results.len() - children..);
                shape.for_each_child_mut(|child| {
                    *child = values
                        .next()
                        .expect("each child has one substitution result");
                });
                debug_assert!(values.next().is_none());
                drop(values);
                if let Type::Array { size: Some(length), .. } = shape.as_mut() {
                    length.normalize()?;
                }
                match if reduce {
                    reduce_application(*shape)
                } else {
                    Application::Ready(*shape)
                } {
                    Application::Ready(ty) => results.push(ty),
                    Application::Substitute(ty, substitution) => work.push(Work::Visit {
                        node: Node::Owned(Box::new(ty)),
                        scope: Scope::Owned(Rc::new(substitution)),
                        depth: depth + 1,
                    }),
                }
            }
        }
    }
    debug_assert_eq!(results.len(), 1);
    Ok(results.pop().expect("the root has one substitution result"))
}

/// Iteratively replace unshadowed `EqTerm::Var("Self")` in every `Type::Eq`
/// contained within `ty` with `replacement` (used when `Self` was substituted
/// by an anonymous skolem `Type::Var` whose source name is known at the call
/// site, e.g. `Q.relate(...)` in `bounded_static_call`).
pub(crate) fn substitute_self_in_eq_types(ty: &mut Type, replacement: &Text) {
    let mut stack = vec![ty];
    while let Some(node) = stack.pop() {
        if let Type::Eq { lhs, rhs, .. } = node {
            substitute_self_in_eq_term(lhs, replacement);
            substitute_self_in_eq_term(rhs, replacement);
        }
        node.for_each_child_mut(|child| stack.push(child));
    }
}

fn eq_term_name_for_type(ty: &Type) -> Option<Text> {
    match ty {
        Type::Generic { name, args } if args.is_empty() => Some(name.clone()),
        Type::Named { path, args } if args.is_empty() => {
            path.as_ident().map(|ident| ident.name.clone())
        }
        _ => None,
    }
}

fn substitute_self_in_eq_term(term: &mut super::EqTerm, replacement: &Text) {
    let mut stack = vec![term];
    while let Some(node) = stack.pop() {
        match node {
            super::EqTerm::Var(name) if name.as_str() == "Self" => {
                *name = replacement.clone();
            }
            super::EqTerm::App { func, args } => {
                for arg in args.iter_mut().rev() {
                    stack.push(arg);
                }
                stack.push(func);
            }
            super::EqTerm::Lambda { param, body } => {
                if param.as_str() != "Self" {
                    stack.push(body);
                }
            }
            super::EqTerm::Proj { pair, .. } | super::EqTerm::Refl(pair) => {
                stack.push(pair);
            }
            super::EqTerm::J {
                proof,
                motive,
                base,
            } => {
                stack.push(base);
                stack.push(motive);
                stack.push(proof);
            }
            super::EqTerm::Var(_)
            | super::EqTerm::Const(_)
            | super::EqTerm::Type(_)
            | super::EqTerm::Param { .. } => {}
        }
    }
}

fn apply_node_metadata(
    ty: &mut Type,
    scope: &Scope<'_>,
    renamed: Option<List<TypeVar>>,
) -> Result<(), Text> {
    let substitution = scope.substitution();
    match ty {
        Type::Exists { var, .. } => *var = renamed.expect("existential binder")[0],
        Type::Forall { vars, .. } => *vars = renamed.expect("universal binders"),
        Type::RecordField { level, .. }
        | Type::Universe { level }
        | Type::Inductive {
            universe: level, ..
        } => {
            if let Some(substitution) = substitution {
                *level = substitution.universes.apply(level)?;
            }
        }
        Type::ExtensibleRecord { row_var, .. } => {
            if let Some(Type::Var(replacement)) = row_var.and_then(|v| substitution?.get(&v)) {
                *row_var = Some(*replacement);
            }
        }
        Type::Eq { lhs, rhs, .. } => {
            let self_target = match scope {
                Scope::SelfReplacement(receiver) => eq_term_name_for_type(receiver),
                Scope::Names(names, _, _) => {
                    names.get(&Text::from("Self")).and_then(eq_term_name_for_type)
                }
                Scope::ScopedNames(names, _, _) => {
                    names.get(&Text::from("Self")).and_then(eq_term_name_for_type)
                }
                Scope::Borrowed(_) | Scope::Owned(_) => None,
            };
            if let Some(replacement) = self_target {
                substitute_self_in_eq_term(lhs, &replacement);
                substitute_self_in_eq_term(rhs, &replacement);
            }
        }
        _ => {}
    }
    Ok(())
}

enum Application {
    Ready(Type),
    Substitute(Type, Substitution),
}

fn reduce_application(ty: Type) -> Application {
    let Type::TypeApp { constructor, args } = ty else {
        return Application::Ready(ty);
    };
    let parameters = match &*constructor {
        Type::Named { args, .. } => Some(args),
        Type::Generic { name, args } if !name.as_str().starts_with("::") => Some(args),
        _ => None,
    };
    if let Some(parameters) = parameters {
        let mut substitution = Substitution::new();
        for (parameter, argument) in parameters.iter().zip(args.iter()) {
            if let Type::Var(variable) = parameter {
                substitution.insert(*variable, argument.clone());
            }
        }
        if !substitution.is_empty() {
            return Application::Substitute(*constructor, substitution);
        }
        if args.is_empty() {
            return Application::Ready(*constructor);
        }
    }
    Application::Ready(Type::TypeApp { constructor, args })
}
