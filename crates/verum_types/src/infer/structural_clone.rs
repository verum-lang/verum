//! Structural resource operations use the declared layout of each owned component.
use super::TypeChecker;
use crate::{Result, TypeError, context::{OverwriteProjection, ReferentOverwrite}, ty::{Type, TypeVar}};
use verum_ast::Span;
use verum_common::{List, ResourceDiscipline, Set, Text, well_known_types::RuntimeCopyStorage};

#[cfg(test)]
#[path = "../../tests/unit/structural_storage_clone.rs"]
mod tests;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum StructuralUse {
    CopyWitness,
    Clone,
    Overwrite,
}

impl TypeChecker {
    pub(super) fn declared_linear_obligation(&self, ty: &Type, span: Span) -> Result<Option<bool>> {
        if !matches!(ty, Type::Var(_) | Type::Named { .. } | Type::Generic { .. } | Type::Tuple(_)
            | Type::Record(_) | Type::Variant(_) | Type::ExtensibleRecord { .. } | Type::Array { .. }
            | Type::Refined { .. } | Type::Ownership { .. } | Type::CapabilityRestricted { .. }) {
            return Ok(Some(false));
        }
        let value = self.unifier.try_apply(ty, span)?;
        Ok(self.contains_declared_linear(&value))
    }

    /// Dropping an anonymous result owes the same consumption as binding it.
    pub(super) fn check_discarded_linear_result(&self, ty: &Type, span: Span) -> Result<()> {
        match self.declared_linear_obligation(ty, span)? {
            Some(false) => Ok(()),
            Some(true) => Err(TypeError::LinearNotConsumed {
                name: self.unifier.try_apply(ty, span)?.to_string().into(),
                binding_span: span,
                scope_end: span,
            }),
            None => Err(TypeError::OtherWithCodeSpanned {
                code: "E303".into(),
                msg: "cannot establish the consumption obligation within the type layout limit".into(),
                span,
            }),
        }
    }

    pub(super) fn check_structural_clone(&self, ty: &Type, span: Span) -> Result<()> {
        self.check_resource_layout(ty, StructuralUse::Clone, None, None)
            .map_err(|reason| TypeError::OtherWithCodeSpanned {
                code: "E400".into(),
                msg: format!("No implicit clone for `{ty}`: {reason}").into(),
                span,
            })
    }

    fn indexed_list_field_element(&self, owner: &Type, fields: &[Text], span: Span) -> Option<Type> {
        let mut field = owner.clone();
        for name in fields {
            let record = self.place_reference_head(&field, span).ok()?;
            if record.reference_parts().is_some() {
                return None;
            }
            field = self.lookup_field_type(&record, name)?;
        }
        self.declared_list_element(&self.unifier.apply(&field))
    }

    fn overwritten_value_type(&self, write: &ReferentOverwrite, span: Span) -> Option<Type> {
        let mut field = self.unifier.apply(&write.owner);
        let fields = match &write.projection {
            OverwriteProjection::WholeReceiver => return Some(field),
            OverwriteProjection::IndexedElement => {
                if let Some(element) = self.declared_list_element(&field) {
                    return Some(element);
                }
                return self.protocol_checker.read().resolve_index_protocol(&field)
                    .map(|selected| self.unifier.apply(&selected.output));
            }
            OverwriteProjection::IndexedListField(fields) => {
                return self.indexed_list_field_element(&field, fields, span);
            }
            OverwriteProjection::Fields(fields) => fields,
        };
        let head = self.place_reference_head(&field, span).ok()?;
        let (referent, true, _) = head.reference_parts()? else { return None };
        field = referent.clone();
        for (index, name) in fields.iter().enumerate() {
            if index > 0 {
                let head = self.place_reference_head(&field, span).ok()?;
                field = match head.reference_parts() {
                    Some((referent, true, _)) => referent.clone(),
                    Some(_) => return None,
                    None => head,
                };
            }
            field = self.lookup_field_type(&field, name)?;
        }
        Some(self.unifier.apply(&field))
    }

    pub(super) fn check_instantiated_referent_overwrite(
        &self,
        write: &ReferentOverwrite,
        span: Span,
    ) -> Result<()> {
        let field = self.overwritten_value_type(write, span).ok_or_else(|| {
            TypeError::OtherWithCodeSpanned {
                code: "E310".into(),
                msg: "cannot establish the type of the selected value to overwrite".into(),
                span,
            }
        })?;
        let permitted = self.source_type_registration.referent_overwrites.iter().find(|outer|
            outer.place == span && outer.forwarded.is_some() && outer.forwarded == write.source
                && outer.projection == write.projection
                && self.unifier.apply(&outer.owner) == self.unifier.apply(&write.owner)
                && self.borrow_tracker.current_closure_id().is_none())
            .map(|outer| outer.owner.free_vars().into_iter().filter(|v| self.unifier.is_rigid(*v)).collect());
        self.check_overwrite_layout(&field, permitted.as_ref(), span)
    }

    pub(super) fn check_referent_overwrite(&self, ty: &Type, span: Span) -> Result<()> {
        // A generic body can defer only the exact declared input field whose
        // old value the selected callable checks after substitution. Concrete
        // linear components are rejected even inside an open declaration.
        let ty = self.unifier.apply(ty);
        let permitted = self
            .source_type_registration
            .referent_overwrites
            .iter()
            .filter(|_| self.borrow_tracker.current_closure_id().is_none())
            .find(|write| {
                write.forwarded.is_none() && write.place == span && self.overwritten_value_type(write, span).as_ref() == Some(&ty)
            })
            .map(|write| {
                write
                    .owner
                    .free_vars()
                    .into_iter()
                    .filter(|var| self.unifier.is_rigid(*var))
                    .collect::<Set<_>>()
            });
        self.check_overwrite_layout(&ty, permitted.as_ref(), span)
    }

    fn check_overwrite_layout(
        &self,
        ty: &Type,
        permitted: Option<&Set<TypeVar>>,
        span: Span,
    ) -> Result<()> {
        self.check_resource_layout(ty, StructuralUse::Overwrite, permitted, None)
            .map_err(|reason| TypeError::OtherWithCodeSpanned {
                code: "E310".into(),
                msg: format!("cannot overwrite `{ty}`: {reason}").into(),
                span,
            })
    }

    pub(super) fn check_resource_layout(
        &self, ty: &Type, operation: StructuralUse, permitted: Option<&Set<TypeVar>>,
        mut copy_owners: Option<&mut List<(Type, Text)>>,
    ) -> std::result::Result<(), Text> {
        // Consume expanded components instead of recursively cloning a subtree
        // at each edge. Bound both expansion depth and total work, including
        // cycles and nonregular generic declarations.
        let mut pending = List::from_iter([(ty.clone(), 0usize)]);
        let mut enclosing_storage: List<(usize, RuntimeCopyStorage, List<Type>)> = List::new();
        let mut remaining = 4096usize;
        while let Some((ty, depth)) = pending.pop() {
            if depth >= 64 || remaining == 0 {
                return Err(Text::from("resource layout exceeds the finite declaration boundary"));
            }
            remaining -= 1;
            while enclosing_storage.last().is_some_and(|(ancestor, _, _)| *ancestor >= depth) {
                enclosing_storage.pop();
            }
            let mut enqueue = |component| {
                if pending.len() >= remaining {
                    return Err(Text::from("resource layout exceeds the finite declaration boundary"));
                }
                pending.push((component, depth + 1));
                Ok(())
            };
            match ty {
                Type::Var(var) if permitted.is_some_and(|vars| vars.contains(&var)) => {}
                Type::Text if operation == StructuralUse::CopyWitness => {
                    return Err("Text owns a backing buffer and requires its declared Clone".into());
                }
                Type::Unit
                | Type::Never
                | Type::Bool
                | Type::Int
                | Type::Float
                | Type::Char
                | Type::Text
                | Type::Reference { mutable: false, .. }
                | Type::CheckedReference { mutable: false, .. } => {}
                Type::Pointer { .. } | Type::VolatilePointer { .. } | Type::UnsafeReference { mutable: false, .. }
                    if operation == StructuralUse::CopyWitness => {}
                Type::Reference { .. } | Type::CheckedReference { .. } | Type::UnsafeReference { .. }
                | Type::Pointer { .. } | Type::VolatilePointer { .. } | Type::Function { .. }
                | Type::Universe { .. }
                    if operation == StructuralUse::Overwrite => {}
                Type::Record(fields) | Type::Variant(fields) => {
                    for field in fields.into_values() {
                        enqueue(field)?;
                    }
                }
                Type::Tuple(items) => {
                    for item in items {
                        enqueue(item)?;
                    }
                }
                Type::Array { element, .. } | Type::Refined { base: element, .. } => {
                    enqueue(*element)?
                }
                Type::Named { .. } | Type::Generic { .. } => {
                    if self.has_registered_scalar_storage(&ty) {
                        continue;
                    }
                    let (name, args) = self.conversion_nominal_head(&ty).expect("nominal type");
                    let key = if name.contains(".") {
                        name
                    } else if let Some((declaration, owner)) =
                        self.declaring_source_type_declaration(&name)
                    {
                        format!("{owner}.{}", declaration.name.name).into()
                    } else if let Some((_, key)) = self.lookup_type_mount_scoped_with_key(&name, "")
                    {
                        key
                    } else if self.current_module_declared_types.contains(name.as_str()) {
                        self.declared_type_key(name.as_str())
                    } else {
                        name
                    };
                    let discipline = self.declared_resource_discipline(&key);
                    if operation == StructuralUse::Overwrite && discipline == ResourceDiscipline::Linear {
                        return Err(format!("linear value `{key}` must be consumed exactly once").into());
                    }
                    if discipline == ResourceDiscipline::Unknown
                        || (operation != StructuralUse::Overwrite && discipline != ResourceDiscipline::Unrestricted) {
                        return Err(format!("`{key}` has {discipline:?} resource discipline").into());
                    }
                    if let Some(owners) = copy_owners.as_deref_mut() {
                        owners.push((ty.clone(), key.clone()));
                    }
                    if let Some(carrier) = self.declared_runtime_storage_carrier(&key) {
                        if carrier.retained_storage_parameters().len() != args.len() {
                            return Err(format!("storage argument count does not match `{key}`").into());
                        }
                        let owned = carrier.owned_storage_parameters();
                        let backing = carrier.runtime_copy_storage().filter(|_| !owned.is_empty());
                        if let Some(storage) = backing {
                            // An identical allocation on this path closes the
                            // induction. Sibling payloads still need checking.
                            if enclosing_storage.iter().any(|(_, kind, applied)|
                                *kind == storage && applied.as_slice() == args) {
                                continue;
                            }
                            enclosing_storage.push((depth, storage, args.iter().cloned().collect()));
                        }
                        if operation == StructuralUse::Overwrite || backing.is_some() {
                            for &position in owned {
                                enqueue(args[position].clone())?;
                            }
                            if operation == StructuralUse::Clone {
                                continue;
                            }
                        }
                    }
                    let lookup_layout = |lookup_key: &Text| {
                        let fields: Text = format!("__struct_fields_{lookup_key}").into();
                        self.ctx
                            .lookup_type(&fields)
                            .or_else(|| {
                                self.ctx
                                    .lookup_type(&format!("__newtype_inner_{lookup_key}"))
                            })
                            .or_else(|| {
                                self.ctx
                                    .lookup_type(&format!("__tuple_fields_{lookup_key}"))
                            })
                            .or_else(|| self.ctx.type_aliases.get(lookup_key))
                            .or_else(|| self.ctx.lookup_type(lookup_key))
                    };
                    let (layout_key, layout) = if let Some(layout) = lookup_layout(&key) {
                        (key.clone(), layout)
                    } else if let Some(bare_key) = self.core_metadata.as_ref().and_then(|metadata| {
                        let desc = Self::metadata_type_with_declaring_key(metadata, &key)?;
                        let simple_owner = metadata.nominal_declaring_key_for(desc.name.as_str())?;
                        (simple_owner == key).then(|| desc.name.clone())
                    }) && let Some(layout) = lookup_layout(&bare_key)
                    {
                        (bare_key, layout)
                    } else {
                        return Err(Text::from(format!("layout of `{key}` is unavailable")));
                    };
                    let instantiated = self.substitute_with_params(&layout_key, layout, args);
                    if instantiated == ty {
                        return Err(format!("layout of `{key}` is opaque").into());
                    }
                    enqueue(instantiated)?;
                }
                _ => return Err(match operation {
                    StructuralUse::CopyWitness => format!("cannot prove that component `{ty}` permits implicit duplication").into(),
                    StructuralUse::Clone => format!("component `{ty}` requires a declared clone").into(),
                    StructuralUse::Overwrite => format!("cannot establish that component `{ty}` may be discarded").into(),
                }),
            }
        }
        Ok(())
    }
}

/// Track writes directly rooted at the lexical receiver across statement blocks.
/// An unrecognized place or nested callable retains its ordinary body check.
pub(super) fn receiver_writes(
    checker: &TypeChecker,
    receiver: &Type,
    function: &verum_ast::FunctionDecl,
) -> List<(Span, OverwriteProjection)> {
    use verum_ast::{Block, Expr, ExprKind, FunctionParamKind, PathSegment, StmtKind, UnOp, decl::FunctionBody};
    enum Scope<'a> { Expr(&'a Expr), Block(&'a Block) }
    if !matches!(function.params.first().map(|parameter| &parameter.kind),
        Some(FunctionParamKind::SelfRefMut | FunctionParamKind::SelfRefCheckedMut | FunctionParamKind::SelfRefUnsafeMut))
    { return List::new(); }
    let first = match &function.body {
        Some(FunctionBody::Block(block)) => Scope::Block(block),
        Some(FunctionBody::Expr(expr)) => Scope::Expr(expr),
        None => return List::new(),
    };
    let mut pending = List::from_single(first);
    let mut writes = List::new();
    let mut remaining = 4096usize;
    while let Some(scope) = pending.pop() {
        let Some(rest) = remaining.checked_sub(1) else { return List::new(); };
        remaining = rest;
        match scope {
            Scope::Block(block) => {
                if block.stmts.len() > remaining { return List::new(); }
                pending.extend(block.stmts.iter().filter_map(|statement| match &statement.kind {
                    StmtKind::Expr { expr, .. } => Some(Scope::Expr(expr)),
                    _ => None,
                }));
                pending.extend(block.expr.as_deref().map(Scope::Expr));
            }
            Scope::Expr(expr) => match &expr.kind {
                ExprKind::Binary { op, left, .. } if op.is_assignment() => {
                    let (base, projection) = match &left.kind {
                        ExprKind::Unary { op: UnOp::Deref, expr } => (expr.as_ref(), OverwriteProjection::WholeReceiver),
                        ExprKind::Index { expr, .. } => {
                            let mut owner = expr.as_ref();
                            let mut fields = List::new();
                            while let ExprKind::Field { expr: parent, field } = &owner.kind {
                                let Some(rest) = remaining.checked_sub(1) else { return List::new() };
                                remaining = rest;
                                fields.push(field.name.clone());
                                owner = parent;
                            }
                            let projection = if fields.is_empty() {
                                OverwriteProjection::IndexedElement
                            } else {
                                fields.reverse();
                                // Record an obligation only for canonical List storage proved
                                // on the source receiver. Other indexed fields keep the body check.
                                if checker.indexed_list_field_element(receiver, &fields, left.span).is_none() {
                                    continue;
                                }
                                OverwriteProjection::IndexedListField(fields)
                            };
                            (owner, projection)
                        }
                        _ => continue,
                    };
                    if let ExprKind::Path(path) = &base.kind
                        && matches!(path.segments.as_slice(), [PathSegment::SelfValue]) {
                        writes.push((left.span, projection));
                    }
                }
                ExprKind::Block(block) | ExprKind::Loop { body: block, .. }
                | ExprKind::While { body: block, .. } | ExprKind::For { body: block, .. } =>
                    pending.push(Scope::Block(block)),
                ExprKind::If { then_branch, else_branch, .. } => {
                    pending.push(Scope::Block(then_branch));
                    pending.extend(else_branch.as_deref().map(Scope::Expr));
                }
                ExprKind::Match { arms, .. } => {
                    if arms.len() > remaining { return List::new(); }
                    pending.extend(arms.iter().map(|arm| Scope::Expr(&arm.body)));
                }
                _ => {}
            },
        }
        if pending.len() > remaining { return List::new(); }
    }
    writes
}

fn direct_overwrite_call(function: &verum_ast::FunctionDecl) -> Option<&verum_ast::Expr> {
    use verum_ast::{ExprKind, StmtKind, decl::FunctionBody};
    if !super::callable_properties::has_explicit_source_semantics(function) {
        return None;
    }
    let expression = match function.body.as_ref()? {
        FunctionBody::Expr(value) => value,
        FunctionBody::Block(block) => match (block.stmts.as_slice(), block.expr.as_deref()) {
            ([], Some(value)) => value,
            ([statement], None) if statement.attributes.is_empty() => match &statement.kind {
                StmtKind::Expr { expr, .. } => expr,
                _ => return None,
            },
            _ => return None,
        },
    };
    matches!(expression.kind, ExprKind::MethodCall { .. } | ExprKind::Call { .. }).then_some(expression)
}

fn local_nominal_name(ty: &verum_ast::Type) -> Option<&Text> {
    use verum_ast::TypeKind;
    let head = match &ty.kind { TypeKind::Generic { base, .. } => base.as_ref(), _ => ty };
    let TypeKind::Path(path) = &head.kind else { return None };
    Some(&path.as_ident()?.name)
}

/// Require a unique local owner and inherent method. A mounted namesake or
/// a protocol implementation cannot discharge a callee's private obligation.
fn local_overwrite_method<'a>(
    checker: &TypeChecker,
    items: &'a [verum_ast::Item],
    owner: &Text,
    method: &Text,
    remaining: &mut usize,
) -> Option<&'a verum_ast::FunctionDecl> {
    use verum_ast::{ItemKind, decl::{ImplItemKind, ImplKind}};
    let mut declared = false;
    let mut selected = None;
    for item in items.iter().filter(|item| checker.cfg_evaluator.should_include_item(item)) {
        match &item.kind {
            ItemKind::Type(declaration) if declaration.name.name == *owner => {
                if declared { return None; }
                declared = true;
            }
            ItemKind::Impl(implementation) => {
                let ImplKind::Inherent(subject) = &implementation.kind else { continue };
                if local_nominal_name(subject) != Some(owner) { continue; }
                *remaining = remaining.checked_sub(implementation.items.len())?;
                for member in &implementation.items {
                    if let ImplItemKind::Function(function) = &member.kind
                        && function.name.name == *method && checker.cfg_evaluator.should_include(&member.attributes)
                        && selected.replace(function).is_some()
                    { return None; }
                }
            }
            _ => {}
        }
    }
    declared.then_some(selected).flatten()
}

/// A direct source wrapper forwards the selected callee's overwrite
/// obligation to the caller. Compose the argument permutation at each step
/// and retain the original checked owner for substitution at the outer call.
pub(super) fn forwarded_overwrites(
    checker: &TypeChecker,
    scheme: &crate::context::TypeScheme,
    function: &verum_ast::FunctionDecl,
) -> List<ReferentOverwrite> {
    use super::callable_properties::forwarded_parameter_index;
    use verum_ast::{ExprKind, FunctionParamKind, ItemKind, TypeKind};

    let Type::Function { params, .. } = &scheme.ty else { return List::new() };
    if scheme.impl_self_type.is_some() || scheme.vars.is_empty() || params.len() != function.params.len()
        || !params.iter().any(|ty| ty.reference_parts().is_some_and(|(_, mutable, _)| mutable))
    { return List::new(); }
    let Some(entry) = direct_overwrite_call(function) else { return List::new() };
    let owner = &checker.current_module_path;
    checker.with_declaring_source_items(owner, |items| -> Option<_> {
        let mut current = function;
        let mut call = entry;
        let mut arguments: List<usize> = (0..params.len()).collect();
        let mut first_callee = None;
        let mut visited = Set::new();
        let mut budget = 8192usize;
        loop {
            let arity = match &call.kind {
                ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. } => args.len(),
                _ => return None,
            };
            // The lexical binding lookup scans the current formals for each
            // actual. Charge both that work and each search of the source file.
            let binding_work = arity.checked_add(1)?.checked_mul(current.params.len().max(1))?;
            budget = budget.checked_sub(items.len().checked_add(binding_work)?)?;
            match &call.kind {
                ExprKind::Call { func, args, type_args } if type_args.is_empty() => {
                    let ExprKind::Path(path) = &func.kind else { return None };
                    let name = &path.as_ident()?.name;
                    if forwarded_parameter_index(current, func).is_some() { return None; }
                    let mut matching = items.iter().filter(|item| checker.cfg_evaluator.should_include_item(item))
                        .filter_map(|item| match &item.kind {
                            ItemKind::Function(declaration) if declaration.name.name == *name => Some(declaration),
                            _ => None,
                        });
                    let target = matching.next()?;
                    if matching.next().is_some() || args.len() != target.params.len()
                        || !visited.insert(target.name.name.clone())
                    { return None; }
                    arguments = args.iter().map(|arg|
                        arguments.get(forwarded_parameter_index(current, arg)?).copied()
                    ).collect::<Option<_>>()?;
                    first_callee.get_or_insert(target);
                    current = target;
                    call = direct_overwrite_call(current)?;
                }
                ExprKind::MethodCall { receiver, method, args, type_args } if type_args.is_empty() => {
                    if args.iter().any(|arg| forwarded_parameter_index(current, arg).is_none()) { return None; }
                    let index = forwarded_parameter_index(current, receiver)?;
                    let FunctionParamKind::Regular { ty, .. } = &current.params.get(index)?.kind else { return None };
                    let TypeKind::Reference { mutable: true, inner } = &ty.kind else { return None };
                    let name = local_nominal_name(inner)?;
                    let (storage, true, _) = params.get(*arguments.get(index)?)?.reference_parts()? else { return None };
                    let actual_name = checker.get_type_name(storage)?;
                    if actual_name != *name && actual_name.as_str() != format!("{owner}.{name}") { return None; }
                    let target = local_overwrite_method(checker, items, name, &method.name, &mut budget)?;
                    if target.params.len() != args.len() + 1 { return None; }
                    let source = scheme.callable_source.clone()?;
                    let selected = (owner.clone(), verum_common::Shared::new(first_callee.unwrap_or(target).clone()));
                    let place = match &entry.kind { ExprKind::Call { func, .. } => func.span, _ => entry.span };
                    return Some(receiver_writes(checker, storage, target).into_iter().map(|(_, projection)|
                        ReferentOverwrite {
                            place, owner: storage.clone(), projection,
                            source: Some(source.clone()), forwarded: Some(selected.clone()),
                        }
                    ).collect());
                }
                _ => return None,
            }
        }
    }).flatten().unwrap_or_default()
}
