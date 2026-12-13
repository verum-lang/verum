//! Function values keep the same source declaration before and after emission.
use super::{CodegenError, CodegenErrorKind, CodegenResult, FunctionInfo, VbcCodegen};
use crate::{module::{FunctionDescriptor, FunctionId}, types::{StringId, TypeRef}};
use verum_ast::{Expr, ExprKind};
use verum_common::{List, Set, Text};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) enum FunctionValueScope {
    Module(Option<StringId>),
    Callable(FunctionId),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct FunctionValueFamily {
    scope: FunctionValueScope,
    name: Text,
}

pub(super) struct StaticMethodValue {
    pub(super) entry: FunctionId,
    pub(super) lexical_types: Vec<TypeRef>,
    pub(super) signature: TypeRef,
}

pub(super) struct BoundMethodValue {
    pub(super) signature: TypeRef,
    pub(super) receiver: TypeRef,
    pub(super) mutable_receiver: bool,
    pub(super) target: verum_ast::expr::ResolvedCallTarget,
}

impl BoundMethodValue {
    pub(super) fn needs_local_cell(&self) -> bool {
        self.mutable_receiver && !matches!(self.receiver, TypeRef::Reference { .. })
    }
}

impl VbcCodegen {
    pub(super) fn is_produced_member_value(&self, expr: &Expr, expected: Option<&TypeRef>) -> bool {
        let expr = Self::normalized_place(expr);
        // A type property produces its result. The field spelling of a
        // query such as `(&Int).name` does not borrow a field of an owner.
        self.is_declared_unit_constructor_value(expr)
            || self.type_property_result(expr).is_some()
            || matches!(&expr.kind, ExprKind::Field { expr: base, field }
                if self.bound_method_value(base, field.as_str(), expected).is_ok_and(|value| value.is_some()))
    }

    /// Binding an instance keeps a concrete declaration for the captured value
    /// and removes precisely the implicit receiver from its callable signature.
    pub(super) fn bound_method_value(
        &self, base: &Expr, field: &str, expected: Option<&TypeRef>,
    ) -> CodegenResult<Option<BoundMethodValue>> {
        if self.declaration_property_operand(base).is_some() { return Ok(None); }
        let Some(capture) = self.projection_operand_declaration(base) else { return Ok(None); };
        let owner = crate::receiver_methods::pointee(&capture);
        let Some(descriptor) = owner.base_type_id().and_then(|id| self.type_by_id(id)) else { return Ok(None); };
        if descriptor.fields.iter().any(|member|
            self.ctx.strings.get(member.name.0 as usize).is_some_and(|name| name == field)) {
            return Ok(None);
        }
        let Some(name) = self.type_declaration_identity(descriptor) else { return Ok(None); };
        let Some(family) = self.registered_receiver_method(&name, field) else { return Ok(None); };
        let invalid = || CodegenError::with_span(CodegenErrorKind::InvalidSourceSignature(
            format!("cannot bind instance method `{family}` to the declared receiver and callable type")), base.span);
        if matches!(expected, Some(TypeRef::Rank2Function { .. })) { return Err(invalid()); }
        let expected = expected.filter(|ty| matches!(ty, TypeRef::Function { .. } | TypeRef::Rank2Function { .. }));
        let mut selected = None;
        let mut found_member = false;
        for function in self.receiver_implementations(&family) {
            let Some(descriptor) = self.declared_callable_descriptors.get(&function.id) else { continue; };
            let Some(declaration) = &descriptor.source_signature else { continue; };
            if !declaration.is_method() || declaration.name.as_str() != field { continue; }
            found_member = true;
            let Some(TypeRef::Function { is_async, params, return_type, contexts }) = &function.callable_signature else { continue; };
            let Some((self_formal, ordinary)) = params.split_first() else { continue; };
            let mut bindings = crate::mono::TypeSubstitution::empty();
            if !self.bind_source_declaration(crate::receiver_methods::pointee(self_formal), owner, &mut bindings) { continue; }
            let signature = TypeRef::Function {
                is_async: *is_async, params: ordinary.to_vec(), return_type: return_type.clone(), contexts: contexts.clone(),
            };
            if let Some(TypeRef::Function { is_async: expected_async, params: inputs, return_type: output, contexts: required }) = expected {
                if (*is_async && !expected_async) || ordinary.len() != inputs.len() || contexts != required
                    || !ordinary.iter().zip(inputs).all(|(param, actual)| self.bind_source_declaration(param, actual, &mut bindings))
                    || !self.bind_source_declaration(return_type, output, &mut bindings) { continue; }
            }
            if function.type_param_ids.iter().any(|param| bindings.get(*param).is_none()) { continue; }
            let signature = bindings.apply(&signature).map_err(|_| invalid())?;
            let origin = descriptor.origin_module.and_then(|id| self.ctx.strings.get(id.0 as usize)).cloned();
            let source = origin.map(|origin| (origin.into(), declaration.span));
            let target = verum_ast::expr::ResolvedCallTarget::StaticCall {
                qualified_name: family.as_str().into(), source_method: source,
                type_prefix_receiver: false, resolver_pinned: false,
            };
            if selected.is_some() { return Err(invalid()); }
            let mutable_receiver = matches!(self_formal, TypeRef::Reference { mutability: crate::types::Mutability::Mutable, .. });
            selected = Some(BoundMethodValue { signature, receiver: capture.clone(), mutable_receiver, target });
        }
        if selected.is_none() && found_member { return Err(invalid()); }
        Ok(selected)
    }


    /// A type-qualified method value keeps the implementation's binders,
    /// including those absent from the callback's argument and result types.
    pub(super) fn static_method_value(
        &self, base: &Expr, member: &str, expected: Option<&TypeRef>,
    ) -> CodegenResult<Option<StaticMethodValue>> {
        let Some(source) = self.declaration_property_operand(base) else { return Ok(None) };
        let Some(owner) = self.source_type_in_current_scope(&source) else { return Ok(None) };
        let expected = expected.filter(|ty| matches!(ty, TypeRef::Function { .. } | TypeRef::Rank2Function { .. }));
        let arity = expected.and_then(|ty| match ty {
            TypeRef::Function { params, .. } | TypeRef::Rank2Function { params, .. } => Some(params.len()),
            _ => None,
        });
        let Some((function, owner)) = self.declared_static_receiver_method(&owner, member, arity)? else { return Ok(None); };
        let invalid = || CodegenError::with_span(CodegenErrorKind::InvalidSourceSignature(
            format!("cannot instantiate static method value `{member}` for its declared owner and callable type")), base.span);
        let signature = function.callable_signature.as_ref().ok_or_else(invalid)?;
        let mut bindings = crate::mono::TypeSubstitution::empty();
        if self.bind_static_receiver_declaration(function, &owner, &mut bindings).is_none()
            || expected.is_some_and(|ty| !self.bind_source_declaration(signature, ty, &mut bindings))
        { return Err(invalid()); }
        let lexical_types = function.type_param_ids.iter().map(|id| bindings.get(*id).cloned())
            .collect::<Option<_>>().ok_or_else(invalid)?;
        let signature = bindings.apply(signature).map_err(|_| invalid())?;
        Ok(Some(StaticMethodValue { entry: function.id, lexical_types, signature }))
    }

    /// Resolve a nested function declared directly inside `parent_id` by its
    /// retained source name and parameter count, bypassing ambient bare-name
    /// and bare-parent mangled slots.
    pub(super) fn lookup_direct_nested_callable(
        &self,
        parent_id: FunctionId,
        name: &str,
        arity: usize,
    ) -> Option<(String, FunctionInfo)> {
        let family = FunctionValueFamily {
            scope: FunctionValueScope::Callable(parent_id),
            name: name.into(),
        };
        let ids = self.declared_function_value_families.get(&family)?;
        for id in ids {
            let Some(declaration) = self.declared_callable_descriptors.get(id) else {
                continue;
            };
            let Some(key) = self.ctx.strings.get(declaration.name.0 as usize) else {
                continue;
            };
            let info = self
                .ctx
                .lookup_function_with_arity(key, arity)
                .filter(|info| info.id == *id)
                .or_else(|| self.ctx.lookup_function_by_id(*id));
            if let Some(info) = info
                && info.param_count == arity
            {
                return Some((key.clone(), info.clone()));
            }
        }
        None
    }

    /// Resolve a lexically enclosing nested function by walking
    /// `current_source_callable_parent` up its retained `lexical_parent` chain.
    ///
    /// When `arity` is `Some(argc)`, prefers an exact/admitted arity match in
    /// the innermost enclosing scope that declares `name`, falling back to a
    /// unique declaration in that scope so wrong-arity calls report an arity
    /// error rather than silently jumping to an outer or global binding.
    pub(super) fn lookup_lexical_nested_callable(
        &self,
        name: &str,
        arity: Option<usize>,
    ) -> Option<(String, FunctionInfo)> {
        let mut parent = self.current_source_callable_parent;
        let mut visited = Set::new();
        while let Some(parent_id) = parent {
            if !visited.insert(parent_id) || visited.len() > crate::types::MAX_TYPE_REF_DEPTH {
                break;
            }
            let family = FunctionValueFamily {
                scope: FunctionValueScope::Callable(parent_id),
                name: name.into(),
            };
            if let Some(ids) = self.declared_function_value_families.get(&family) {
                let mut exact = None;
                let mut fallback = None;
                let mut candidate_count = 0usize;
                for id in ids {
                    let Some(declaration) = self.declared_callable_descriptors.get(id) else {
                        continue;
                    };
                    let Some(key) = self.ctx.strings.get(declaration.name.0 as usize) else {
                        continue;
                    };
                    let info = match arity {
                        Some(argc) => self
                            .ctx
                            .lookup_function_with_arity(key, argc)
                            .filter(|info| info.id == *id)
                            .or_else(|| self.ctx.lookup_function_by_id(*id)),
                        None => self
                            .ctx
                            .lookup_function(key)
                            .filter(|info| info.id == *id)
                            .or_else(|| self.ctx.lookup_function_by_id(*id)),
                    };
                    let Some(info) = info else {
                        continue;
                    };
                    candidate_count += 1;
                    if arity.is_none_or(|argc| self.ctx.arity_admits(key, info, argc)) {
                        exact = Some((key.clone(), info.clone()));
                        break;
                    }
                    if fallback.is_none() {
                        fallback = Some((key.clone(), info.clone()));
                    }
                }
                if exact.is_some() {
                    return exact;
                }
                if candidate_count == 1 && fallback.is_some() {
                    return fallback;
                }
            }
            parent = self
                .declared_callable_descriptors
                .get(&parent_id)
                .and_then(|declaration| declaration.declaration_identity.as_ref())
                .and_then(|identity| identity.lexical_parent);
        }
        None
    }

    /// A local value shadows functions. Nested callables are selected by their
    /// retained lexical parent IDs; module functions use the source index.
    /// Neither search consults an ambient bare-name function registration.
    pub(super) fn declared_function_value(&self, expr: &Expr) -> CodegenResult<Option<&FunctionInfo>> {
        let ExprKind::Path(path) = &expr.kind else { return Ok(None); };
        let Some(name) = path.as_ident() else { return Ok(None); };
        let name = name.as_str();
        if self.ctx.lookup_var(name).is_some() { return Ok(None); }
        let mut parent = self.current_source_callable_parent;
        let mut visited = Set::new();
        while let Some(id) = parent {
            if !visited.insert(id) || visited.len() > crate::types::MAX_TYPE_REF_DEPTH {
                return Err(CodegenError::internal("invalid source callable parent chain"));
            }
            let candidates = self.function_value_candidates(&FunctionValueFamily {
                scope: FunctionValueScope::Callable(id), name: name.into(),
            });
            if !candidates.is_empty() { return self.select_function_value(name, candidates); }
            parent = self.declared_callable_descriptors.get(&id)
                .and_then(|declaration| declaration.declaration_identity.as_ref())
                .and_then(|identity| identity.lexical_parent);
        }
        if let Some(primary) = self.ctx.lookup_declared_function(name)
            && self.is_local_function_value(name, primary)
        {
            return self.function_value_family(primary);
        }
        if let Some(selected) = self.source_mounted_value(name) {
            let selected = selected?;
            return if selected.kind == super::source_mounts::SourceValueKind::Callable {
                self.function_value_family(selected.function)
            } else { Ok(None) };
        }
        Ok(None)
    }

    /// The legacy scoped registry also contains mount aliases and synthetic
    /// constructors. Its row alone is not a source function declaration.
    fn is_local_function_value(&self, name: &str, primary: &FunctionInfo) -> bool {
        let Some(declaration) = self.declared_callable_descriptors.get(&primary.id) else { return false; };
        let Some(family) = self.function_value_family_key(declaration) else { return false; };
        let FunctionValueScope::Module(owner) = family.scope else { return false; };
        let owner = owner.and_then(|id| self.ctx.strings.get(id.0 as usize)).map(String::as_str);
        family.name.as_str() == name && owner == self.ctx.lexical_source_scope()
    }

    fn function_value_family(&self, primary: &FunctionInfo) -> CodegenResult<Option<&FunctionInfo>> {
        let family = self.declared_callable_descriptors.get(&primary.id)
            .and_then(|declaration| self.function_value_family_key(declaration))
            .ok_or_else(|| CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
                "selected function value has no declaration-owned forward contract".into())))?;
        self.select_function_value(family.name.as_str(), self.function_value_candidates(&family))
    }

    pub(super) fn function_value_family_key(&self, declaration: &FunctionDescriptor) -> Option<FunctionValueFamily> {
        if declaration.parent_type.is_some() || declaration.source_receiver.is_some() || declaration.is_const { return None; }
        let identity = declaration.declaration_identity.as_ref()?;
        let name = self.ctx.strings.get(identity.source_name.0 as usize)?;
        Some(FunctionValueFamily {
            scope: identity.lexical_parent.map(FunctionValueScope::Callable)
                .unwrap_or(FunctionValueScope::Module(declaration.origin_module)),
            name: name.as_str().into(),
        })
    }

    fn function_value_candidates(&self, family: &FunctionValueFamily) -> List<&FunctionInfo> {
        self.declared_function_value_families.get(family).into_iter().flatten()
            .filter_map(|id| self.declared_callable_descriptors.get(id))
            .filter_map(|declaration| self.ctx.lookup_function_by_id(declaration.id))
            .filter(|function| self.is_function_value(function)).collect()
    }

    fn is_function_value(&self, function: &FunctionInfo) -> bool {
        function.variant_tag.is_none() && function.parent_type_name.is_none() && !function.is_const
    }

    fn select_function_value<'a>(&self, name: &str, candidates: List<&'a FunctionInfo>) -> CodegenResult<Option<&'a FunctionInfo>> {
        if candidates.len() <= 1 { return Ok(candidates.first().copied()); }
        let expected = self.ctx.expected_value_type.as_ref();
        let mut matching = candidates.iter().copied().filter(|function|
            expected.is_some_and(|expected| self.function_value_signature(function, Some(expected)).as_ref() == Some(expected)));
        if let Some(selected) = matching.next() && matching.next().is_none() { return Ok(Some(selected)); }
        Err(CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
            format!("ambiguous declared function value `{name}` requires a callable context"))))
    }

    /// Generic function parameters belong to the selected declaration, never
    /// to coincidentally numbered caller slots. Context must bind every slot.
    pub(super) fn function_value_signature(&self, function: &FunctionInfo, expected: Option<&TypeRef>) -> Option<TypeRef> {
        let signature = function.callable_signature.as_ref()?;
        if function.type_param_ids.is_empty() {
            return super::formal_parameters::resolved(signature, &[], 0).then(|| signature.clone());
        }
        let expected = expected.filter(|ty| matches!(ty, TypeRef::Function { .. } | TypeRef::Rank2Function { .. }))?;
        let mut bindings = crate::mono::TypeSubstitution::empty();
        if !self.bind_source_declaration(signature, expected, &mut bindings)
            || function.type_param_ids.iter().any(|id| bindings.get(*id).is_none()) { return None; }
        bindings.apply(signature).ok()
    }

    /// Infer a stored generic producer from a direct call whose operands
    /// already have declared binding identities. An enclosing result is not
    /// evidence for an unused binder of this separate local.
    pub(super) fn local_function_application(&self, function: &FunctionInfo, args: &[Expr]) -> Option<TypeRef> {
        let signature = function.callable_signature.as_ref()?;
        let TypeRef::Function { params, .. } = signature else { return None };
        if params.len() != args.len() { return None; }
        let mut bindings = crate::mono::TypeSubstitution::empty();
        for (formal, argument) in params.iter().zip(args) {
            let local = self.ctx.lookup_var(Self::named_place_binding(argument)?)?;
            let actual = self.ctx.registers.value_uses.captured_declaration(local)?;
            if !self.bind_callable_operand(formal, &actual, &mut bindings) { return None; }
        }
        if function.type_param_ids.iter().any(|id| bindings.get(*id).is_none()) { return None; }
        let instance = bindings.apply(signature).ok()?;
        self.declared_type_in_scope(&instance).then_some(instance)
    }

    /// Match the callback's bound and the selected function item in their
    /// own declaration scopes. Each may determine arguments of the other,
    /// but only a type already in the caller's scope can cross between them.
    pub(super) fn named_callback_signature(
        &self, function: &FunctionInfo, slot: usize, operand: &Expr,
        bindings: &mut crate::mono::TypeSubstitution,
    ) -> Option<TypeRef> {
        use super::constructor_types::fully_bound;
        use crate::mono::TypeSubstitution;

        let operand = Self::normalized_place(operand);
        if !matches!(operand.kind, ExprKind::Path(_) | ExprKind::Field { .. }) { return None; }
        let bound = self.callable_parameter_bound(function, slot)?;
        let item = self.selected_function_value(operand).ok()??;
        if item.type_param_ids.is_empty() { return None; }
        let signature = item.callable_signature.as_ref()?;
        let mut required = bindings.clone();
        let mut supplied = TypeSubstitution::empty();
        let mut budget = crate::types::MAX_TYPE_REF_NODES;
        loop {
            let before = (required.len(), supplied.len());
            let mut pending = List::from_iter([(bound, signature)]);
            while let Some((wanted, declared)) = pending.pop() {
                budget = budget.checked_sub(1)?;
                if fully_bound(wanted, &required) {
                    let known = required.apply(wanted).ok()?;
                    self.bind_source_declaration(declared, &known, &mut supplied).then_some(())?;
                } else if fully_bound(declared, &supplied) {
                    let known = supplied.apply(declared).ok()?;
                    self.bind_source_declaration(wanted, &known, &mut required).then_some(())?;
                } else if std::mem::discriminant(wanted) == std::mem::discriminant(declared)
                    && !matches!(wanted, TypeRef::Dynamic(_) | TypeRef::Rank2Function { .. })
                {
                    // Local binders inside dyn and rank-2 declarations are rigid.
                    // A completed outer declaration is checked as a whole below.
                    let mut left = List::new();
                    let mut right = List::new();
                    wanted.for_each_child(|part| left.push(part));
                    declared.for_each_child(|part| right.push(part));
                    if left.len() != right.len() { return None; }
                    pending.extend(left.into_iter().zip(right));
                }
            }
            if item.type_param_ids.iter().all(|id| supplied.get(*id).is_some())
                && fully_bound(signature, &supplied)
            {
                let actual = supplied.apply(signature).ok()?;
                self.bind_source_declaration(bound, &actual, &mut required).then_some(())?;
                *bindings = required;
                return Some(actual);
            }
            if before == (required.len(), supplied.len()) { return None; }
        }
    }
}
