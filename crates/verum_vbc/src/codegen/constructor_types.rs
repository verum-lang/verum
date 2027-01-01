//! Constructor declarations bind owner parameters from fields and contextual
//! results. The owner's binder roster, never a same-spelled caller parameter,
//! determines substitution order.
use super::*;
use crate::{
    mono::TypeSubstitution,
    types::{Mutability, TypeKind, TypeRef},
};
use std::borrow::Cow;
use verum_ast::{Expr, ExprKind};

#[path = "variant_locals.rs"]
mod variant_locals;

impl VbcCodegen {
    /// Collect requirements on immutable initializers before they allocate
    /// owned storage. A direct call constrains a named function by its
    /// operands, or a sum constructor by its destination. Shadowing starts
    /// a new binding and conflicting uses supply no declaration.
    pub(super) fn initializer_binding_demands(
        &self, block: &verum_ast::Block,
    ) -> verum_common::Map<usize, Option<TypeRef>> {
        use verum_ast::{PatternKind, StmtKind};
        enum Candidate<'a> {
            Constructor(usize),
            Callable(usize, &'a FunctionInfo),
        }
        let mut demands = verum_common::Map::new();
        let mut locals = verum_common::Map::<&str, Option<Candidate<'_>>>::new();
        let mut patterns = verum_common::List::<&verum_ast::Pattern>::new();
        let mut pending = verum_common::List::new();
        let mut has_candidate = false;
        for index in 0..=block.stmts.len() {
            let stmt = block.stmts.get(index);
            if stmt.is_some_and(|stmt| !self.should_compile_stmt(stmt)) { continue; }
            let (value, binds) = match stmt.map(|stmt| &stmt.kind) {
                Some(StmtKind::Let { pattern, ty, value }) =>
                    (value.as_ref(), Some((pattern, ty.is_none()))),
                Some(StmtKind::LetElse { pattern, value, .. }) => (Some(value), Some((pattern, false))),
                Some(StmtKind::Expr { expr, .. }) => (Some(expr), None),
                None => (block.expr.as_deref(), None),
                _ => continue,
            };
            if has_candidate && let Some(value) = value { pending.push(value); }
            while let Some(expr) = pending.pop() {
                let expression = &Self::normalized_place(expr).kind;
                let ExprKind::Call { func, args, type_args } = expression else {
                    match expression {
                        ExprKind::MethodCall { receiver, args, .. } => {
                            pending.push(receiver.as_ref());
                            pending.extend(args.iter());
                        }
                        ExprKind::Return(Some(inner)) | ExprKind::Unary { expr: inner, .. }
                        | ExprKind::Field { expr: inner, .. } => pending.push(inner.as_ref()),
                        ExprKind::Tuple(values) => pending.extend(values.iter()),
                        ExprKind::If { condition, .. } => {
                            for condition in &condition.conditions {
                                let verum_ast::expr::ConditionKind::Expr(value) = condition else { break };
                                pending.push(value);
                            }
                        }
                        ExprKind::Binary { left, right, .. } => {
                            pending.push(left.as_ref());
                            pending.push(right.as_ref());
                        }
                        _ => {}
                    }
                    continue;
                };
                pending.extend(args.iter());
                let Some(name) = Self::named_place_binding(func) else { continue };
                let positional = type_args.is_empty() && !args.iter().any(|arg| matches!(arg.kind, ExprKind::NamedArg { .. }));
                if let Some(Some(Candidate::Callable(slot, producer))) = locals.get(&name) {
                    // This pass runs before the block is emitted. A local or
                    // destructured shadow cannot borrow an outer argument's type.
                    let known = positional && args.iter().all(|arg| {
                        Self::named_place_binding(arg).is_some_and(|arg|
                            !locals.contains_key(&arg) && !patterns.iter().any(|pattern| pattern.binds_name(arg)))
                    });
                    let expected = known.then(|| self.local_function_application(producer, args)).flatten();
                    let previous = demands.entry(*slot).or_insert_with(|| expected.clone());
                    if *previous != expected { *previous = None; }
                    continue;
                }
                if !positional || !args.iter().any(|arg| Self::named_place_binding(arg).is_some_and(|name|
                    matches!(locals.get(&name), Some(Some(Candidate::Constructor(_)))))) { continue; }
                if locals.contains_key(&name) || patterns.iter().any(|pattern| pattern.binds_name(name)) { continue; }
                let Some(function) = self.selected_function_value(func).ok().flatten() else { continue };
                if !function.type_param_ids.is_empty() || function.param_count != args.len()
                    || !self.lookup_source_function(name, args.len()).is_some_and(|selected| selected.id == function.id)
                {
                    continue;
                }
                let Some(TypeRef::Function { params, .. }) = &function.callable_signature else { continue };
                if params.len() != args.len() { continue; }
                for (arg, param) in args.iter().zip(params) {
                    let Some(local) = Self::named_place_binding(arg) else { continue };
                    let Some(Some(Candidate::Constructor(slot))) = locals.get(&local) else { continue };
                    let expected = (!param.is_generic() && self.declared_type_in_scope(param)).then(|| param.clone());
                    let previous = demands.entry(*slot).or_insert_with(|| expected.clone());
                    if *previous != expected { *previous = None; }
                }
            }
            if let Some((pattern, infer)) = binds {
                if let PatternKind::Ident { name, by_ref: false, mutable, subpattern: None } = &pattern.kind {
                    let candidate = value.filter(|_| infer && !mutable).and_then(|expr| {
                        let expr = Self::normalized_place(expr);
                        match &expr.kind {
                            ExprKind::MethodCall { .. } | ExprKind::Call { .. } | ExprKind::Field { .. } =>
                                Some(Candidate::Constructor(index)),
                            ExprKind::Path(_) => {
                                if let Some(source) = Self::named_place_binding(expr)
                                    && (locals.contains_key(&source) || patterns.iter().any(|pattern| pattern.binds_name(source)))
                                { return None; }
                                let function = self.selected_function_value(expr).ok()??;
                                (!function.type_param_ids.is_empty()).then_some(Candidate::Callable(index, function))
                            }
                            _ => None,
                        }
                    });
                    has_candidate |= candidate.is_some();
                    locals.insert(name.as_str(), candidate);
                } else {
                    locals.retain(|name, _| !pattern.binds_name(name));
                    patterns.push(pattern);
                }
            }
        }
        demands
    }

    /// A returned constructor constrains a local only through its own field.
    /// Two incompatible demands on one binding supply no usable context.
    pub(super) fn result_local_declarations<'a>(
        &self, block: &verum_ast::Block, value: &'a Expr, expected: &TypeRef,
    ) -> Option<verum_common::Map<&'a str, Option<TypeRef>>> {
        use verum_ast::expr::ConditionKind;
        let value = Self::normalized_place(value);
        if !matches!(value.kind, ExprKind::If { .. } | ExprKind::Block(_)) {
            return self.direct_result_locals(block, value, expected);
        }
        // Project the result through expression-only branches. A block
        // introducing its own statements or a pattern can shadow the local
        // or the constructor qualifier. Let that scope handle its own demand.
        let mut pending = verum_common::List::new();
        pending.push(value);
        let mut names = verum_common::Map::new();
        while let Some(expr) = pending.pop() {
            let expr = Self::normalized_place(expr);
            match &expr.kind {
                ExprKind::If { condition, then_branch, else_branch: Some(other) } => {
                    pending.push(other.as_ref());
                    if then_branch.stmts.is_empty()
                        && condition.conditions.iter().all(|c| matches!(c, ConditionKind::Expr(_)))
                        && let Some(tail) = then_branch.expr.as_deref()
                    {
                        pending.push(tail);
                    }
                }
                ExprKind::Block(inner) if inner.stmts.is_empty() => {
                    if let Some(tail) = inner.expr.as_deref() { pending.push(tail); }
                }
                _ => {
                    let Some(branch) = self.direct_result_locals(block, expr, expected) else { continue };
                    for (name, requested) in branch {
                        let previous = names.entry(name).or_insert_with(|| requested.clone());
                        if *previous != requested { *previous = None; }
                    }
                }
            }
        }
        (!names.is_empty()).then_some(names)
    }

    fn direct_result_locals<'a>(
        &self, block: &verum_ast::Block, value: &'a Expr, expected: &TypeRef,
    ) -> Option<verum_common::Map<&'a str, Option<TypeRef>>> {
        let mut names = verum_common::Map::new();
        if let Some(name) = Self::named_place_binding(value) {
            names.insert(name, Some(expected.clone()));
            return Some(names);
        }
        let mut constrain = |name: &'a str, ty: TypeRef| {
            let slot = names.entry(name).or_insert_with(|| Some(ty.clone()));
            if slot.as_ref() != Some(&ty) { *slot = None; }
        };
        let value = Self::normalized_place(value);
        if let ExprKind::MethodCall { receiver, method, type_args, args } = &value.kind {
            // This scan precedes local binding. A value shadow in the block
            // must prevent a same-spelled nominal from supplying a payload.
            use verum_ast::StmtKind;
            let qualifier = Self::named_place_binding(receiver)?;
            if !type_args.is_empty() || args.is_empty() || self.is_value_receiver_binding(qualifier)
                || block.stmts.iter().any(|stmt| match &stmt.kind {
                    StmtKind::Let { pattern, .. } | StmtKind::LetElse { pattern, .. } =>
                        pattern.binds_name(qualifier) && self.should_compile_stmt(stmt),
                    _ => false,
                })
            {
                return None;
            }
            let result = self.expand_declared_alias(expected.clone())?;
            let owner = self.type_by_id(result.base_type_id()?)?;
            if owner.kind != TypeKind::Sum || self.nominal_type_id(qualifier)? != owner.id {
                return None;
            }
            let variant = self.scrutinee_variant(owner, method.as_str())?;
            if variant.kind != crate::types::VariantKind::Tuple
                || usize::from(variant.arity) != args.len() || variant.fields.len() != args.len()
            {
                return None;
            }
            for (index, argument) in args.iter().enumerate() {
                if let Some(name) = Self::named_place_binding(argument) {
                    constrain(name, self.projected_variant_field(&result, variant.tag, index as u32)?);
                }
            }
            return Some(names);
        }
        let ExprKind::Record { path, fields, .. } = &value.kind else { return None };
        let result = self.expand_declared_alias(expected.clone())?;
        let declared = self.path_type_in_current_scope(path)?;
        let owner = self.type_by_id(result.base_type_id()?)?;
        if owner.kind != TypeKind::Record || declared.base_type_id() != Some(owner.id) { return None; }
        for field in fields {
            if !field.attributes.is_empty() { continue; }
            let name = match field.value.as_ref() {
                Some(operand) => match Self::named_place_binding(operand) {
                    Some(name) => name,
                    None => continue,
                },
                None => field.name.as_str(),
            };
            let Some(ordinal) = owner.fields.iter().position(|member|
                self.ctx.strings.get(member.name.0 as usize).is_some_and(|n| n == field.name.as_str()))
            else { continue };
            let Some(ty) = self.declared_field_at(&result, ordinal).filter(|ty| self.declared_type_in_scope(ty)) else { continue };
            constrain(name, ty);
        }
        Some(names)
    }

    pub(super) fn reference_declaration_name(
        inner: &str, mutability: Mutability, tier: crate::types::CbgrTier,
    ) -> String {
        use crate::types::CbgrTier;
        let tier = match tier {
            CbgrTier::Tier0 => "",
            CbgrTier::Tier1 => "checked ",
            CbgrTier::Tier2 => "unsafe ",
        };
        let access = if mutability == Mutability::Mutable { "mut " } else { "" };
        format!("&{tier}{access}{inner}")
    }

    pub(super) fn declaration_type_name(&self, ty: &TypeRef, depth: usize) -> Option<String> {
        if depth >= 64 {
            return None;
        }
        match ty {
            TypeRef::RecordFieldProjection { .. } => None,
            TypeRef::Generic(id) => self
                .ctx
                .current_generic_param_ids
                .iter()
                .find_map(|(name, actual)| (*actual == id.0).then(|| name.clone())),
            TypeRef::Instantiated { base, args } => {
                let owner = self.render_field_type_ref(&TypeRef::Concrete(*base), true)?;
                let args = args
                    .iter()
                    .map(|arg| self.declaration_type_name(arg, depth + 1))
                    .collect::<Option<Vec<_>>>()?;
                Some(format!("{owner}<{}>", args.join(", ")))
            }
            TypeRef::Reference { inner, mutability, tier } => Some(Self::reference_declaration_name(
                &self.declaration_type_name(inner, depth + 1)?, *mutability, *tier,
            )),
            TypeRef::Tuple(parts) => Some(format!(
                "({})",
                parts
                    .iter()
                    .map(|part| self.declaration_type_name(part, depth + 1))
                    .collect::<Option<Vec<_>>>()?
                    .join(", ")
            )),
            _ => self.render_field_type_ref(ty, true),
        }
    }

    /// Type of a field read from a selected sum arm, instantiated in the
    /// receiver's own telescope. This describes the emitted projection.
    pub(super) fn projected_variant_field(
        &self,
        ty: &TypeRef,
        tag: u32,
        field: u32,
    ) -> Option<TypeRef> {
        let (id, args) = match ty {
            TypeRef::Concrete(id) => (*id, &[][..]),
            TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
            _ => return None,
        };
        let owner = self.type_by_id(id)?;
        if owner.kind != crate::types::TypeKind::Sum || owner.type_params.len() != args.len() {
            return None;
        }
        let variant = owner.variants.iter().find(|v| v.tag == tag)?;
        let member = variant
            .fields
            .get(field as usize)?
            .declaration_type
            .as_ref()?;
        let ids: verum_common::List<_> = owner.type_params.iter().map(|param| param.id).collect();
        if !super::formal_parameters::resolved(member, &ids, 0) {
            return None;
        }
        let result = TypeSubstitution::new(&owner.type_params, args)
            .apply(member)
            .ok()?;
        self.declared_type_in_scope(&result).then_some(result)
    }

    /// A projection needs only the type arguments used by its field. A sibling
    /// carrying a refinement that VBC cannot express as a type witness must
    /// neither erase independent fields nor confer its base type as evidence.
    pub(super) fn selected_call_variant_field(
        &self, producer: &crate::Instruction, owner_id: crate::types::TypeId, tag: u32, field: usize,
    ) -> Option<TypeRef> {
        let (id, witnesses) = match producer {
            crate::Instruction::Call { func_id, .. } => (*func_id, &[][..]),
            crate::Instruction::CallG { func_id, type_args, .. } => (*func_id, type_args.as_slice()),
            _ => return None,
        };
        let function = self.ctx.lookup_function_by_id(crate::module::FunctionId(id))?;
        if function.type_param_ids.len() != witnesses.len() { return None; }
        let mut call = TypeSubstitution::empty();
        for (id, witness) in function.type_param_ids.iter().zip(witnesses) {
            call.bind(*id, witness.clone());
        }
        self.declared_return_variant_field(function, Some(&call), owner_id, tag, field)
    }

    /// Only the current declaration can supply a missing return argument.
    /// A closure may have the same lexical parent, but is a different callable.
    pub(super) fn current_result_failure_field(&self, tag: u32) -> Option<TypeRef> {
        use verum_ast::ty::{GenericArg, TypeKind};
        let id = self.ctx.current_function_id?;
        if Some(id) != self.current_source_callable_parent { return None; }
        let function = self.ctx.lookup_function_by_id(id)?;
        let signature = self.declared_callable_descriptors.get(&function.id)?.source_signature.as_ref()?;
        let TypeKind::Generic { args, .. } = &signature.return_type.as_ref()?.kind else { return None; };
        if !matches!(args.first(), Some(GenericArg::Type(ty)) if matches!(ty.kind, TypeKind::Refined { .. })) {
            return None;
        }
        self.declared_return_variant_field(function, None, crate::types::TypeId::RESULT, tag, 0)
    }

    fn declared_return_variant_field(
        &self, function: &FunctionInfo, call: Option<&TypeSubstitution>,
        owner_id: crate::types::TypeId, tag: u32, field: usize,
    ) -> Option<TypeRef> {
        use verum_ast::ty::{GenericArg, TypeKind};
        let descriptor = self.declared_callable_descriptors.get(&function.id)?;
        let signature = descriptor.source_signature.as_ref()?;
        if signature.is_async || signature.is_generator { return None; }
        let TypeKind::Generic { base, args } = &signature.return_type.as_ref()?.kind else { return None; };
        if self.retained_formal_type(function, descriptor, signature, base)?.base_type_id()? != owner_id {
            return None;
        }
        let owner = self.type_by_id(owner_id)?;
        if owner.kind != crate::types::TypeKind::Sum || owner.type_params.len() != args.len() {
            return None;
        }
        let member = owner.variants.iter().find(|arm| arm.tag == tag)?
            .fields.get(field)?.declaration_type.as_ref()?;
        let mut fields = TypeSubstitution::empty();
        for (parameter, arg) in owner.type_params.iter().zip(args) {
            if let GenericArg::Type(arg) = arg
                && let Some(ty) = self.retained_formal_type(function, descriptor, signature, arg)
            {
                // At a call, open the callee's binders with its actual witnesses.
                // Inside its own body these are already the active lexical slots.
                let argument = match call {
                    Some(bindings) if fully_bound(&ty, bindings) => bindings.apply(&ty).ok()?,
                    Some(_) => continue,
                    None => ty,
                };
                fields.bind(parameter.id, argument);
            }
        }
        if !fully_bound(member, &fields) { return None; }
        let projected = fields.apply(member).ok()?;
        self.declared_type_in_scope(&projected).then_some(projected)
    }

    pub(super) fn future_implementation_for_type(
        &self,
        owner: crate::types::TypeId,
    ) -> Option<&crate::types::ProtocolImpl> {
        self.type_by_id(owner)?
            .protocols
            .iter()
            .find(|implementation| {
                self.type_by_id(crate::types::TypeId(implementation.protocol.0))
                    .and_then(|protocol| self.ctx.strings.get(protocol.name.0 as usize))
                    .is_some_and(|name| {
                        verum_common::well_known_types::WellKnownProtocol::Future
                            .matches(name.rsplit('.').next().unwrap_or(name))
                    })
            })
    }
    /// Forward interfaces and compiled declarations can both describe one
    /// implementation. Only a declared, unambiguous member is evidence.
    pub(super) fn associated_binding<'a>(
        &'a self,
        implementations: impl Iterator<Item = &'a crate::types::ProtocolImpl>,
        member: &str,
    ) -> Option<&'a TypeRef> {
        let mut bindings = implementations.flat_map(|implementation| &implementation.associated_types)
            .filter(|(name, _)| self.ctx.strings.get(name.0 as usize)
                .is_some_and(|name| name == member))
            .map(|(_, ty)| ty);
        let first = bindings.next()?;
        bindings.all(|other| other == first).then_some(first)
    }

    /// Instantiate an associated type from the selected canonical protocol on
    /// this exact nominal owner, retaining any type arguments of the caller.
    pub(super) fn declared_protocol_member(
        &self, ty: &TypeRef, protocol: verum_common::well_known_types::WellKnownProtocol, member: &str,
    ) -> Option<TypeRef> {
        self.selected_implementation_member(ty, protocol, member)
    }

    fn future_output_declaration(&self, owner: crate::types::TypeId) -> Option<&TypeRef> {
        let protocol = self.future_implementation_for_type(owner)?.protocol;
        self.associated_binding(
            self.type_by_id(owner)?.protocols.iter().filter(|implementation| implementation.protocol == protocol),
            "Output",
        )
    }

    pub(super) fn declared_type_in_scope(&self, ty: &TypeRef) -> bool {
        let Ok(ids) = self.current_callable_param_ids() else { return false; };
        super::formal_parameters::resolved(ty, &ids, 0)
    }

    /// Match a source declaration after validating the actual caller's scope.
    pub(super) fn bind_source_declaration(
        &self,
        pattern: &TypeRef,
        actual: &TypeRef,
        bindings: &mut TypeSubstitution,
    ) -> bool {
        if !self.declared_type_in_scope(actual) { return false; }
        // Actuals already belong to this body even while some callee slots
        // remain open. Retain their proven equations in partial substitutions.
        let Some(actual) = self.body_declaration_type(actual) else { return false; };
        let compare_bound = |pattern: &TypeRef, bindings: &TypeSubstitution| {
            // Only a complete callee substitution moves this pattern into
            // the caller's scope. There its projections and body premises can
            // be normalized without interpreting a caller ID as a callee slot.
            let Some(expected) = bindings.apply(pattern).ok()
                .and_then(|ty| self.body_declaration_type(&ty)) else { return false; };
            if !self.declared_type_in_scope(&expected) { return false; }
            let mut rigid = TypeSubstitution::empty();
            let Ok(ids) = self.current_callable_param_ids() else { return false; };
            for id in ids {
                rigid.bind(id, TypeRef::Generic(id));
            }
            // Reuse structural compatibility (including the two declared
            // array carriers), with every caller parameter fixed to itself.
            if crate::mono::match_declared_types(&expected, &actual, &mut rigid) { return true; }
            if !self.current_protocol_bounds.is_empty()
                && let (Some(expected_q), Some(actual_q)) = (
                    self.qualify_bound_projections(&expected, &self.current_protocol_bounds),
                    self.qualify_bound_projections(&actual, &self.current_protocol_bounds),
                )
                && crate::mono::match_declared_types(&expected_q, &actual_q, &mut rigid)
            {
                return true;
            }
            // Unrefined type aliases (`type Value is U64; implement Value { ... }`)
            // retain their nominal head in `body_declaration_type` for direct method
            // lookup and free-witness binding (T2676), but remain type-equivalent to
            // their target when checking already-bound compatibility (including inside
            // generic containers). Refined aliases (`type Label is Text { ... }`) and
            // opaque storage aliases (`Interval`) are never expanded here.
            let Some(expected_unrefined) = self.body_declaration_type_erasing_unrefined_aliases(&expected) else { return false };
            let Some(actual_unrefined) = self.body_declaration_type_erasing_unrefined_aliases(&actual) else { return false };
            if expected_unrefined == expected && actual_unrefined == actual { return false; }
            if crate::mono::match_declared_types(&expected_unrefined, &actual_unrefined, &mut rigid) { return true; }
            if self.current_protocol_bounds.is_empty() { return false; }
            let Some(expected_unrefined) = self.qualify_bound_projections(&expected_unrefined, &self.current_protocol_bounds) else { return false };
            let Some(actual_unrefined) = self.qualify_bound_projections(&actual_unrefined, &self.current_protocol_bounds) else { return false };
            crate::mono::match_declared_types(&expected_unrefined, &actual_unrefined, &mut rigid)
        };
        if fully_bound(pattern, bindings) {
            return compare_bound(pattern, bindings);
        }
        let try_bind = |pattern: &TypeRef| {
            crate::mono::infer_operand_bindings(pattern, &actual, bindings, |selected, deferred| {
                fully_bound(pattern, selected) && (!deferred || compare_bound(pattern, selected))
            })
        };
        let selected = try_bind(pattern).or_else(|| {
            let expanded = self.expand_signature_aliases(pattern)?;
            (expanded != *pattern).then(|| try_bind(&expanded)).flatten()
        });
        let Some(selected) = selected else { return false; };
        *bindings = selected;
        true
    }

    pub(super) fn constructor_declaration(
        &self,
        expr: &Expr,
        expected: Option<&TypeRef>,
        output: Option<&TypeRef>,
        depth: usize,
    ) -> Option<TypeRef> {
        self.constructor_application(expr, expected, output, depth)?.complete()
    }

    pub(super) fn constructor_application(
        &self,
        expr: &Expr,
        expected: Option<&TypeRef>,
        output: Option<&TypeRef>,
        depth: usize,
    ) -> Option<super::formal_parameters::ReturnEvidence> {
        if depth >= 64 {
            return None;
        }
        let mut expr = Self::normalized_place(expr);
        while let ExprKind::Block(block) | ExprKind::Unsafe(block) = &expr.kind {
            if !block.stmts.is_empty() { return None; }
            expr = Self::normalized_place(block.expr.as_deref()?);
        }
        if let ExprKind::Field { expr: receiver, .. } | ExprKind::MethodCall { receiver, .. } = &expr.kind
            && Self::named_place_binding(receiver).is_some_and(|name| self.is_value_receiver_binding(name)) {
            return None;
        }
        let mut explicit_owner: Option<TypeRef> = None;
        let (owner, arguments) = match &expr.kind {
            ExprKind::Record {
                path,
                fields,
                base: None,
            } => {
                let (owner, declared_fields) = self.named_constructor_fields(path, expected)?;
                if declared_fields.len() != fields.len() {
                    return None;
                }
                let mut arguments = Vec::new();
                for field in declared_fields {
                    let name = self.ctx.strings.get(field.name.0 as usize)?;
                    let value = fields
                        .iter()
                        .find(|value| value.name.name.as_str() == name.as_str())?;
                    let value = value.value.as_ref().map(Cow::Borrowed).unwrap_or_else(|| {
                        Cow::Owned(Expr::path(verum_ast::Path::single(value.name.clone())))
                    });
                    arguments.push((field.declaration_type.as_ref()?, value));
                }
                (owner, arguments)
            }
            ExprKind::MethodCall {
                receiver,
                method,
                args,
                type_args,
            } if type_args.is_empty() => {
                let id = match &receiver.kind {
                    ExprKind::Path(path) => {
                        self.path_type_in_current_scope(path)?.base_type_id()?
                    }
                    ExprKind::TypeExpr(ty) => {
                        let explicit = self.explicit_type_witness(ty, expected)?;
                        let id = explicit.base_type_id()?;
                        explicit_owner = Some(explicit);
                        id
                    }
                    _ => return None,
                };
                let declaration = self.type_by_id(id)?;
                if declaration.kind != TypeKind::Sum {
                    return None;
                }
                let variant = declaration.variants.iter().find(|variant| {
                    self.ctx
                        .strings
                        .get(variant.name.0 as usize)
                        .is_some_and(|name| name == method.name.as_str())
                })?;
                if variant.fields.len() != args.len() {
                    return None;
                }
                let arguments = variant
                    .fields
                    .iter()
                    .zip(args)
                    .map(|(field, argument)| {
                        Some((field.declaration_type.as_ref()?, Cow::Borrowed(argument)))
                    })
                    .collect::<Option<Vec<_>>>()?;
                (id, arguments)
            }
            ExprKind::Field {
                expr: receiver,
                field,
            } => {
                let id = match &receiver.kind {
                    ExprKind::Path(path) => {
                        self.path_type_in_current_scope(path)?.base_type_id()?
                    }
                    ExprKind::TypeExpr(ty) => {
                        let explicit = self.explicit_type_witness(ty, expected)?;
                        let id = explicit.base_type_id()?;
                        explicit_owner = Some(explicit);
                        id
                    }
                    _ => return None,
                };
                let declaration = self.type_by_id(id)?;
                if declaration.kind != TypeKind::Sum {
                    return None;
                }
                let variant = declaration.variants.iter().find(|variant| {
                    self.ctx
                        .strings
                        .get(variant.name.0 as usize)
                        .is_some_and(|name| name == field.name.as_str())
                })?;
                if !variant.fields.is_empty() || variant.arity != 0 {
                    return None;
                }
                (id, Vec::new())
            }
            ExprKind::Call {
                func,
                args,
                type_args,
            } if type_args.is_empty() => {
                let ExprKind::Path(path) = &Self::normalized_place(func).kind else {
                    return None;
                };
                let func_name = path.to_string();
                let expected_name = expected.and_then(|ty| self.declaration_type_name(ty, 0));
                let info = match self.select_colliding_constructor(
                    &func_name,
                    Some(args.len()),
                    expected_name.as_deref(),
                    expr.span,
                ) {
                    Ok(Some(found)) => found,
                    Ok(None) => self
                        .ctx
                        .lookup_function_with_arity_in_scope(&func_name, args.len())?,
                    Err(_) => return None,
                };
                let tag = info.variant_tag?;
                let declaration = info
                    .return_type
                    .as_ref()
                    .and_then(TypeRef::base_type_id)
                    .and_then(|id| self.type_by_id(id))
                    .filter(|ty| ty.kind == TypeKind::Sum)
                    .or_else(|| {
                        info.parent_type_name
                            .as_deref()
                            .and_then(|parent| self.declared_sum_descriptor(parent))
                    })?;
                let variant = declaration.variants.iter().find(|variant| variant.tag == tag)?;
                if variant.fields.len() != args.len() {
                    return None;
                }
                let arguments = variant
                    .fields
                    .iter()
                    .zip(args)
                    .map(|(field, argument)| {
                        Some((field.declaration_type.as_ref()?, Cow::Borrowed(argument)))
                    })
                    .collect::<Option<Vec<_>>>()?;
                (declaration.id, arguments)
            }
            _ => return None,
        };
        self.instantiate_constructor_fields_with_owner(
            owner,
            arguments.into(),
            explicit_owner.as_ref(),
            expected,
            output,
            depth,
        )
    }

    fn path_type_in_current_scope(&self, path: &verum_ast::Path) -> Option<TypeRef> {
        let ast = verum_ast::Type::new(verum_ast::ty::TypeKind::Path(path.clone()), path.span);
        self.source_type_in_current_scope(&ast)
    }

    /// Named records and named sum payloads use the same field telescope.
    /// The constructor's selected owner supplies its generic parameters; the
    /// payload is not an independent nominal type with an erased application.
    fn named_constructor_fields(
        &self, path: &verum_ast::Path, expected: Option<&TypeRef>,
    ) -> Option<(TypeId, &[crate::types::FieldDescriptor])> {
        if let Some(record) = self.path_type_in_current_scope(path)
            .and_then(|ty| ty.base_type_id()).and_then(|id| self.type_by_id(id))
            .filter(|declaration| declaration.kind == TypeKind::Record)
        {
            return Some((record.id, &record.fields));
        }
        let name = path.to_string();
        let name = self.resolve_variant_path_alias(&name.replace("::", "."));
        let owner = name.rsplit_once('.')
            .and_then(|(qualifier, _)| self.declared_sum_descriptor(qualifier))
            .or_else(|| {
                let selected = if name.contains('.') {
                    self.ctx.lookup_qualified_function(&name)
                } else {
                    self.ctx.lookup_function_in_scope(&name)
                }?;
                selected.variant_tag?;
                self.type_by_id(selected.return_type.as_ref()?.base_type_id()?)
            })
            .or_else(|| expected.and_then(TypeRef::base_type_id).and_then(|id| self.type_by_id(id)))?;
        if owner.kind != TypeKind::Sum { return None; }
        let variant = self.scrutinee_variant(owner, &name)?;
        if variant.kind != crate::types::VariantKind::Record { return None; }
        Some((owner.id, &variant.fields))
    }

    /// A selected constructor supplies its exact nominal owner and payload
    /// declaration; its generic witnesses come from those declared fields.
    pub(super) fn selected_variant_declaration(
        &self, owner: TypeId, tag: u32, operands: &[Expr], expected: Option<&TypeRef>,
    ) -> Option<TypeRef> {
        self.selected_variant_application(owner, tag, operands, expected)?.complete()
    }

    pub(super) fn selected_variant_application(
        &self, owner: TypeId, tag: u32, operands: &[Expr], expected: Option<&TypeRef>,
    ) -> Option<super::formal_parameters::ReturnEvidence> {
        let declaration = self.type_by_id(owner)?;
        if declaration.kind != TypeKind::Sum { return None; }
        let variant = declaration.variants.iter().find(|variant| variant.tag == tag)?;
        if variant.fields.len() != operands.len() { return None; }
        let arguments = variant.fields.iter().zip(operands)
            .map(|(field, operand)| Some((field.declaration_type.as_ref()?, Cow::Borrowed(operand))))
            .collect::<Option<verum_common::List<_>>>()?;
        self.instantiate_constructor_fields(owner, arguments, expected, None, 0)
    }

    fn instantiate_constructor_fields(
        &self, owner: TypeId, arguments: verum_common::List<(&TypeRef, Cow<'_, Expr>)>,
        expected: Option<&TypeRef>, output: Option<&TypeRef>, depth: usize,
    ) -> Option<super::formal_parameters::ReturnEvidence> {
        self.instantiate_constructor_fields_with_owner(owner, arguments, None, expected, output, depth)
    }

    fn instantiate_constructor_fields_with_owner(
        &self, owner: TypeId, arguments: verum_common::List<(&TypeRef, Cow<'_, Expr>)>,
        explicit_owner: Option<&TypeRef>, expected: Option<&TypeRef>, output: Option<&TypeRef>, depth: usize,
    ) -> Option<super::formal_parameters::ReturnEvidence> {
        let declaration = self.type_by_id(owner)?;
        let template = if declaration.type_params.is_empty() {
            TypeRef::Concrete(owner)
        } else {
            TypeRef::Instantiated {
                base: owner,
                args: declaration
                    .type_params
                    .iter()
                    .map(|p| TypeRef::Generic(p.id))
                    .collect(),
            }
        };
        let mut bindings = TypeSubstitution::empty();
        if let Some(explicit) = explicit_owner {
            if !self.bind_source_declaration(&template, explicit, &mut bindings) {
                return None;
            }
        }
        if let Some(expected) = expected {
            if !self.bind_source_declaration(&template, expected, &mut bindings) {
                return None;
            }
        }
        if let Some(expected_output) = output {
            let associated = self.future_output_declaration(owner)?;
            if !self.bind_source_declaration(associated, expected_output, &mut bindings) {
                return None;
            }
        }
        let owner_ids: verum_common::List<_> =
            declaration.type_params.iter().map(|p| p.id).collect();
        for (field, value) in arguments {
            if !super::formal_parameters::resolved(field, &owner_ids, 0) {
                return None;
            }
            let contextual = bindings.apply(field).ok()?;
            // An unbound owner parameter is not a caller parameter, even when
            // its numeric ID coincides. Context only travels after all free
            // owner parameters of the field have acquired actual bindings.
            let known = fully_bound(field, &bindings);
            let actual = self.source_expression_declaration(
                &value,
                known.then_some(&contextual),
                depth + 1,
            ).or_else(|| {
                if !known { return None; }
                // Contextual lookup checks the whole source for equality. A
                // field can instead receive one load from a declared
                // reference. Keep the source witness for the exact pointee
                // check below, even before the local has any consumers.
                if (declaration.kind == TypeKind::Sum || matches!(&contextual,
                    TypeRef::Concrete(id) if id.builtin_value_storage().is_some()))
                    && !matches!(contextual, TypeRef::Reference { .. })
                    && let Some(name) = Self::named_place_binding(&value)
                    && let Some(binding) = self.ctx.lookup_var(name)
                    && !self.ctx.is_raw_pointer(binding.reg)
                    && let Some(source @ TypeRef::Reference { .. }) =
                        self.declared_named_binding_type(name, binding.reg)
                {
                    return Some(source);
                }
                // An uncompiled closure literal cannot supply bindings for open
                // owner parameters, but once the field's function signature is
                // already fully bound we can validate its explicit signature
                // annotations here and defer body checking to `compile_record`.
                let ExprKind::Closure { async_, params, return_type, .. } =
                    &Self::normalized_place(&value).kind
                else { return None; };
                let TypeRef::Function {
                    is_async,
                    params: expected_params,
                    return_type: expected_return,
                    contexts,
                } = &contextual
                else { return None; };
                if !contexts.is_empty() || (*async_ && !*is_async) || params.len() != expected_params.len() {
                    return None;
                }
                for (param, expected_param) in params.iter().zip(expected_params) {
                    if let Some(ty) = param.ty.as_ref() {
                        let actual_param = self.source_type_in_current_scope(ty)
                            .or_else(|| self.resolve_signature_type_ref(ty, &self.ctx.current_generic_param_ids).ok())?;
                        if !self.same_body_declaration_type(&actual_param, expected_param) {
                            return None;
                        }
                    }
                }
                if let Some(ret) = return_type.as_ref() {
                    let actual_ret = self.source_type_in_current_scope(ret)
                        .or_else(|| self.resolve_signature_type_ref(ret, &self.ctx.current_generic_param_ids).ok())?;
                    if !self.same_body_declaration_type(&actual_ret, expected_return) {
                        return None;
                    }
                }
                Some(contextual.clone())
            });
            if std::env::var_os("VERUM_TRACE_MONO").is_some() {
                let bound: verum_common::List<_> = owner_ids.iter().map(|id| (id, bindings.get(*id))).collect();
                eprintln!("[constructor-field] owner={owner:?} formal={field:?} actual={actual:?} bindings={bound:?}");
            }
            let actual = actual?;
            // A declared payload can receive the value in a reference. With no
            // contextual binding a generic field may instead hold the reference itself.
            let actual = match &actual {
                TypeRef::Reference { inner, .. } if known && inner.as_ref() == &contextual => inner.as_ref(),
                TypeRef::Reference { inner, tier, .. }
                    if known && *tier != crate::types::CbgrTier::Tier2
                        && inner.lossless_integer_read_into(&contextual) => &contextual,
                _ => &actual,
            };
            if !self.bind_source_declaration(field, self.storage_operand(field, actual), &mut bindings) {
                return None;
            }
        }
        let args = declaration.type_params.iter().map(|p| bindings.get(p.id).cloned()).collect();
        Some(super::formal_parameters::ReturnEvidence::application(owner, args))
    }

    /// A function slot can store a value through its declared callable bound.
    /// A slot that stores the generic itself retains that parameter's identity.
    fn storage_operand<'a>(&'a self, field: &TypeRef, actual: &'a TypeRef) -> &'a TypeRef {
        match (field, actual) {
            (TypeRef::Function { .. }, TypeRef::Generic(id)) =>
                self.ctx.registers.callable_bound_signatures.get(id).unwrap_or(actual),
            _ => actual,
        }
    }

    /// A known destination supplies its owner arguments, but cannot certify
    /// the signature of a different value written into the field.
    pub(super) fn check_field_callable(&self, field: &verum_ast::Ident, expected: Option<&TypeRef>,
        actual: Option<&TypeRef>) -> CodegenResult<()> {
        let Some(actual @ (TypeRef::Generic(_) | TypeRef::Function { .. })) = actual else { return Ok(()) };
        let Some(expected @ TypeRef::Function { .. }) = expected else { return Ok(()) };
        let supplied = self.storage_operand(expected, actual);
        if let (Some(expected), Some(mut actual)) =
            (self.body_declaration_type(expected), self.body_declaration_type(supplied))
        {
            // An async-capable slot accepts a synchronous producer. Its
            // parameter types, return type, contexts and generic binders
            // must still match the instantiated field exactly.
            if let (TypeRef::Function { is_async: true, .. }, TypeRef::Function { is_async, .. }) =
                (&expected, &mut actual)
            {
                *is_async = true;
            }
            if actual == expected || self.same_body_declaration_type(&actual, &expected) {
                return Ok(());
            }
        }
        Err(CodegenError::with_span(CodegenErrorKind::InvalidSourceSignature(
            format!("callable stored in field `{}` does not satisfy its declared signature", field.as_str())), field.span))
    }

    /// Numeric literals obtain their carrier from an already resolved source
    /// declaration. Its canonical scalar identity and layout own the range;
    /// a user record's name or size cannot authorize numeric construction.
    /// `Some(None)` is a refused numeric context, not permission to retry the
    /// literal's default type (which can have the very same primitive ID).
    pub(super) fn contextual_numeric_literal(
        &self,
        expression: &Expr,
        expected: &TypeRef,
    ) -> Option<Option<TypeRef>> {
        use crate::instruction::LayoutProperty;
        use verum_ast::{UnOp, literal::LiteralKind};

        let primitive = self.expand_declared_alias(expected.clone())?;
        let TypeRef::Concrete(id) = primitive else { return None };
        let mut expression = Self::normalized_place(expression);
        let negated = if let ExprKind::Unary { op: UnOp::Neg, expr } = &expression.kind {
            expression = Self::normalized_place(expr);
            true
        } else {
            false
        };
        let ExprKind::Literal(literal) = &expression.kind else { return None };
        let accepts = match &literal.kind {
            LiteralKind::Int(integer) if integer.suffix.is_none() && id.is_integer() => {
                (|| {
                    let value = if negated { integer.value.checked_neg()? } else { integer.value };
                    let bits = crate::type_layout::query_with(
                        &primitive, LayoutProperty::Bits, |id| self.type_by_id(id),
                    )?;
                    let signed = crate::type_layout::query_with(
                        &primitive, LayoutProperty::IsSigned, |id| self.type_by_id(id),
                    )? != 0;
                    if !(1..=128).contains(&bits) { return None; }
                    Some(if signed {
                        bits == 128 || {
                            let half = 1_i128.checked_shl(u32::try_from(bits - 1).ok()?)?;
                            value >= -half && value < half
                        }
                    } else {
                        value >= 0 && (bits == 128 || (value as u128) < (1_u128 << bits))
                    })
                })().unwrap_or(false)
            }
            LiteralKind::Float(float) if float.suffix.is_none() && id.is_float() => true,
            _ => return None,
        };
        Some((accepts && self.declared_type_in_scope(expected)).then(|| expected.clone()))
    }

    pub(super) fn source_expression_declaration(
        &self,
        expr: &Expr,
        expected: Option<&TypeRef>,
        depth: usize,
    ) -> Option<TypeRef> {
        if depth >= 64 {
            return None;
        }
        let expr = Self::normalized_place(expr);
        if matches!(expr.kind, ExprKind::MapLiteral { .. }) && self.checked_map_literals.is_some() {
            return self.checked_map_owner(expr.span).ok();
        }
        if let Some(function) = self.selected_function_value(expr).ok()? {
            return self.function_value_signature(function, expected);
        }
        if let ExprKind::Field { expr: base, field } = &expr.kind
            && let Some(method) = self.static_method_value(base, field.as_str(), expected).ok()?
        {
            return Some(method.signature);
        }
        if let ExprKind::Field { expr: base, field } = &expr.kind
            && let Some(method) = self.bound_method_value(base, field.as_str(), expected).ok()?
        {
            return Some(method.signature);
        }
        if let Some(expected) = expected
            && let Some(literal) = self.contextual_numeric_literal(expr, expected) {
            return literal;
        }
        if let ExprKind::Range { start: Some(start), end: Some(end), .. } = &expr.kind {
            // Range syntax constructs the canonical record even in a module
            // that has no local name for it or declares a different Range.
            let range = crate::types::TypeId::RANGE;
            let expected_item = match expected {
                Some(TypeRef::Instantiated { base, args }) if *base == range && args.len() == 1 => args.first(),
                _ => None,
            };
            let item = self.source_expression_declaration(start, expected_item, depth + 1)?;
            let limit = self.source_expression_declaration(end, Some(&item), depth + 1)?;
            return (item == limit).then(|| TypeRef::Instantiated { base: range, args: vec![item] });
        }
        if let ExprKind::Array(array) = &expr.kind {
            if let Some(owner) = expected {
                if let Some(target) = self.expand_declared_alias(owner.clone()) {
                    if let Some((element, extent)) = target.fixed_array_parts() {
                        let matches = |item: &Expr| {
                            self.source_expression_declaration(item, Some(element), depth + 1)
                                .as_ref()
                                == Some(element)
                        };
                        let valid = match array {
                            verum_ast::ArrayExpr::List(items) => {
                                matches!(extent, crate::types::ArrayExtent::Known(len) if items.len() as u64 == len)
                                    && items.iter().all(matches)
                            }
                            verum_ast::ArrayExpr::Repeat { value, count } => {
                                let len = self
                                    .const_eval_i64(count)
                                    .ok()
                                    .flatten()
                                    .and_then(|n| u64::try_from(n).ok());
                                matches!(extent, crate::types::ArrayExtent::Known(expected_len) if len == Some(expected_len))
                                    && matches(value)
                            }
                        };
                        return valid.then(|| owner.clone());
                    }
                    if matches!(target, TypeRef::Instantiated { .. } | TypeRef::Concrete(_)) {
                        let element = self.array_literal_element(&target)?;
                        let matches = |item: &Expr| {
                            self.source_expression_declaration(item, Some(element), depth + 1)
                                .as_ref()
                                == Some(element)
                        };
                        let valid = match array {
                            verum_ast::ArrayExpr::List(items) => items.iter().all(matches),
                            verum_ast::ArrayExpr::Repeat { value, .. } => matches(value),
                        };
                        return valid.then(|| owner.clone());
                    }
                }
            } else {
                // An unconstrained array literal has fixed-length carrier `[T; N]`.
                // Verify every element against the inferred element type and fail
                // closed on empty, heterogeneous, or non-constant repeat literals.
                return match array {
                    verum_ast::ArrayExpr::List(items) => {
                        let first = items.first()?;
                        let element = self.source_expression_declaration(first, None, depth + 1)?;
                        let all_match = items.iter().skip(1).all(|item| {
                            self.source_expression_declaration(item, Some(&element), depth + 1)
                                .as_ref()
                                == Some(&element)
                        });
                        all_match.then(|| TypeRef::Array {
                            element: Box::new(element),
                            length: items.len() as u64,
                        })
                    }
                    verum_ast::ArrayExpr::Repeat { value, count } => {
                        let element = self.source_expression_declaration(value, None, depth + 1)?;
                        let length = self
                            .const_eval_i64(count)
                            .ok()
                            .flatten()
                            .and_then(|n| u64::try_from(n).ok())?;
                        Some(TypeRef::Array {
                            element: Box::new(element),
                            length,
                        })
                    }
                };
            }
        }
        if let Some(result) = self.lexical_call_result(expr) {
            return result;
        }
        if let Some(ty) = self.constructor_declaration(expr, expected, None, depth + 1) {
            return Some(ty);
        }
        // A selected constructor with invalid operands cannot be recovered
        // from the printable result name of its declaration.
        let call = match self.source_call_output(expr, expected, depth + 1, false) {
            Some(None) => return None,
            result => result.flatten(),
        };
        let ty = call
            .or_else(|| {
                (!matches!(expr.kind, ExprKind::Record { .. }))
                    .then(|| self.declared_expression_result(expr, None, 0, 0))
                    .flatten()
            })
            .or_else(|| {
                use verum_ast::UnOp;
                if let ExprKind::Unary { op, expr: inner } = &expr.kind
                    && matches!(
                        op,
                        UnOp::Ref
                            | UnOp::RefMut
                            | UnOp::RefChecked
                            | UnOp::RefCheckedMut
                            | UnOp::RefUnsafe
                            | UnOp::RefUnsafeMut
                    )
                {
                    let pointee = self.source_expression_declaration(inner, None, depth + 1)?;
                    let mutability = if matches!(
                        op,
                        UnOp::RefMut | UnOp::RefCheckedMut | UnOp::RefUnsafeMut
                    ) {
                        crate::types::Mutability::Mutable
                    } else {
                        crate::types::Mutability::Immutable
                    };
                    let tier = match op {
                        UnOp::RefChecked | UnOp::RefCheckedMut => crate::types::CbgrTier::Tier1,
                        UnOp::RefUnsafe | UnOp::RefUnsafeMut => crate::types::CbgrTier::Tier2,
                        _ => crate::types::CbgrTier::Tier0,
                    };
                    return Some(TypeRef::Reference {
                        inner: Box::new(pointee),
                        mutability,
                        tier,
                    });
                }
                self.extract_expr_type_name(expr)
                    .or_else(|| self.infer_expr_type_name(expr))
                    .or_else(|| Self::literal_default_type_name(expr))
                    .and_then(|name| self.semantic_type_in_current_scope(&name))
            })?;
        if !self.declared_type_in_scope(&ty) {
            return None;
        }
        if let Some(id) = ty.base_type_id() {
            if let Some(owner) = self.type_by_id(id) {
                let arity = match &ty {
                    TypeRef::Instantiated { args, .. } => args.len(),
                    _ => 0,
                };
                if owner.type_params.len() != arity {
                    return None;
                }
            }
        }
        if let Some(expected) = expected {
            let supplied = self.storage_operand(expected, &ty);
            return (supplied == expected).then(|| supplied.clone());
        }
        Some(ty)
    }

    /// Only parentheses and a unary sign preserve an unsuffixed literal's precision context.
    pub(super) fn contextual_float_literal(expr: &Expr) -> Option<f64> {
        let mut operand = Self::normalized_place(expr);
        let mut negative = false;
        while let ExprKind::Unary { op: verum_ast::UnOp::Neg, expr: inner } = &operand.kind {
            negative = !negative;
            operand = Self::normalized_place(inner);
        }
        let ExprKind::Literal(literal) = &operand.kind else { return None; };
        let verum_ast::LiteralKind::Float(value) = &literal.kind else { return None; };
        value.suffix.is_none().then_some(if negative { -value.value } else { value.value })
    }

    pub(super) fn result_directed_intrinsic(expr: &Expr) -> bool {
        let ExprKind::MetaFunction { name, args, .. } = &Self::normalized_place(expr).kind else { return false; };
        args.first()
            .and_then(|operand| crate::intrinsics::source::operand_name(name.as_str(), operand))
            .and_then(|name| crate::intrinsics::lookup_intrinsic(name.as_ref()))
            .is_some_and(|info| matches!(
                info.intrinsic.strategy,
                crate::intrinsics::registry::CodegenStrategy::FixedArraySplat
                    | crate::intrinsics::registry::CodegenStrategy::InitMemory { .. }
            ))
    }

    pub(super) fn admits_value_context(expr: &Expr) -> bool {
        matches!(Self::normalized_place(expr).kind,
            ExprKind::Call { .. } | ExprKind::MethodCall { .. } | ExprKind::Record { .. }
                | ExprKind::Array(_) | ExprKind::Tuple(_)
                | ExprKind::Path(_) | ExprKind::Field { .. } | ExprKind::Block(_) | ExprKind::Closure { .. }
                | ExprKind::Unsafe(_) | ExprKind::If { .. } | ExprKind::Match { .. })
            || Self::result_directed_intrinsic(expr)
            || Self::contextual_float_literal(expr).is_some()
    }

    /// A call's expected result can bind its own parameters. Fully bound
    /// parameters supply both constructor context and argument adaptations.
    pub(super) fn contextual_call_parameters(
        &self, info: &FunctionInfo, explicit: &[verum_ast::ty::GenericArg], operands: &[Expr],
        receiver: Option<&TypeRef>,
    ) -> CodegenResult<Option<Vec<Option<TypeRef>>>> {
        // Inputs remain authoritative while a body with an inferred result
        // is waiting to compile. A forward call can already borrow its slice.
        let signature = match &info.callable_signature {
            Some(TypeRef::Function { params, return_type, .. }) => Some((params, return_type)),
            _ => None,
        };
        let declarations = self.ctx.semantic_fn_params.get(&info.id);
        let count = match (signature, declarations) {
            (Some((params, _)), _) => params.len(),
            (None, Some(params)) => params.len(),
            (None, None) => return Ok(None),
        };
        let parameter = |index| match signature {
            Some((params, _)) => params.get(index),
            None => declarations?.get(index).and_then(Option::as_ref),
        };
        let mut bindings = TypeSubstitution::empty();
        self.bind_source_type_arguments(info, explicit, &mut bindings)?;
        if let (Some((_, return_type)), Some(expected)) = (signature, &self.ctx.expected_value_type) {
            let mut result_bindings = bindings.clone();
            if self.bind_source_declaration(return_type, expected, &mut result_bindings) {
                bindings = result_bindings;
            }
        }
        let offset = usize::from(info.param_names.first().is_some_and(|name| name == "self")
            && count == operands.len() + 1);
        // Bind generic parameters supplied by the receiver (e.g. `List<Edge<V, L>>.push(Edge { ... })`)
        // independently of whether any operand is a generic named callback, so contextual
        // argument expectations propagate to generic record/variant literals.
        if let Some(owner) = receiver {
            let mut from_receiver = bindings.clone();
            let bound = if offset == 0 {
                self.bind_static_receiver_declaration(info, owner, &mut from_receiver).is_some()
            } else if let Some(formal) = parameter(0) {
                self.bind_source_declaration(
                    crate::receiver_methods::pointee(formal),
                    crate::receiver_methods::pointee(owner),
                    &mut from_receiver,
                )
            } else {
                false
            };
            if bound {
                bindings = from_receiver;
            }
        }
        let named_callbacks: verum_common::List<_> = operands.iter().enumerate()
            .filter(|(i, operand)| matches!(Self::normalized_place(operand).kind, ExprKind::Path(_) | ExprKind::Field { .. })
                && self.callable_parameter_bound(info, i + offset).is_some()
                && self.selected_function_value(Self::normalized_place(operand)).ok().flatten()
                    .is_some_and(|item| !item.type_param_ids.is_empty()))
            .map(|(i, operand)| (i + offset, operand)).collect();
        if !named_callbacks.is_empty() {
            // A sibling supplies a caller-side witness regardless of whether
            // it occurs before or after the named callback in source.
            for (i, arg) in operands.iter().enumerate() {
                let slot = i + offset;
                if let Some(formal) = parameter(slot).filter(|ty| ty.is_generic())
                    && self.callable_parameter_bound(info, slot).is_none()
                    && let Some(actual) = self.declared_expression_result(arg, None, 0, 0)
                {
                    let mut from_operand = bindings.clone();
                    if self.bind_declared_operand(info, slot, formal, &actual, &mut from_operand).is_some() {
                        bindings = from_operand;
                    }
                }
            }
        }
        for (index, argument) in operands.iter().enumerate() {
            let Some(formal) = parameter(index + offset) else { continue; };
            if !formal.is_generic() { continue; }
            if self.slice_parameter_element(formal).is_none() {
                // A shared parameter can borrow an owned operand even before
                // the call's generic arguments have all been determined.
                if Self::implicit_borrow_target(formal).is_some()
                    && let Some(source) = self.source_expression_declaration(argument, None, 0)
                {
                    self.bind_implicit_call_borrow(formal, &source, &mut bindings);
                }
                continue;
            }
            let invalid = |message: &str| CodegenError::with_span(
                CodegenErrorKind::InvalidSourceSignature(message.into()), argument.span);
            let actual = self.source_expression_declaration(argument, None, 0)
                .ok_or_else(|| invalid("generic slice argument requires its source element declaration"))?;
            self.bind_declared_operand(info, index + offset, formal, &actual, &mut bindings)
                .ok_or_else(|| invalid("generic slice argument cannot satisfy its selected parameter declaration"))?;
        }
        for (slot, operand) in named_callbacks {
            let mut from_callback = bindings.clone();
            if let Some(formal) = parameter(slot)
                && let Some(actual) = self.named_callback_signature(info, slot, operand, &mut from_callback)
                && self.bind_declared_operand(info, slot, formal, &actual, &mut from_callback).is_some()
            {
                bindings = from_callback;
            }
        }
        Ok((0..count).map(|index| {
            let Some(formal) = parameter(index) else { return Some(None); };
            if fully_bound(formal, &bindings) {
                Some(Some(bindings.apply(formal).ok()?))
            } else {
                Some(None)
            }
        }).collect())
    }

    /// A projected field belongs to its instantiated record, so its free
    /// arguments are caller witnesses even when none of them is concrete yet.
    pub(super) fn declared_argument_witnesses<'a>(
        &self, id: u32, count: usize, args: impl Iterator<Item = &'a Expr>,
        captured: Option<&[Option<TypeRef>]>,
    ) -> Option<Vec<TypeRef>> {
        let info = self.ctx.lookup_function_by_id(crate::module::FunctionId(id))?;
        self.selected_argument_witnesses(info, count, args, captured)
    }

    /// Synthetic constructors share no executable ID. Bind the callable that
    /// was actually selected, preserving its nominal target and parameters.
    pub(super) fn selected_argument_witnesses<'a>(
        &self, info: &FunctionInfo, count: usize, args: impl Iterator<Item = &'a Expr>,
        captured: Option<&[Option<TypeRef>]>,
    ) -> Option<Vec<TypeRef>> {
        self.selected_argument_witnesses_in(info, count, args, captured, TypeSubstitution::empty())
    }

    pub(super) fn selected_argument_witnesses_in<'a>(
        &self, info: &FunctionInfo, count: usize, args: impl Iterator<Item = &'a Expr>,
        captured: Option<&[Option<TypeRef>]>, bindings: TypeSubstitution,
    ) -> Option<Vec<TypeRef>> {
        let bindings = self.selected_argument_bindings_in(info, count, args, captured, bindings).ok()?;
        info.type_param_ids.iter().map(|id| bindings.get(*id).cloned()).collect()
    }

    /// An unescaped empty allocation owns no element yet. Use the nominal
    /// method's other arguments to instantiate its receiver before dispatch.
    pub(super) fn constrain_open_list_receiver(
        &mut self, receiver: &Expr, method: &str, args: &[Expr], explicit: &[verum_ast::ty::GenericArg],
    ) -> CodegenResult<()> {
        let Some(name) = Self::named_place_binding(receiver) else { return Ok(()); };
        let Some(binding) = self.ctx.lookup_var(name) else { return Ok(()); };
        let Some(owner) = binding.pending_list_element else { return Ok(()); };
        if !self.ctx.array_result_facts.is_fresh_list(binding.reg) { return Ok(()); }
        let Some(nominal) = self.declaration_type_name(&TypeRef::Concrete(owner), 0) else { return Ok(()); };
        let Some(key) = self.registered_receiver_method(&nominal, method) else { return Ok(()); };
        let Some(info) = self.ctx.lookup_qualified_function(&key) else { return Ok(()); };
        if !self.has_declared_method_receiver(info)? { return Ok(()); }
        let Some(TypeRef::Function { params, .. }) = &info.callable_signature else { return Ok(()); };
        let Some(first) = params.first() else { return Ok(()); };
        let carrier = crate::receiver_methods::pointee(first);
        if carrier.base_type_id() != Some(owner) { return Ok(()); }
        let mut bindings = TypeSubstitution::empty();
        self.bind_source_type_arguments(info, explicit, &mut bindings)?;
        let operands = (1..).zip(args);
        let Ok(bindings) = self.bind_indexed_operands(info, args.len() + 1, operands, None, bindings)
        else { return Ok(()); };
        if !fully_bound(carrier, &bindings) { return Ok(()); }
        let Ok(inferred) = bindings.apply(carrier) else { return Ok(()); };
        if !self.declared_type_in_scope(&inferred) { return Ok(()); }
        self.ctx.lookup_var_mut(name).unwrap().pending_list_element = None;
        self.publish_resolved_binding_type(name, &inferred);
        Ok(())
    }

    /// Inference may leave a declaration-owned slot open for explicit arguments.
    /// Failed evidence is distinct from a successful, incomplete substitution.
    pub(super) fn selected_argument_bindings_in<'a>(
        &self, info: &FunctionInfo, count: usize, args: impl Iterator<Item = &'a Expr>,
        captured: Option<&[Option<TypeRef>]>, bindings: TypeSubstitution,
    ) -> CodegenResult<TypeSubstitution> {
        self.bind_indexed_operands(info, count, args.enumerate(), captured, bindings)
    }

    /// Interpret labels against the selected nominal declaration. Both the
    /// pre-emission witness pass and the stores visit values in source order.
    pub(super) fn constructor_operands<'a>(
        &self, function: &FunctionInfo, args: &'a [Expr],
    ) -> CodegenResult<verum_common::List<(usize, &'a Expr)>> {
        if args.len() != function.param_count {
            return Err(CodegenError::new(CodegenErrorKind::WrongArgumentCount {
                expected: function.param_count, found: args.len(),
                function: function.return_type_name.clone().unwrap_or_default(),
            }));
        }
        if !args.iter().any(|arg| matches!(arg.kind, ExprKind::NamedArg { .. })) {
            return Ok(args.iter().enumerate().collect());
        }
        let invalid = || CodegenError::new(CodegenErrorKind::InvalidSourceSignature(
            "constructor labels require the selected nominal field declaration".into()));
        let owner = function.nominal_constructor_type().and_then(|id| self.type_by_id(id))
            .filter(|owner| owner.fields.len() == args.len()).ok_or_else(invalid)?;
        let mut fields = verum_common::Map::with_capacity(args.len());
        for (index, field) in owner.fields.iter().enumerate() {
            let name = self.ctx.strings.get(field.name.0 as usize).ok_or_else(invalid)?.as_str();
            if name.is_empty() || function.param_names.get(index).map(String::as_str) != Some(name)
                || fields.insert(name, index).is_some() {
                return Err(invalid());
            }
        }
        let mut used = verum_common::Set::with_capacity(args.len());
        args.iter().enumerate().map(|(position, arg)| {
            let (index, value) = match &arg.kind {
                ExprKind::NamedArg { name, value } => {
                    let index = fields.get(&name.as_str()).copied().ok_or_else(|| CodegenError::with_span(
                        CodegenErrorKind::InvalidSourceSignature(
                            format!("unknown constructor field `{}`", name.as_str())), arg.span))?;
                    (index, value.as_ref())
                }
                _ => (position, arg),
            };
            if !used.insert(index) {
                return Err(CodegenError::with_span(CodegenErrorKind::InvalidSourceSignature(
                    format!("duplicate constructor field `{}`", function.param_names[index])), arg.span));
            }
            Ok((index, value))
        }).collect()
    }

    pub(super) fn bind_indexed_operands<'a>(
        &self, info: &FunctionInfo, count: usize, args: impl Iterator<Item = (usize, &'a Expr)>,
        captured: Option<&[Option<TypeRef>]>, mut bindings: TypeSubstitution,
    ) -> CodegenResult<TypeSubstitution> {
        let invalid = |message: String| CodegenError::new(CodegenErrorKind::TypeInference(message));
        let missing = |index: usize| invalid(format!(
            "missing source argument evidence for parameter {} (`{}`)", index + 1,
            info.param_names.get(index).map(String::as_str).unwrap_or("_")));
        if count > info.param_count {
            return Err(invalid(format!("call takes {} arguments but received {count}", info.param_count)));
        }
        for index in count..info.param_count {
            let constant = self.declared_callable_descriptors.get(&info.id)
                .and_then(|declaration| declaration.params.get(index))
                .is_some_and(|parameter| parameter.default.is_some());
            let expression = self.declared_callable_defaults.get(&info.id)
                .and_then(|scope| scope.defaults.get(index)).is_some_and(Option::is_some);
            if !constant && !expression { return Err(missing(index)); }
        }
        if info.type_param_ids.is_empty() { return Ok(bindings); }
        // Async, generator and contextual functions do not have an ordinary
        // synchronous function result. Their source parameter declarations
        // still bind generic witnesses, independently of the result carrier.
        let signature = match info.callable_signature.as_ref() {
            Some(TypeRef::Function { params, return_type, .. }) => Some((params, return_type)),
            _ => None,
        };
        let declared = self.ctx.semantic_fn_params.get(&info.id);
        let parameter = |index| signature.and_then(|(params, _)| params.get(index))
            .or_else(|| declared?.get(index).and_then(Option::as_ref));
        // A dependent input may lack a complete semantic TypeRef. Check
        // its storage against the actual operand only once the call has
        // independently bound its generics. Erasure cannot infer a missing
        // generic or supply a refinement.
        let bound_carrier = |index, bindings: &TypeSubstitution| {
            if parameter(index).is_some() { return None; }
            self.dependent_parameter_carrier(info, index)
                .filter(|ty| ty.is_generic() && fully_bound(ty, bindings))
        };
        if let (Some((_, return_type)), Some(expected)) = (signature, self.ctx.expected_value_type.as_ref()) {
            // A surrounding call can have a different result than this operand.
            // A failed structural match contributes no partial substitutions.
            let mut result_bindings = bindings.clone();
            if self.bind_source_declaration(return_type, expected, &mut result_bindings) {
                bindings = result_bindings;
            }
        }
        for (index, arg) in args {
            let dependent = bound_carrier(index, &bindings);
            let Some(formal) = parameter(index).or(dependent.as_ref()) else {
                if self
                    .refined_parameter_carrier(info, index)
                    .is_some_and(|carrier| !carrier.is_generic())
                {
                    continue;
                }
                return Err(missing(index));
            };
            if !formal.is_generic() { continue; }
            let expected = fully_bound(formal, &bindings).then(|| bindings.apply(formal).ok()).flatten();
            // An unsuffixed literal has the selected scalar carrier only when
            // its value fits that declaration. Other operands keep their
            // evaluated receipts even after a move consumes their source place.
            let contextual_literal = expected.as_ref()
                .and_then(|expected| self.contextual_numeric_literal(arg, expected));
            let packed = expected.as_ref().filter(|ty|
                matches!(ty, TypeRef::Reference { inner, .. } if matches!(inner.as_ref(), TypeRef::Dynamic(_)))
                    && self.ctx.declared_result_types.get(&arg.span).and_then(Option::as_ref) == Some(*ty));
            let actual = if let Some(packed) = packed {
                Some(packed.clone())
            } else if let Some(literal) = contextual_literal {
                literal
            } else if let Some(actual) = captured.and_then(|arguments| arguments.get(index)).and_then(Option::as_ref) {
                Some(actual.clone())
            } else if expected.is_some() && matches!(Self::normalized_place(arg).kind, ExprKind::Record { base: None, .. }) {
                self.constructor_declaration(arg, expected.as_ref(), None, 0)
            } else if matches!(
                Self::normalized_place(arg).kind, ExprKind::Call { .. } | ExprKind::MethodCall { .. }
                    | ExprKind::Field { .. } | ExprKind::Array(_)
            ) {
                if matches!(formal, TypeRef::Reference { .. }) {
                    self.source_expression_declaration(arg, None, 0)
                        .or_else(|| {
                            let expected = expected.as_ref()?;
                            self.source_expression_declaration(arg, Some(expected), 0)
                                .or_else(|| {
                                    // An implicit shared borrow applies *after* the
                                    // constructor is instantiated. Use the bound
                                    // pointee for missing owner arguments only.
                                    // The constructor still proves its own nominal
                                    // identity, payload and explicit type arguments.
                                    let (inner, _) = Self::implicit_borrow_target(expected)?;
                                    self.constructor_declaration(arg, Some(inner), None, 0)
                                })
                        })
                } else {
                    self.source_expression_declaration(arg, expected.as_ref(), 0)
                }
            } else {
                self.compiled_callable_signature(arg).cloned().or_else(||
                    self.declared_expression_result(arg, None, 0, 0)).or_else(|| {
                    // A literal binding a still-free formal has the language's
                    // literal type. No register or rendered variable hint is evidence.
                    Self::literal_default_type_name(arg)
                        .and_then(|name| self.semantic_type_in_current_scope(&name))
                })
            };
            if std::env::var_os("VERUM_TRACE_MONO").is_some() {
                eprintln!("[declared-operand] function={:?} slot={index} formal={formal:?} actual={actual:?}", info.id);
            }
            let display = |ty: &TypeRef| self.declaration_type_name(ty, 0).unwrap_or_else(|| format!("{ty:?}"));
            let diagnosis = |reason: &str, actual: Option<&TypeRef>| {
                let name = info.param_names.get(index).map(String::as_str).unwrap_or("_");
                let wanted = expected.as_ref().unwrap_or(formal);
                let mut message = format!("{reason} source argument evidence for `{name}` (argument {}), expected {}", index + 1, display(wanted));
                if let Some(ty) = actual { message.push_str(&format!(", found {}", display(ty))); }
                invalid(message).at_source(arg.span)
            };
            let actual = actual.ok_or_else(|| diagnosis("missing", None))?;
            // Method receiver syntax also permits an exclusive borrow. All
            // regular operands use the selected call's shared-borrow rule.
            let formal = match formal {
                TypeRef::Reference { inner, .. } if index == 0
                    && !matches!(actual, TypeRef::Reference { .. })
                    && self.has_declared_method_receiver(info)? => inner.as_ref(),
                _ => formal,
            };
            let actual = &actual;
            let accepted = self.bind_declared_operand(info, index, formal, actual, &mut bindings);
            if std::env::var_os("VERUM_TRACE_MONO").is_some() {
                let bound: verum_common::List<_> = info.type_param_ids.iter().map(|id| (id, bindings.get(*id))).collect();
                eprintln!("[declared-call] function={:?} slot={index} formal={formal:?} actual={actual:?} accepted={} bindings={bound:?}", info.id, accepted.is_some());
            }
            accepted.ok_or_else(|| diagnosis("conflicting", Some(actual)))?;
            self.complete_declared_callable_arguments(info, &mut bindings)
                .ok_or_else(|| diagnosis("conflicting", Some(actual)))?;
        }
        // Omitted arguments are real producers emitted from this declaration's
        // defaults. Their receipts can bind an otherwise unconstrained slot;
        // neither the omitted syntax nor the formal type supplies that evidence.
        for index in count..info.param_count {
            let dependent = bound_carrier(index, &bindings);
            let Some(formal) = parameter(index).or(dependent.as_ref()) else {
                if self
                    .refined_parameter_carrier(info, index)
                    .is_some_and(|carrier| !carrier.is_generic())
                {
                    continue;
                }
                return Err(missing(index));
            };
            if !formal.is_generic() { continue; }
            let expected = fully_bound(formal, &bindings).then(|| bindings.apply(formal).ok()).flatten();
            let contextual_literal = expected.as_ref().and_then(|expected|
                self.declared_callable_defaults.get(&info.id)?.defaults.get(index)?.as_ref()
                    .and_then(|expression| self.contextual_numeric_literal(expression, expected)));
            let actual = match contextual_literal {
                Some(literal) => literal.ok_or_else(|| missing(index))?,
                None => captured.and_then(|args| args.get(index)).and_then(Option::as_ref)
                    .cloned().ok_or_else(|| missing(index))?,
            };
            self.bind_declared_operand(info, index, formal, &actual, &mut bindings)
                .and_then(|()| self.complete_declared_callable_arguments(info, &mut bindings))
                .ok_or_else(|| missing(index))?;
        }
        self.complete_declared_callable_arguments(info, &mut bindings)
            .ok_or_else(|| invalid("conflicting source argument evidence for the selected callable's bounds".into()))?;
        Ok(bindings)
    }

    pub(super) fn bind_static_receiver_declaration(
        &self, function: &FunctionInfo, owner: &TypeRef, bindings: &mut TypeSubstitution,
    ) -> Option<()> {
        let descriptor = self.declared_callable_descriptors.get(&function.id)?;
        if descriptor.source_signature.as_ref()?.is_method() { return None; }
        let declared_owner = descriptor.source_receiver.as_ref()?;
        self.bind_source_declaration(declared_owner, crate::receiver_methods::pointee(owner), bindings)
            .then_some(())
    }

    /// The receiver of a factory inside an implementation is a type in the
    /// caller's scope. Its arguments may be reordered, specialized or absent
    /// from the enclosing method's own generic parameters.
    pub(super) fn lexical_factory_receiver(&self, receiver: &Expr) -> Option<&TypeRef> {
        let ExprKind::Path(path) = &receiver.kind else { return None; };
        let name = path.as_ident()?.as_str();
        let owner = self.current_impl_receiver.as_ref().filter(|owner| owner.semantic)?;
        if name == "Self" { return Some(&owner.ty); }
        if self.is_value_receiver_binding(name) { return None; }
        (self.nominal_type_id(name)? == owner.ty.base_type_id()?).then_some(&owner.ty)
    }

    /// A receiver can determine F without mentioning the result parameter in
    /// its own nominal arguments. Only F's declared callable bound can then
    /// determine that residual slot; caller and callee IDs remain separate.
    pub(super) fn complete_declared_callable_arguments(
        &self, function: &FunctionInfo, bindings: &mut TypeSubstitution,
    ) -> Option<()> {
        let declaration = self.declared_callable_descriptors.get(&function.id)
            .or_else(|| self.functions.iter().find(|body| body.descriptor.id == function.id)
                .map(|body| &body.descriptor));
        let Some(declaration) = declaration else { return Some(()); };
        loop {
            let before = bindings.len();
            self.complete_declared_associated_arguments(function, declaration, bindings)?;
            for parameter in &declaration.type_params {
                let actual = match bindings.get(parameter.id) {
                    Some(signature @ TypeRef::Function { .. }) => Some(signature),
                    Some(TypeRef::Generic(id)) => self.ctx.registers.callable_bound_signatures.get(id),
                    // A reference can be passed to a declared &F parameter, where
                    // F binds to its pointee. A reference bound to F itself cannot
                    // be dispatched as a closure, even if the result is known.
                    Some(TypeRef::Reference { .. }) if parameter.type_bounds.iter()
                        .any(|bound| matches!(bound, TypeRef::Function { .. })) => return None,
                    _ => None,
                };
                let Some(actual) = actual.cloned() else { continue; };
                for bound in &parameter.type_bounds {
                    if matches!(bound, TypeRef::Function { .. }) {
                        let bound = self.callable_declaration_type(function, bound)?;
                        self.bind_callable_operand(&bound, &actual, bindings).then_some(())?;
                    }
                }
            }
            if bindings.len() == before { return Some(()); }
        }
    }

    pub(super) fn bind_declared_operand(&self, function: &FunctionInfo, index: usize, formal: &TypeRef,
        actual: &TypeRef, bindings: &mut TypeSubstitution) -> Option<()> {
        if matches!((formal, actual), (TypeRef::Rank2Function { .. }, TypeRef::Rank2Function { .. })) {
            if self.bind_source_declaration(formal, actual, bindings) { return Some(()); }
            // Owned callable results can have a narrower computational allowance.
            // Match the whole telescope together, preserving its locally bound types.
            let mut expected = self.expand_signature_aliases(formal)?;
            let supplied = self.body_declaration_type(actual)?;
            let mut destination = &mut expected;
            let mut source = &supplied;
            for _ in 0..crate::types::MAX_TYPE_REF_DEPTH {
                let (required_async, required_result, actual_async, actual_result) = match (destination, source) {
                    (TypeRef::Rank2Function { is_async, return_type, .. },
                     TypeRef::Rank2Function { is_async: observed, return_type: produced, .. })
                    | (TypeRef::Function { is_async, return_type, .. },
                       TypeRef::Function { is_async: observed, return_type: produced, .. }) =>
                        (is_async, return_type, observed, produced),
                    _ => break,
                };
                if *actual_async && !*required_async { return None; }
                *required_async = *actual_async;
                destination = required_result;
                source = actual_result;
            }
            return self.bind_source_declaration(&expected, &supplied, bindings).then_some(());
        }
        let slice = self.declared_slice_argument_type(formal, actual);
        let slice_formal = slice.as_ref().and_then(|_| self.expand_declared_alias(formal.clone()));
        let formal = slice_formal.as_ref().unwrap_or(formal);
        let actual = slice.as_ref().unwrap_or(actual);
        // A selected owned alias can be passed to its exact unrefined base.
        // Keep a Generic formal's nominal witness and every nested argument
        // unchanged; writable reference carriers remain invariant below.
        let adapted = match (formal, actual.base_type_id()) {
            (TypeRef::Concrete(formal_id), Some(actual_id))
                if self.type_by_id(*formal_id).is_none_or(|declaration|
                    declaration.kind != TypeKind::Alias)
                    && self.type_by_id(actual_id).is_some_and(|declaration|
                        declaration.kind == TypeKind::Alias)
                    && !matches!(actual, TypeRef::Reference { .. }) =>
                self.expand_declared_alias(actual.clone()).filter(|base| base == formal),
            _ => None,
        };
        let actual = adapted.as_ref().unwrap_or(actual);
        // Only a parameter already bound in the caller's scope can require
        // the pointee. An unconstrained T retains the supplied borrow as T.
        let destination = (matches!(actual, TypeRef::Reference { .. }) && fully_bound(formal, bindings))
            .then(|| bindings.apply(formal).ok()).flatten();
        let actual = destination.as_ref().and_then(|expected| Self::borrowed_pointee_for(actual, expected))
            .unwrap_or(actual);
        // A checked call can adapt the outer reference carrier. Its witness
        // still describes the same pointee. Keep nested qualifiers exact and
        // never infer write capability from an immutable argument.
        let mut widened_ref_pointee = None;
        let (formal, actual) = if let Some((pointee, _)) = self.bind_implicit_call_borrow(formal, actual, bindings) {
            (pointee, actual)
        } else if let (TypeRef::Reference { inner: expected, mutability: expected_access, .. },
            TypeRef::Reference { inner: supplied, mutability: supplied_access, .. }) = (formal, actual)
        {
            if *expected_access == Mutability::Mutable && *supplied_access != Mutability::Mutable {
                return None;
            }
            if *expected_access == Mutability::Immutable
                && let (TypeRef::Concrete(formal_id), Some(actual_id)) = (expected.as_ref(), supplied.base_type_id())
                && self.type_by_id(*formal_id).is_none_or(|d| d.kind != TypeKind::Alias)
                && self.type_by_id(actual_id).is_some_and(|d| d.kind == TypeKind::Alias)
            {
                widened_ref_pointee = self
                    .expand_declared_alias(supplied.as_ref().clone())
                    .filter(|base| base == expected.as_ref());
            }
            (
                expected.as_ref(),
                widened_ref_pointee.as_ref().unwrap_or(supplied.as_ref()),
            )
        } else {
            (formal, actual)
        };
        self.bind_callable_operand(formal, actual, bindings).then_some(())?;
        if matches!(formal, TypeRef::Generic(_)) && matches!(actual, TypeRef::Function { .. })
            && let Some(bound) = self.callable_parameter_bound(function, index)
        {
            let bound = self.callable_declaration_type(function, bound)?;
            self.bind_callable_operand(&bound, actual, bindings).then_some(())?;
        }
        Some(())
    }

    pub(super) fn implicit_borrow_target(formal: &TypeRef) -> Option<(&TypeRef, verum_ast::UnOp)> {
        use crate::types::CbgrTier;
        let TypeRef::Reference { inner, mutability: Mutability::Immutable, tier } = formal else { return None };
        if matches!(inner.as_ref(), TypeRef::Slice(_) | TypeRef::Dynamic(_)) { return None; }
        let op = match tier {
            CbgrTier::Tier0 => verum_ast::UnOp::Ref,
            CbgrTier::Tier1 => verum_ast::UnOp::RefChecked,
            CbgrTier::Tier2 => return None,
        };
        Some((inner, op))
    }

    /// Prefer a borrow already supplied by the caller. Only an exact match
    /// for the pointee can introduce another reference at the call boundary.
    pub(super) fn bind_implicit_call_borrow<'a>(&self, formal: &'a TypeRef, source: &TypeRef,
        bindings: &mut TypeSubstitution) -> Option<(&'a TypeRef, verum_ast::UnOp)> {
        let (inner, op) = Self::implicit_borrow_target(formal)?;
        if *source == TypeRef::Concrete(crate::types::TypeId::NEVER)
            || matches!(source, TypeRef::Reference { inner: supplied, .. }
                if self.bind_source_declaration(inner, supplied, &mut bindings.clone()))
        {
            return None;
        }
        let mut inferred = bindings.clone();
        if !self.bind_source_declaration(inner, source, &mut inferred) { return None; }
        *bindings = inferred;
        Some((inner, op))
    }

    /// A diverging callback supplies no result, so it satisfies a selected
    /// result type without changing that type's witness. This is covariance
    /// at the function boundary, not equality of Never with another type.
    pub(super) fn bind_callable_operand(&self, formal: &TypeRef, actual: &TypeRef,
        bindings: &mut TypeSubstitution) -> bool {
        if let (TypeRef::Function { is_async: expected_async, params: expected_params,
                return_type: expected_result, contexts: expected_contexts },
            TypeRef::Function { is_async, params, return_type, contexts }) = (formal, actual)
        {
            // This boundary checks a callable allowance, not type equality.
            // A synchronous producer also satisfies an async-capable bound;
            // the opposite direction would admit an undeclared computation.
            if (*is_async && !*expected_async) || expected_contexts != contexts || expected_params.len() != params.len() {
                return false;
            }
            let mut selected = bindings.clone();
            let diverges = return_type.as_ref() == &TypeRef::Concrete(TypeId::NEVER);
            if !expected_params.iter().zip(params).all(|(expected, supplied)|
                self.bind_source_declaration(expected, supplied, &mut selected))
            {
                // A later input or result can supply the receiver of an
                // earlier projection. Retry the whole open signature with
                // the allowances already checked at this boundary.
                if fully_bound(formal, bindings) { return false; }
                let Some(mut required) = self.expand_signature_aliases(formal) else { return false; };
                let TypeRef::Function { is_async: allowed, return_type: output, .. } = &mut required
                    else { return false; };
                *allowed = *is_async;
                if diverges { **output = TypeRef::Concrete(TypeId::NEVER); }
                return self.bind_source_declaration(&required, actual, bindings);
            }
            if !diverges && !self.bind_source_declaration(expected_result, return_type, &mut selected) {
                return false;
            }
            *bindings = selected;
            return true;
        }
        self.bind_source_declaration(formal, actual, bindings)
    }

    /// Only the callable's explicit slots are named at the call site. An
    /// impl receiver can contribute additional parameters to its full roster.
    pub(super) fn bind_source_type_arguments(
        &self,
        function: &FunctionInfo,
        arguments: &[verum_ast::ty::GenericArg],
        bindings: &mut TypeSubstitution,
    ) -> CodegenResult<()> {
        let slots = &function.explicit_type_param_ids;
        let invalid = |message: &str| CodegenError::new(CodegenErrorKind::TypeInference(message.into()));
        if arguments.len() > slots.len() {
            return Err(invalid("explicit generic argument exceeds the selected declaration's roster"));
        }
        let mut expected_bindings = TypeSubstitution::empty();
        let result = match function.callable_signature.as_ref() {
            Some(TypeRef::Function { return_type, .. }) => Some(return_type.as_ref()),
            _ => function.return_type.as_ref(),
        };
        if let (Some(result), Some(expected)) = (result, self.ctx.expected_value_type.as_ref()) {
            if !self.bind_source_declaration(result, expected, &mut expected_bindings) {
                expected_bindings = TypeSubstitution::empty();
            }
        }
        for (index, (slot, argument)) in slots.iter().zip(arguments).enumerate() {
            let expected = slot.and_then(|id| expected_bindings.get(id).or_else(|| bindings.get(id)));
            // A source hole is an obligation for the completed call. Without
            // context it contributes no binding yet; final witness encoding
            // still resolves and checks the entire explicit argument.
            if expected.is_none() && argument.type_for_declared_slot()
                .is_some_and(|ty| Self::explicit_type_contains_hole(&ty)) {
                continue;
            }
            let Some(actual) = self.callable_argument_witness(function, index, argument, expected, |id| bindings.get(id))? else { continue; };
            let id = slot.ok_or_else(|| invalid("generic argument has no declared slot"))?;
            // The caller supplied this witness explicitly. A normalization for
            // value compatibility must not turn `Source<Key>` into `Source<Int>`.
            if !self.declared_type_in_scope(&actual)
                || bindings.get(id).is_some_and(|bound| bound != &actual)
            {
                return Err(invalid("explicit generic argument conflicts with its declared witness"));
            }
            bindings.bind(id, actual);
        }
        Ok(())
    }

    /// An in-scope callee shadows every module declaration, even when its
    /// result cannot be recovered. The outer option records that distinction.
    pub(super) fn lexical_call_result(&self, expr: &Expr) -> Option<Option<TypeRef>> {
        self.lexical_call_output(expr, false)
    }

    fn lexical_call_output(&self, expr: &Expr, awaited: bool) -> Option<Option<TypeRef>> {
        let ExprKind::Call { func, args, .. } = &expr.kind else { return None };
        let callee = Self::normalized_place(func);
        let mut root = callee;
        while let ExprKind::Field { expr: base, .. }
            | ExprKind::Unary { op: verum_ast::UnOp::Deref, expr: base } = &root.kind
        {
            root = Self::normalized_place(base);
        }
        self.ctx.lookup_var(Self::named_place_binding(root)?)?;
        let result = self.declared_expression_result(callee, None, 0, 0).and_then(|ty| {
            let callable = match &ty {
                TypeRef::Reference { inner, tier: crate::types::CbgrTier::Tier0 | crate::types::CbgrTier::Tier1, .. } => inner.as_ref(),
                _ => &ty,
            };
            let signature = match callable {
                TypeRef::Generic(id) => self.ctx.registers.callable_bound_signatures.get(id)?,
                _ => callable,
            };
            let TypeRef::Function { is_async, params, return_type, .. } = signature else { return None };
            (params.len() == args.len() && (!awaited || *is_async)).then(|| (**return_type).clone())
        });
        Some(result)
    }

    /// Resolve a source call in its retained lexical environment. A mount is
    /// an explicit binding even when its target cannot be linked; it must not
    /// fall through to an unrelated declaration or an ambient builtin.
    pub(super) fn lookup_source_function(&self, name: &str, arity: usize) -> Option<&FunctionInfo> {
        if !name.contains('.') && !name.contains("::")
            && let Some(selected) = self.source_mounted_function(name, arity)
        {
            return selected.ok();
        }
        self.ctx.lookup_function_with_arity_in_scope(name, arity)
    }

    pub(super) fn source_call_declaration(
        &self,
        expr: &Expr,
        expected: Option<&TypeRef>,
        depth: usize,
    ) -> Option<TypeRef> {
        self.source_call_output(expr, expected, depth, false).flatten()
    }

    /// An eager async callable produces its declared output at the first await.
    /// A synchronous factory may return a Future that has a separate poll output.
    pub(super) fn eager_call_output(
        &self, expr: &Expr, expected: Option<&TypeRef>, depth: usize,
    ) -> CodegenResult<Option<TypeRef>> {
        if depth >= 64 { return Ok(None); }
        if let Some(Some(output)) = self.source_call_output(expr, expected, depth, true) {
            return Ok(Some(output));
        }
        self.bound_async_method_output(expr).transpose()
    }

    /// Some(None) is a selected binding whose operands failed to establish
    /// a result. In particular a nominal constructor owns its field evidence.
    fn source_call_output(
        &self, expr: &Expr, expected: Option<&TypeRef>, depth: usize, awaited: bool,
    ) -> Option<Option<TypeRef>> {
        if depth >= 64 {
            return None;
        }
        if let Some(result) = self.lexical_call_output(expr, awaited) {
            return Some(result);
        }
        let output = |function: &FunctionInfo, owner: Option<&TypeRef>,
                      type_args: &[verum_ast::ty::GenericArg], args: &[Expr]| {
            if awaited && !function.is_async { return None; }
            let result = self.source_call_result(function, owner, type_args, args, expected, depth);
            (result.is_some() || function.nominal_constructor_type().is_some()).then_some(result)
        };
        let (name, type_args, args) = match &expr.kind {
            ExprKind::Call {
                func,
                type_args,
                args,
            } => {
                if let Some(function) = self.selected_function_path(func).ok()? {
                    return output(function, None, type_args, args);
                }
                let ExprKind::Path(path) = &func.kind else {
                    return None;
                };
                (path.to_string(), type_args, args)
            }
            ExprKind::MethodCall {
                receiver,
                method,
                type_args,
                args,
            } => {
                // Chained receivers need the result before the inner CallM is
                // emitted. Use the same declaration as the dispatch itself.
                if !awaited && let ExprKind::Path(path) = &receiver.kind
                    && let Some(name) = path.as_ident()
                    && self.ctx.is_required_context(name.as_str())
                {
                    let context = self.ctx.resolve_context_alias(name.as_str());
                    let owner = self.declared_context_owner(&context).ok()?;
                    return Some(self.context_protocol_result(&owner, method.as_str(), args.len()));
                }
                if let Some(owner) = self.lexical_factory_receiver(receiver)
                    && let Some((callable, owner)) = self.declared_static_receiver_method(owner, method.as_str(), args.len()).ok()?
                {
                    // A bare nominal can be specialized by the surrounding
                    // call. Explicit Self always denotes this implementation.
                    if Self::named_place_binding(receiver) != Some("Self")
                        && let Some(result) = output(callable, None, type_args, args)
                    {
                        return Some(result);
                    }
                    return output(callable, Some(&owner), type_args, args);
                }
                if let ExprKind::Path(path) = &receiver.kind
                    && let Some(ident) = path.as_ident()
                    && !self.is_value_receiver_binding(ident.as_str())
                    && !self.unit_instance_call(receiver, method.as_str(), args, type_args, depth + 1).ok()?
                    && let Some(id) = self.nominal_type_id(ident.as_str())
                {
                    let expanded = self.expand_declared_alias(TypeRef::Concrete(id));
                    let resolved_id = expanded
                        .as_ref()
                        .and_then(TypeRef::base_type_id)
                        .unwrap_or(id);
                    let canonical = self
                        .type_by_id(resolved_id)
                        .and_then(|ty| self.type_declaration_identity(ty));
                    let key = canonical
                        .as_deref()
                        .and_then(|owner| self.registered_receiver_method(owner, method.name.as_str()))
                        .or_else(|| self.registered_receiver_method(ident.as_str(), method.name.as_str()))?;
                    let callable = self.ctx.lookup_qualified_function(&key)?;
                    if callable.param_names.first().is_some_and(|name| name == "self") {
                        return None;
                    }
                    let owner = expanded.filter(|ty| matches!(ty, TypeRef::Instantiated { .. }));
                    return output(callable, owner.as_ref(), type_args, args);
                }
                match self.scalar_operand_method(receiver, method.as_str(), args.len(), Self::checked_instance_source(expr)) {
                    Ok(Some((_, function, owner))) => return output(function, Some(&owner), type_args, args),
                    Err(_) => return Some(None),
                    Ok(None) => {}
                }
                if let Some(receiver) = self.source_expression_declaration(receiver, None, depth + 1) {
                    if let Some((function, owner)) = self.declared_static_receiver_method(&receiver, method.as_str(), args.len()).ok()? {
                        return output(function, Some(&owner), type_args, args);
                    }
                    let selected = self.declared_receiver_call(
                        &receiver, method.name.as_str(), args, type_args, depth + 1,
                    ).ok()??;
                    return match selected {
                        super::expressions::index_projection::DeclaredReceiverMethod::Function(function, owner) =>
                            output(function, Some(&owner), type_args, args),
                        super::expressions::index_projection::DeclaredReceiverMethod::Application(selected) =>
                            (!awaited || selected.is_async).then_some(Some(selected.output)),
                        super::expressions::index_projection::DeclaredReceiverMethod::Protocol(member) =>
                            (member.is_async == awaited).then_some(Some(member.output)),
                    };
                }
                // Dotted free functions and static methods use the same source
                // namespace grammar. Flatten only namespace paths; a value
                // receiver needs a separately established self declaration.
                let mut parts = self.try_flatten_module_path_resolved(receiver)?;
                parts.push(method.name.to_string());
                if let Some((_, function)) = self.resolve_qualified_source_call(&parts, args.len()) {
                    return output(&function, None, type_args, args);
                }
                (parts.join("."), type_args, args)
            }
            _ => return None,
        };
        let function = self.lookup_source_function(&name, args.len())?;
        output(function, None, type_args, args)
    }

    /// Return `(params, return_type)` for a direct call declaration.
    /// Non-contextual callables supply `function.callable_signature`; contextual
    /// (`using [...]`) non-generator callables intentionally omit first-class
    /// `callable_signature` (so archive-local `ContextRef`s never leak into
    /// function values) but retain complete `semantic_params` and `semantic_return`
    /// on their declared descriptor for direct call-site typing.
    /// Non-refined dependent/cubical/universe callables likewise supply complete
    /// storage carriers without erasing any refinement predicate.
    pub(super) fn declared_call_signature(
        &self,
        function: &FunctionInfo,
    ) -> Option<(Vec<TypeRef>, TypeRef)> {
        if let Some(TypeRef::Function { params, return_type, .. }) =
            function.callable_signature.as_ref()
        {
            return Some((params.clone(), (**return_type).clone()));
        }
        if function.is_generator {
            return None;
        }
        let descriptor = self
            .declared_callable_descriptors
            .get(&function.id)
            .or_else(|| {
                self.functions
                    .iter()
                    .find(|body| body.descriptor.id == function.id)
                    .map(|body| &body.descriptor)
            })?;
        if descriptor.is_generator {
            return None;
        }
        let contextual = !function.contexts.is_empty() && !descriptor.contexts.is_empty();
        if let Some(return_type) = descriptor.semantic_return.as_ref()
            && let Some(semantic_params) = descriptor.semantic_params.as_ref()
            && semantic_params.len() == function.param_count
            && let Some(params) = semantic_params.iter().cloned().collect::<Option<Vec<_>>>()
        {
            return contextual.then(|| (params, return_type.clone()));
        }
        let signature = descriptor.source_signature.as_ref()?;
        if signature.is_generator || signature.is_variadic || signature.extern_abi.is_some() {
            return None;
        }
        let return_type = descriptor
            .semantic_return
            .clone()
            .or_else(|| self.dependent_return_carrier(function))?;
        let params: Vec<TypeRef> = if let Some(semantic_params) = descriptor.semantic_params.as_ref()
            && semantic_params.len() == function.param_count
        {
            semantic_params
                .iter()
                .enumerate()
                .map(|(i, ty)| {
                    ty.clone()
                        .or_else(|| self.dependent_parameter_carrier(function, i))
                })
                .collect::<Option<_>>()?
        } else {
            (0..function.param_count)
                .map(|i| self.dependent_parameter_carrier(function, i))
                .collect::<Option<_>>()?
        };
        Some((params, return_type))
    }

    pub(super) fn source_call_result(
        &self,
        function: &FunctionInfo,
        receiver: Option<&TypeRef>,
        type_args: &[verum_ast::ty::GenericArg],
        args: &[Expr],
        expected: Option<&TypeRef>,
        depth: usize,
    ) -> Option<TypeRef> {
        if let Some((_, return_type)) = self.declared_call_signature(function) {
            let bindings =
                self.source_call_bindings(function, receiver, type_args, args, expected, depth)?;
            return fully_bound(&return_type, &bindings)
                .then(|| bindings.apply(&return_type).ok())
                .flatten();
        }
        // Non-refined dependent/cubical return types (e.g. `HottPath<A>(x, x)`
        // -> `Unit`) erase no refinement predicate and carry a fixed storage
        // carrier when independent of free generic parameters.
        if let Some(carrier) = self.dependent_return_carrier(function)
            && !carrier.is_generic()
        {
            return Some(carrier);
        }
        None
    }

    pub(super) fn source_call_bindings(
        &self, function: &FunctionInfo, receiver: Option<&TypeRef>,
        type_args: &[verum_ast::ty::GenericArg], args: &[Expr], expected: Option<&TypeRef>, depth: usize,
    ) -> Option<TypeSubstitution> {
        let (params, return_type) = self.declared_call_signature(function)?;
        self.bind_source_call_operands(function, &params, receiver, type_args, args,
            expected.map(|expected| (&return_type, expected)), depth)
    }

    pub(super) fn bind_source_call_operands(
        &self, function: &FunctionInfo, params: &[TypeRef], receiver: Option<&TypeRef>,
        type_args: &[verum_ast::ty::GenericArg], args: &[Expr],
        result: Option<(&TypeRef, &TypeRef)>, depth: usize,
    ) -> Option<TypeSubstitution> {
        if depth >= crate::types::MAX_TYPE_REF_DEPTH { return None; }
        let receiver_slots = usize::from(receiver.is_some() && self.has_declared_method_receiver(function).ok()?);
        if params.len() != args.len() + receiver_slots {
            return None;
        }
        let mut bindings = TypeSubstitution::empty();
        self.bind_source_type_arguments(function, type_args, &mut bindings).ok()?;
        if let Some(receiver) = receiver {
            if receiver_slots == 0 {
                self.bind_static_receiver_declaration(function, receiver, &mut bindings)?;
            } else {
                let formal = crate::receiver_methods::pointee(params.first()?);
                self.bind_declared_operand(function, 0, formal, receiver, &mut bindings)?;
            }
            self.complete_declared_callable_arguments(function, &mut bindings)?;
        }
        if let Some((return_type, expected)) = result {
            if !self.bind_source_declaration(return_type, expected, &mut bindings) {
                return None;
            }
        }
        let fields = function.nominal_constructor_type()
            .map(|_| self.constructor_operands(function, args)).transpose().ok()?;
        for (position, argument) in args.iter().enumerate() {
            let (index, argument) = fields.as_ref().map_or((position, argument), |fields| fields[position]);
            let formal = params.get(index + receiver_slots)?;
            let contextual = bindings.apply(formal).ok()?;
            let expected = fully_bound(formal, &bindings).then_some(&contextual);
            let actual = self.compiled_callable_signature(argument).cloned()
                .or_else(|| self.named_callback_signature(function, index + receiver_slots, argument, &mut bindings))
                .or_else(|| {
                // Reference adaptation belongs to the selected call. Recover
                // the operand's own declaration before contextual matching.
                let supplied = matches!(formal, TypeRef::Reference { .. })
                    .then(|| self.source_expression_declaration(argument, None, depth + 1))
                    .flatten();
                supplied.or_else(|| self.source_expression_declaration(argument, expected, depth + 1))
            })?;
            self.bind_declared_operand(function, index + receiver_slots, formal, &actual, &mut bindings)?;
        }
        self.complete_declared_callable_arguments(function, &mut bindings)?;
        Some(bindings)
    }

    pub(super) fn associated_future_output(&self, ty: &TypeRef, depth: usize) -> Option<TypeRef> {
        if depth >= 64 {
            return None;
        }
        let (owner, args) = match ty {
            TypeRef::Concrete(id) => (*id, &[][..]),
            TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
            _ => return None,
        };
        let declaration = self.type_by_id(owner)?;
        if declaration.type_params.len() != args.len() {
            return None;
        }
        let output = self.future_output_declaration(owner)?;
        let output = TypeSubstitution::new(&declaration.type_params, args).apply(output).ok()?;
        self.resolve_declared_projections(&output, depth + 1)
    }

    fn resolve_declared_projections(&self, ty: &TypeRef, depth: usize) -> Option<TypeRef> {
        if depth >= 64 {
            return None;
        }
        Some(match ty {
            // Associated-type resolution cannot choose a record receiver.
            TypeRef::RecordFieldProjection { owner, ordinal } => TypeRef::RecordFieldProjection {
                owner: *owner, ordinal: *ordinal,
            },
            TypeRef::AssociatedProjection { base, qualifier, assoc, args } => {
                if qualifier.is_some() || !args.is_empty() { return None; }
                let base = self.resolve_declared_projections(base, depth + 1)?;
                let (owner, args) = match &base {
                    TypeRef::Concrete(id) => (*id, &[][..]),
                    TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
                    _ => return None,
                };
                let declaration = self.type_by_id(owner)?;
                if declaration.type_params.len() != args.len() {
                    return None;
                }
                let binding = self.associated_binding(declaration.protocols.iter(), assoc)?;
                let declared = TypeSubstitution::new(&declaration.type_params, args).apply(binding).ok()?;
                self.resolve_declared_projections(&declared, depth + 1)?
            }
            TypeRef::Instantiated { base, args } => TypeRef::Instantiated {
                base: *base,
                args: args
                    .iter()
                    .map(|arg| self.resolve_declared_projections(arg, depth + 1))
                    .collect::<Option<_>>()?,
            },
            TypeRef::Dynamic(object) => TypeRef::Dynamic(object.try_map(|ty|
                self.resolve_declared_projections(ty, depth + 1).ok_or(())).ok()?),
            TypeRef::Tuple(parts) => TypeRef::Tuple(
                parts
                    .iter()
                    .map(|part| self.resolve_declared_projections(part, depth + 1))
                    .collect::<Option<_>>()?,
            ),
            _ => ty.clone(),
        })
    }
}

pub(super) fn fully_bound(ty: &TypeRef, bindings: &TypeSubstitution) -> bool {
    fully_bound_at(ty, bindings, 0)
}

/// Locally quantified parameters are bound by the enclosing function type.
/// Only free parameters, lowered back into the caller's scope, need witnesses.
fn fully_bound_at(ty: &TypeRef, bindings: &TypeSubstitution, depth: u32) -> bool {
    match ty {
        TypeRef::RecordFieldProjection { .. } => false,
        TypeRef::Generic(id) => {
            let index = u32::from(id.0);
            index < depth || bindings.get(crate::types::TypeParamId((index - depth) as u16)).is_some()
        }
        TypeRef::Instantiated { args, .. } | TypeRef::Tuple(args) => {
            args.iter().all(|ty| fully_bound_at(ty, bindings, depth))
        }
        TypeRef::Reference { inner, .. } | TypeRef::Slice(inner) => fully_bound_at(inner, bindings, depth),
        TypeRef::Array { element, .. } => fully_bound_at(element, bindings, depth),
        TypeRef::Function {
            params,
            return_type,
            ..
        } => {
            params.iter().all(|ty| fully_bound_at(ty, bindings, depth))
                && fully_bound_at(return_type, bindings, depth)
        }
        TypeRef::Rank2Function {
            type_param_count,
            params,
            return_type,
            ..
        } => {
            let Some(depth) = depth.checked_add(u32::from(*type_param_count)) else { return false; };
            params.iter().all(|ty| fully_bound_at(ty, bindings, depth))
                && fully_bound_at(return_type, bindings, depth)
        }
        TypeRef::Dynamic(object) => depth.checked_add(1).is_some_and(|depth|
            object.types().all(|ty| fully_bound_at(ty, bindings, depth))),
        TypeRef::AssociatedProjection { base, qualifier, args, .. } => fully_bound_at(base, bindings, depth)
            && args.iter().all(|argument| fully_bound_at(argument, bindings, depth))
            && qualifier.as_ref().is_none_or(|application| application.args.iter().all(|argument| fully_bound_at(argument, bindings, depth))),
        _ => true,
    }
}

#[cfg(test)]
mod binder_tests {
    use super::*;
    use crate::types::TypeParamId;

    #[test]
    fn negation_does_not_supply_literal_evidence_for_other_domains() {
        for source in ["-true", "-\"text\"", "-2_u16", "-(3_km)", "-x"] {
            let expression = verum_fast_parser::Parser::new(source).parse_expr().unwrap();
            assert_eq!(VbcCodegen::literal_default_type_name(&expression), None, "{source}");
        }
    }

    #[test]
    fn record_projection_requires_a_receiver_not_a_generic_binding() {
        let projection = TypeRef::RecordFieldProjection { owner: TypeId(2048), ordinal: 0 };
        let mut bindings = TypeSubstitution::empty();
        bindings.bind(TypeParamId(0), TypeRef::Concrete(TypeId::INT));
        assert!(!fully_bound(&projection, &bindings));
        let cg = VbcCodegen::new();
        assert_eq!(cg.resolve_declared_projections(&projection, 0), Some(projection.clone()));
        assert!(cg.declaration_type_name(&projection, 0).is_none());
        assert!(!fully_bound(&TypeRef::Rank2Function {
            is_async: false,
            type_param_count: 1, params: vec![TypeRef::Generic(TypeParamId(0))],
            return_type: Box::new(projection), contexts: Default::default(),
        }, &bindings));
    }

    #[test]
    fn quantified_local_is_bound_but_free_slot_requires_its_outer_witness() {
        let quantified = |index| TypeRef::Rank2Function {
            is_async: false,
            type_param_count: 1,
            params: vec![TypeRef::Generic(TypeParamId(0))],
            return_type: Box::new(TypeRef::Generic(TypeParamId(index))),
            contexts: Default::default(),
        };
        let mut bindings = TypeSubstitution::empty();
        assert!(fully_bound(&quantified(0), &bindings));
        assert!(!fully_bound(&quantified(1), &bindings));
        bindings.bind(TypeParamId(1), TypeRef::Concrete(TypeId::BOOL));
        assert!(!fully_bound(&quantified(1), &bindings));
        bindings.bind(TypeParamId(0), TypeRef::Concrete(TypeId::INT));
        assert!(fully_bound(&quantified(1), &bindings));
    }
}

#[cfg(test)]
#[path = "../../tests/codegen/call_operand_bindings.rs"]
mod call_operand_bindings;
