//! Pattern-related methods extracted from `infer.rs`.
//!
//! Contains 12 `TypeChecker` methods responsible for pattern binding,
//! compound destructuring, variant payload matching, active pattern
//! variable binding, exhaustive pattern collection, and capture analysis.

use crate::context::TypeScheme;
use crate::infer::{GlobalDepthGuard, TypeChecker, span_to_line_col};
use crate::ty::{Type, TypeVar};
use crate::{Result, TypeError};
use verum_ast::pattern::Pattern;
use verum_ast::span::Span;
use verum_common::well_known_types::WellKnownType as WKT;
use verum_common::{List, Map, Maybe, Set, Text, ToText};

pub(super) struct PatternBorrow {
    pub name: Text,
    pub mutable: bool,
    pub fields: List<Text>,
}

/// TEMPLATE-VAR-FRESHEN (#41): the get_constructors fallbacks below build a
/// `Type::Variant` from the REGISTRY TEMPLATE payload types, whose free
/// `Type::Var`s are the type's ORIGINAL declaration variables. Binding a
/// pattern against those template vars lets the first match GLOBALLY capture
/// them in the unifier (`match r { SelectResult.Right(x) => assert_eq(x, 0) }`
/// over `SelectResult<Int, Int>` bound the template `B := Int` forever, so a
/// later `SelectResult<Int, Text>` match failed "expected 'Int', found
/// 'Text'"). Instantiate the template with fresh unification vars per use.
fn freshen_template_vars(ty: &Type) -> Type {
    let free = ty.free_vars();
    if free.is_empty() {
        return ty.clone();
    }
    let mut subst = crate::Substitution::new();
    for v in free {
        subst.insert(v, Type::Var(TypeVar::fresh()));
    }
    ty.apply_subst(&subst)
}

/// Only an explicit mutable binding borrows through an owned pattern. For a
/// borrowed subject the projection also inherits the subject's permissions.
fn tuple_pattern_borrows_mutably(pattern: &Pattern) -> bool {
    use verum_ast::pattern::{PatternKind as P, VariantPatternData};
    let mut pending = List::from_single(pattern);
    while let Some(pattern) = pending.pop() {
        match &pattern.kind {
            P::Ident { by_ref: true, mutable: true, .. } => return true,
            P::Ident { subpattern, .. } => pending.extend(subpattern.as_deref()),
            P::Tuple(items) | P::Array(items) | P::Or(items) | P::And(items)
            | P::Active { bindings: items, .. }
            | P::Variant { data: Some(VariantPatternData::Tuple(items)), .. } => pending.extend(items),
            P::Record { fields, .. }
            | P::Variant { data: Some(VariantPatternData::Record { fields, .. }), .. } => {
                pending.extend(fields.iter().filter_map(|field| field.pattern.as_ref()));
            }
            P::Slice { before, rest, after } => {
                pending.extend(before);
                pending.extend(rest.as_deref());
                pending.extend(after);
            }
            P::Paren(inner) | P::Reference { inner, .. } | P::View { pattern: inner, .. }
            | P::Guard { pattern: inner, .. } => pending.push(inner),
            P::Stream { head_patterns, .. } => pending.extend(head_patterns),
            P::Cons { head, tail } => { pending.push(head); pending.push(tail); }
            P::Wildcard | P::Rest | P::TypeTest { .. } | P::Literal(_) | P::Range { .. }
            | P::Variant { data: None, .. } => {}
        }
    }
    false
}

/// A predicate restricts which values can appear. Matching those values uses
/// the same constructor and reference layout as their base type.
fn pattern_storage(mut ty: &Type) -> &Type {
    while let Type::Refined { base, .. } = ty {
        ty = base;
    }
    ty
}

/// Destructuring borrows each field through every reference to the scrutinee.
/// An intervening shared reference cannot lend exclusive access to a nested value.
fn pattern_field_type(scrutinee: &Type, field: &Type) -> Type {
    use verum_ast::expr::ReferenceKind;

    let mut source = pattern_storage(scrutinee);
    let mut mutable = true;
    let mut borrow = None;
    while let Some((inner, exclusive, kind)) = source.reference_parts() {
        mutable &= exclusive;
        borrow = Some(match (borrow, kind) {
            (Some(ReferenceKind::Unsafe), _) | (_, ReferenceKind::Unsafe) => ReferenceKind::Unsafe,
            (Some(ReferenceKind::Managed), _) | (_, ReferenceKind::Managed) => ReferenceKind::Managed,
            _ => ReferenceKind::Checked,
        });
        source = pattern_storage(inner);
    }
    match borrow {
        None => field.clone(),
        Some(ReferenceKind::Managed) => Type::reference(mutable, field.clone()),
        Some(ReferenceKind::Checked) => Type::checked_reference(mutable, field.clone()),
        Some(ReferenceKind::Unsafe) => Type::unsafe_reference(mutable, field.clone()),
    }
}

fn pattern_referent(ty: &Type) -> &Type {
    let mut ty = pattern_storage(ty);
    while let Some((inner, _, _)) = ty.reference_parts() {
        ty = pattern_storage(inner);
    }
    ty
}

/// A projection already carries a borrow of the field. An explicit ref binding
/// selects its grant while preserving any reference stored inside the field.
fn pattern_binding_type(
    ty: &Type,
    by_ref: bool,
    mutable: bool,
    projected: bool,
    span: Span,
) -> Result<Type> {
    use verum_ast::expr::ReferenceKind;
    if !by_ref {
        return Ok(ty.clone());
    }
    if projected && let Some((inner, writable, kind)) = ty.reference_parts() {
        if mutable && !writable {
            return Err(TypeError::OtherWithCodeSpanned {
                code: "E310".into(),
                msg: "cannot borrow a field through a shared reference as mutable".into(),
                span,
            });
        }
        return Ok(match kind {
            ReferenceKind::Managed => Type::reference(mutable, inner.clone()),
            ReferenceKind::Checked => Type::checked_reference(mutable, inner.clone()),
            ReferenceKind::Unsafe => Type::unsafe_reference(mutable, inner.clone()),
        });
    }
    Ok(Type::reference(mutable, ty.clone()))
}

/// A single pattern may bind a tuple payload as a whole. Positional patterns
/// destructure its fields. Both binding passes must use the same shape.
fn variant_tuple_fields<'a>(
    checker: &TypeChecker,
    scrutinee: &Type,
    tag: &str,
    patterns: &[Pattern],
    payload: &'a Type,
    span: Span,
) -> Result<&'a [Type]> {
    use verum_ast::pattern::PatternKind;
    match payload {
        Type::Tuple(_) if patterns.len() == 1 => Ok(std::slice::from_ref(payload)),
        Type::Tuple(fields) if patterns.len() == fields.len() => Ok(fields.as_slice()),
        Type::Tuple(fields) => Err(TypeError::Other(
            format!(
                "Variant '{tag}' expects {} fields (or 1 tuple pattern), but pattern has {} at {}",
                fields.len(),
                patterns.len(),
                span_to_line_col(span)
            )
            .into(),
        )),
        Type::Unit if patterns.len() == 1 && checker.variant_has_single_tuple_field(scrutinee, tag) => {
            Ok(std::slice::from_ref(payload))
        }
        Type::Unit => match patterns {
            [] => Ok(&[]),
            [pattern]
                if matches!(&pattern.kind, PatternKind::Wildcard)
                    || matches!(&pattern.kind, PatternKind::Tuple(items) if items.is_empty()) =>
            {
                Ok(&[])
            }
            [_] => Err(TypeError::Other(
                format!(
                    "Variant '{tag}' has no payload to bind at {}",
                    span_to_line_col(span)
                )
                .into(),
            )),
            _ => Err(TypeError::Other(
                format!(
                    "Variant '{tag}' has no payload but pattern has {} fields at {}",
                    patterns.len(),
                    span_to_line_col(span)
                )
                .into(),
            )),
        },
        _ if patterns.len() == 1 => Ok(std::slice::from_ref(payload)),
        _ => Err(TypeError::Other(
            format!(
                "Variant '{tag}' has payload type {payload}, expected 1 pattern but got {} at {}",
                patterns.len(),
                span_to_line_col(span)
            )
            .into(),
        )),
    }
}

impl TypeChecker {
    /// The expanded field type alone cannot distinguish Empty from Value(()).
    /// The nominal declaration keeps the arity when a type parameter becomes unit.
    fn variant_has_single_tuple_field(&self, scrutinee: &Type, tag: &str) -> bool {
        let Some((owner, _)) = self.conversion_nominal_head(pattern_referent(scrutinee)) else { return false; };
        let source_shape = |decl: &verum_ast::TypeDecl| {
            let cases = match &decl.body {
                verum_ast::TypeDeclBody::Variant(cases) | verum_ast::TypeDeclBody::Inductive(cases) => cases,
                _ => return false,
            };
            cases.iter().any(|case| case.name.as_str() == tag
                && self.cfg_evaluator.should_include(&case.attributes)
                && matches!(&case.data, Some(verum_ast::decl::VariantData::Tuple(fields)) if fields.len() == 1))
        };
        if let Some(decl) = self.source_type_registration.declaration(&owner) {
            return source_shape(decl);
        }
        if let Some((module, name)) = owner.rsplit_once('.') {
            if let Some((_, decl)) = self.registered_type_declaration(module, name) { return source_shape(&decl); }
        } else if let Some((decl, _)) = self.declaring_source_type_declaration(&owner) {
            return source_shape(&decl);
        }
        let Some(desc) = self.core_metadata.as_ref().and_then(|md| Self::metadata_type_with_declaring_key(md, &owner)) else {
            return false;
        };
        if let Some(decl) = desc.source_declaration.as_ref() { return source_shape(decl); }
        let crate::core_metadata::TypeDescriptorKind::Variant { cases } = &desc.kind else { return false; };
        cases.iter().any(|case| case.name.as_str() == tag
            && matches!(&case.payload, Some(crate::core_metadata::VariantPayload::Tuple(fields)) if fields.len() == 1))
    }

    /// Check compound destructuring assignment: (x, y) += (dx, dy)
    ///
    /// For compound destructuring, all pattern variables must already exist and be mutable.
    /// This function validates:
    /// 1. Pattern structure matches value structure (tuple with tuple, array with array)
    /// 2. Each element supports the compound operation
    /// 3. All pattern identifiers refer to existing mutable variables
    ///
    /// Unified destructuring: consistent pattern syntax for let bindings, match arms, and function parameters
    pub(crate) fn check_compound_destructuring_pattern(
        &mut self,
        pattern: &Pattern,
        value_ty: &Type,
        op: &verum_ast::BinOp,
        span: verum_ast::span::Span,
    ) -> Result<()> {
        use verum_ast::BinOp;
        use verum_ast::pattern::PatternKind;

        match &pattern.kind {
            PatternKind::Tuple(patterns) => {
                // Value must also be a tuple with matching arity
                match value_ty {
                    Type::Tuple(value_elements) => {
                        if patterns.len() != value_elements.len() {
                            return Err(TypeError::Other(verum_common::Text::from(format!(
                                "compound destructuring tuple has {} elements but value has {}",
                                patterns.len(),
                                value_elements.len()
                            ))));
                        }
                        // Check each element
                        for (pat, val_ty) in patterns.iter().zip(value_elements.iter()) {
                            self.check_compound_destructuring_pattern(pat, val_ty, op, span)?;
                        }
                        Ok(())
                    }
                    Type::Var(_v) => {
                        // Create a tuple type with fresh vars and unify
                        let elem_vars: verum_common::List<Type> = patterns
                            .iter()
                            .map(|_| Type::Var(crate::ty::TypeVar::fresh()))
                            .collect();
                        let tuple_ty = Type::Tuple(elem_vars.clone());
                        self.unifier.unify(value_ty, &tuple_ty, span)?;
                        // Now check each element
                        for (pat, val_ty) in patterns.iter().zip(elem_vars.iter()) {
                            self.check_compound_destructuring_pattern(pat, val_ty, op, span)?;
                        }
                        Ok(())
                    }
                    _ => Err(TypeError::Other(verum_common::Text::from(format!(
                        "compound destructuring tuple pattern requires tuple value, got {:?}",
                        value_ty
                    )))),
                }
            }

            PatternKind::Array(patterns) => {
                // Value must be an array with matching element type
                let elem_ty = match value_ty {
                    Type::Array { element, .. } => element.as_ref().clone(),
                    Type::Slice { element } => element.as_ref().clone(),
                    Type::Var(_) => {
                        // Create array type with fresh element var
                        let elem_var = Type::Var(crate::ty::TypeVar::fresh());
                        let array_ty = Type::Array {
                            element: Box::new(elem_var.clone()),
                            size: Some(crate::ty::ArrayLength::Known(patterns.len())),
                        };
                        self.unifier.unify(value_ty, &array_ty, span)?;
                        elem_var
                    }
                    // Handle collection types via element_type_of (protocol-based)
                    other => {
                        if let Some(elem) = self.element_type_of(other) {
                            elem
                        } else {
                            return Err(TypeError::Other(verum_common::Text::from(format!(
                                "compound destructuring array pattern requires array value, got {:?}",
                                value_ty
                            ))));
                        }
                    }
                };
                // Check each element pattern
                for pat in patterns.iter() {
                    self.check_compound_destructuring_pattern(pat, &elem_ty, op, span)?;
                }
                Ok(())
            }

            PatternKind::Ident { name, .. } => {
                // The variable must already exist
                // Clone the scheme to avoid borrow conflict with subsequent mutable operations
                let var_scheme = self.ctx.env.lookup(name.name.as_str()).cloned();
                match var_scheme {
                    Some(scheme) => {
                        // Check the compound operation is valid for this type
                        self.check_compound_op_valid(&scheme.ty, value_ty, op, span)
                    }
                    None => Err(TypeError::Other(verum_common::Text::from(format!(
                        "variable '{}' must be declared before compound destructuring assignment",
                        name.name
                    )))),
                }
            }

            PatternKind::Paren(inner) => {
                self.check_compound_destructuring_pattern(inner, value_ty, op, span)
            }

            PatternKind::Wildcard => {
                // Wildcard ignores the element, no operation needed
                Ok(())
            }

            _ => Err(TypeError::Other(verum_common::Text::from(format!(
                "compound destructuring not supported for pattern kind: {:?}",
                pattern.kind
            )))),
        }
    }

    /// Check if a compound operation is valid for the given types.
    pub(crate) fn check_compound_op_valid(
        &mut self,
        var_ty: &Type,
        value_ty: &Type,
        op: &verum_ast::BinOp,
        span: verum_ast::span::Span,
    ) -> Result<()> {
        use verum_ast::BinOp;

        // The value type should unify with the variable type
        self.unifier.unify(var_ty, value_ty, span)?;

        // Check the operation is valid for the resolved type
        let resolved = self.unifier.apply(var_ty);
        match op {
            BinOp::AddAssign => {
                // Valid for Int, Float, Text
                match &resolved {
                    Type::Int | Type::Float | Type::Text => Ok(()),
                    Type::Var(_) => Ok(()), // Will be resolved later
                    _ => Err(TypeError::Other(verum_common::Text::from(format!(
                        "+= not supported for type {:?}",
                        resolved
                    )))),
                }
            }
            BinOp::SubAssign | BinOp::MulAssign | BinOp::DivAssign | BinOp::RemAssign => {
                // Valid for Int, Float
                match &resolved {
                    Type::Int | Type::Float => Ok(()),
                    Type::Var(_) => Ok(()),
                    _ => Err(TypeError::Other(verum_common::Text::from(format!(
                        "{:?} not supported for type {:?}",
                        op, resolved
                    )))),
                }
            }
            BinOp::BitAndAssign | BinOp::BitOrAssign | BinOp::BitXorAssign => {
                // Valid for Int
                match &resolved {
                    Type::Int => Ok(()),
                    Type::Var(_) => Ok(()),
                    _ => Err(TypeError::Other(verum_common::Text::from(format!(
                        "{:?} not supported for type {:?}",
                        op, resolved
                    )))),
                }
            }
            BinOp::ShlAssign | BinOp::ShrAssign => {
                // Valid for Int
                match &resolved {
                    Type::Int => Ok(()),
                    Type::Var(_) => Ok(()),
                    _ => Err(TypeError::Other(verum_common::Text::from(format!(
                        "{:?} not supported for type {:?}",
                        op, resolved
                    )))),
                }
            }
            _ => Err(TypeError::Other(verum_common::Text::from(format!(
                "unsupported compound operator: {:?}",
                op
            )))),
        }
    }

    /// Bind a pattern to a type.
    //

    // Visibility note (Phase A audit): exposed as `pub` so integration
    // tests under `crates/verum_types/tests/` — `variant_pattern_tests.rs`,
    // `affine_module_tests.rs`, `registry_compilation_tests.rs`,
    // `imported_field_access_tests.rs`, `imported_variant_pattern_tests.rs`,
    // etc. — can drive pattern binding end-to-end without reaching through
    // `pub(crate)` internals.
    //

    pub fn bind_pattern(&mut self, pattern: &Pattern, ty: &Type) -> Result<()> {
        self.bind_pattern_scheme(pattern, TypeScheme::mono(ty.clone()))
    }

    pub(super) fn bind_parameter_pattern(&mut self, pattern: &Pattern, ty: &Type) -> Result<()> {
        self.bind_pattern(pattern, ty)?;
        if let verum_ast::PatternKind::Ident { name, .. } = &pattern.kind {
            self.bind_parameter_origin(&name.name, ty, pattern.span)?;
        }
        Ok(())
    }

    pub(super) fn bind_parameter_origin(&mut self, name: &str, ty: &Type, span: Span) -> Result<()> {
        use crate::context::ReferenceOrigin;
        if self.reference_mode(ty, span)?.is_some() {
            self.ctx.env.set_reference_origin(name, ReferenceOrigin::Parameter(span));
            if name == "self"
                && let Some((parameter, writes)) = &self.source_type_registration.receiver_payload_writes
                && *parameter == span
            {
                self.ctx.env.observe_receiver_writes(span, writes.clone());
            }
        } else if self.carries_stored_loan(ty) {
            // The incoming value may carry its caller's loans. At entry it
            // contains no loans from this activation. Borrowing the local
            // slot that holds the value must still use its own lifetime.
            self.ctx.env.set_reference_origin(name, ReferenceOrigin::OwnedPayload(Box::default()));
        }
        Ok(())
    }

    /// Bind a pattern to a type scheme.
    /// Recursively extracts variable bindings from active pattern bindings,
    /// assigning Unknown type to each. This is used because active pattern
    /// return type lookup is not yet implemented in the type environment.
    pub(crate) fn bind_active_pattern_variables(&mut self, pattern: &Pattern) -> Result<()> {
        use verum_ast::pattern::PatternKind;
        match &pattern.kind {
            PatternKind::Wildcard | PatternKind::Rest => Ok(()),
            PatternKind::Literal(_) => Ok(()),
            PatternKind::Ident {
                name, subpattern, ..
            } => {
                self.ctx
                    .env
                    .insert(name.name.as_str(), TypeScheme::mono(Type::Unknown));
                if let verum_common::Maybe::Some(sub) = subpattern {
                    self.bind_active_pattern_variables(sub)?;
                }
                Ok(())
            }
            PatternKind::Variant { data, .. } => {
                if let verum_common::Maybe::Some(variant_data) = data {
                    match variant_data {
                        verum_ast::pattern::VariantPatternData::Tuple(pats) => {
                            for p in pats.iter() {
                                self.bind_active_pattern_variables(p)?;
                            }
                        }
                        verum_ast::pattern::VariantPatternData::Record { fields, .. } => {
                            for f in fields.iter() {
                                if let Some(ref pat) = f.pattern {
                                    self.bind_active_pattern_variables(pat)?;
                                } else {
                                    // Shorthand field pattern — bind field name as variable
                                    self.ctx.env.insert(
                                        f.name.name.as_str(),
                                        TypeScheme::mono(Type::Unknown),
                                    );
                                }
                            }
                        }
                    }
                }
                Ok(())
            }
            PatternKind::Tuple(pats) => {
                for p in pats.iter() {
                    self.bind_active_pattern_variables(p)?;
                }
                Ok(())
            }
            PatternKind::Active { bindings, .. } => {
                for b in bindings.iter() {
                    self.bind_active_pattern_variables(b)?;
                }
                Ok(())
            }
            PatternKind::Or(pats) => {
                for p in pats.iter() {
                    self.bind_active_pattern_variables(p)?;
                }
                Ok(())
            }
            PatternKind::And(pats) => {
                for p in pats.iter() {
                    self.bind_active_pattern_variables(p)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    pub(crate) fn bind_pattern_scheme(
        &mut self,
        pattern: &Pattern,
        scheme: TypeScheme,
    ) -> Result<()> {
        self.bind_place_pattern(pattern, scheme, false)
    }

    /// Match the exact subject accepted by the declaration's where equations.
    /// Keep reference grants and the nominal head for the ordinary field and
    /// case visibility checks in both binding passes.
    fn pattern_subject(&self, pattern: &Pattern, ty: &Type) -> Result<Option<Type>> {
        use verum_ast::pattern::PatternKind;

        let destructures = matches!(
            pattern.kind,
            PatternKind::Tuple(_) | PatternKind::Variant { .. } | PatternKind::Record { .. }
        );
        if !destructures || self.source_type_registration.type_equalities.is_empty() {
            return Ok(None);
        }
        let subject = self.type_under_caller_equalities(ty, pattern.span)?;
        let head = pattern_referent(&subject);
        if super::associated_family_applications::checked_projection_parts(head).is_none() {
            return Ok(Some(subject));
        }
        let mut premises = self.caller_protocol_premises();
        self.equality_projection_premises(&mut premises, pattern.span)?;
        let substitution = self.unifier.save_substitution();
        let scope = super::call_obligations::CallProjectionScope {
            declaration: &premises,
            caller: Some(&premises),
            arguments: &substitution,
            span: pattern.span,
        };
        self.resolve_call_output_projections(&subject, &scope).map(Some)
    }

    /// Binding and coverage use the declaring owner's tuple fields and parameter
    /// order. Never infer field types from the names bound by a pattern.
    pub(super) fn declared_tuple_pattern_shape(&self, head: &Type) -> Result<Maybe<Type>> {
        let Some((owner, args)) = self.conversion_nominal_head(head) else { return Ok(None); };
        self.ctx.lookup_type(&format!("__tuple_fields_{owner}"))
            .map(|template| self.instantiate_declared_type(&owner, template, args))
            .transpose()
    }

    /// Adapt only the coverage copy. Ownership and permission checks still see
    /// the original places. Each work item follows a child of the source tree.
    pub(super) fn align_coverage_pattern(
        pattern: &mut Pattern, subject: &Type, shape: &Type,
    ) -> Result<()> {
        use verum_ast::pattern::{PatternKind as P, TuplePattern, VariantPatternData};

        let mut pending = List::from_single((pattern, Some(subject), shape));
        while let Some((pattern, mut source, shape)) = pending.pop() {
            // check_match_coverage has projected the subject onto its referent.
            // Remove only matching, permitted reference layers from this arm.
            while let P::Reference { mutable, .. } = &pattern.kind
                && let Some((inner, writable, _)) = source.and_then(Type::reference_parts)
                && (!*mutable || writable)
            {
                let P::Reference { inner: child, .. } = std::mem::replace(&mut pattern.kind, P::Wildcard)
                    else { unreachable!() };
                *pattern = *child;
                source = Some(inner);
            }
            match &mut pattern.kind {
                P::Paren(inner) | P::Guard { pattern: inner, .. }
                | P::Ident { subpattern: Some(inner), .. } => pending.push((inner, source, shape)),
                P::Or(parts) | P::And(parts) => {
                    pending.extend(parts.iter_mut().map(|part| (part, source, shape)));
                }
                P::Variant { path, data: Some(VariantPatternData::Tuple(parts)) } => {
                    let Type::Variant(cases) = shape else { continue; };
                    let Some(verum_ast::PathSegment::Name(tag)) = path.segments.last() else { continue; };
                    let Some(payload) = cases.get(&tag.name) else { continue; };
                    // The matrix has one payload column per non-unit variant.
                    // Positional fields and a single tuple pattern must agree.
                    if parts.len() > 1 && matches!(payload, Type::Tuple(fields) if fields.len() == parts.len()) {
                        let fields = std::mem::take(parts);
                        parts.push(Pattern::new(P::Tuple(fields), pattern.span));
                    }
                    if let [part] = parts.as_mut_slice() {
                        pending.push((part, None, payload));
                    }
                }
                P::Tuple(parts) => {
                    let Type::Tuple(fields) = shape else { continue; };
                    if parts.iter().any(|part| matches!(part.kind, P::Rest)) {
                        // Use the same field ordinals as binding, even when the
                        // rest consumes zero fields or more than one field.
                        let layout = TuplePattern::new(parts).map_err(|span| TypeError::OtherWithCodeSpanned {
                            code: "E400".into(), msg: "a tuple pattern can have only one rest".into(), span,
                        })?;
                        let selected = layout.fields(fields.len()).ok_or_else(|| TypeError::OtherWithCodeSpanned {
                            code: "E400".into(), msg: "tuple pattern exceeds its declared width".into(), span: pattern.span,
                        })?;
                        let mut dense: List<_> = (0..fields.len()).map(|_| Pattern::wildcard(pattern.span)).collect();
                        for (index, part) in selected { dense[index] = part.clone(); }
                        *parts = dense;
                    }
                    pending.extend(parts.iter_mut().zip(fields).map(|(part, field)| (part, None, field)));
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// A shared case label cannot establish nominal equality. Compare the
    /// declaration keys selected by the ordinary type resolver. Unqualified
    /// patterns and structural sums continue to use their subject directly.
    fn check_pattern_case_owner(
        &mut self, subject: &Type, path: &verum_ast::Path, case: &Text, span: Span,
    ) -> Result<()> {
        if path.segments.len() < 2 { return Ok(()); }
        let Some((name, _)) = self.conversion_nominal_head(pattern_referent(subject)) else { return Ok(()); };
        let resolve = |checker: &Self, key: &Text| {
            checker.declared_sum_key(key).or_else(|| {
                let alias = checker.ctx.resolve_alias(key)?;
                let (target, _) = checker.conversion_nominal_head(alias)?;
                checker.declared_sum_key(&target)
            })
        };
        let Some(owner) = resolve(self, &name) else { return Ok(()); };
        // A recovery arm may select a different member of a union. This
        // check concerns cases actually declared on the selected subject.
        if !self.owner_declares_constructor(&owner, case) { return Ok(()); }
        let mut prefix = path.clone();
        prefix.segments.pop();
        let (target, key) = match self.resolve_qualified_type_with_parameter_key(&prefix, span) {
            Ok(selected) => selected,
            // A case may be named as module.Case as well as module.Sum.Case.
            // Only the exact declaring module of this checked subject can
            // supply the shorter path. Never recover from a visibility error,
            // a failure in a nested type, or a resolved but different sum.
            Err(TypeError::TypeNotFound { name, .. })
                if owner.rsplit_once('.').is_some_and(|(module, _)| {
                    let scope = verum_modules::ModulePath::from_str(self.current_module_path.as_str());
                    let requested = verum_modules::imports::path_to_module_path_resolved(&prefix, &scope);
                    let requested = requested.to_string();
                    name.as_str() == requested && requested == module
                }) => return Ok(()),
            Err(error) => return Err(error),
        };
        // Renamed imports can store their parameter slots under the import
        // spelling. The resolver retains the declaration in the nominal head.
        let selected = key.as_ref().and_then(|key| resolve(self, key))
            .or_else(|| self.conversion_nominal_head(&target).and_then(|(key, _)| resolve(self, &key)));
        if selected.as_ref() == Some(&owner) { return Ok(()); }
        Err(TypeError::OtherWithCodeSpanned {
            code: "E400".into(), span,
            msg: format!("pattern `{}` does not select the case declared by `{owner}`", self.path_to_string(path)).into(),
        })
    }

    /// Both pattern passes project the same fields from the selected declaration.
    /// A rest pattern skips the middle of the product without changing the
    /// suffix positions. The caller applies the subject's reference permissions.
    fn tuple_pattern_fields<'p>(
        &mut self, subject: &Type, patterns: &'p [Pattern], span: Span,
    ) -> Result<List<(&'p Pattern, Type, Option<Type>)>> {
        let layout = verum_ast::pattern::TuplePattern::new(patterns).map_err(|span|
            TypeError::OtherWithCodeSpanned {
                code: "E400".into(), msg: "a tuple pattern can have only one rest".into(), span,
            })?;
        let required = layout.minimum_arity();
        let resolved = self.reduce_projection_shape(&self.unifier.apply(pattern_referent(subject)));
        let shape = match &resolved {
            Type::Unit if patterns.is_empty() => Type::Tuple(List::new()),
            Type::Tuple(_) => resolved,
            Type::Var(_) => {
                let inferred = Type::Tuple((0..required).map(|_| Type::Var(TypeVar::fresh())).collect());
                self.unifier.unify(&resolved, &inferred, span)?;
                inferred
            }
            _ => {
                let head = self.record_conversion_head(&resolved);
                self.declared_tuple_pattern_shape(&head)?.unwrap_or_else(|| self.normalize_type(&head))
            }
        };
        let Type::Tuple(fields) = shape else {
            return Err(TypeError::OtherWithCodeSpanned {
                code: "E400".into(), msg: format!("tuple pattern requires a tuple, found {subject}").into(), span,
            });
        };
        let selected = layout.fields(fields.len()).ok_or_else(|| TypeError::OtherWithCodeSpanned {
                code: "E400".into(),
                msg: format!("tuple pattern selects {required} fields from a tuple with {} fields", fields.len()).into(),
                span,
            })?;
        let receiver = self.tuple_pattern_receiver(&fields, span);
        let mut parts = List::new();
        for (ordinal, part) in selected {
            let Some(value) = &receiver else { parts.push((part, fields[ordinal].clone(), None)); continue; };
            if !matches!(part.kind, verum_ast::PatternKind::Wildcard | verum_ast::PatternKind::Rest) {
                let field = pattern_field_type(subject, &fields[ordinal]);
                let inherited = field.reference_parts().is_some_and(|(_, exclusive, _)| exclusive)
                    && pattern_storage(subject).reference_parts().is_some();
                if inherited || tuple_pattern_borrows_mutably(part) { Self::check_tuple_field_write(&fields, ordinal, part.span)?; }
            }
            let projection = self.tuple_index_term(value.clone(), ordinal, span)?;
            parts.push((part, projection.type_of(), Some(projection)));
        }
        Ok(parts)
    }

    fn bind_projected_field(
        &mut self, pattern: &Pattern, scrutinee: &Type, field: &Type,
    ) -> Result<()> {
        self.bind_place_pattern(
            pattern,
            TypeScheme::mono(pattern_field_type(scrutinee, field)),
            pattern_storage(scrutinee).reference_parts().is_some(),
        )
    }

    fn bind_place_pattern(&mut self, pattern: &Pattern, mut scheme: TypeScheme, projected: bool) -> Result<()> {
        let _global_guard = GlobalDepthGuard::enter()?;
        use verum_ast::pattern::PatternKind;

        if let Some(subject) = self.pattern_subject(pattern, &scheme.ty)? {
            scheme.ty = subject;
        }

        #[cfg(debug_assertions)]
        if let PatternKind::Variant { path, .. } = &pattern.kind {
            let tag_name = path
                .segments
                .last()
                .map(|s| match s {
                    verum_ast::ty::PathSegment::Name(id) => id.name.as_str(),
                    _ => "?",
                })
                .unwrap_or("?");
            // #[cfg(debug_assertions)]
            // eprintln!("[DEBUG bind_pattern] Variant pattern '{}' with scheme.ty: {}", tag_name, scheme.ty);
        }

        if let PatternKind::Variant { path, .. } | PatternKind::Record { path, .. } = &pattern.kind
            && let Some(verum_ast::PathSegment::Name(tag)) = path.segments.last()
        {
            self.check_sum_case_visibility(&scheme.ty, tag.as_str(), tag.span)?;
            self.check_pattern_case_owner(&scheme.ty, path, &tag.name, tag.span)?;
        }

        match &pattern.kind {
            PatternKind::Wildcard => Ok(()),

            PatternKind::Ident {
                name,
                subpattern,
                by_ref,
                mutable,
            } => {
                let binding_scheme = TypeScheme {
                    ty: pattern_binding_type(&scheme.ty, *by_ref, *mutable, projected, pattern.span)?,
                    ..scheme.clone()
                };
                self.ctx
                    .env
                    .insert(name.name.as_str(), binding_scheme.clone());
                self.ctx.env.set_binding_loan_region(&name.name, self.borrow_tracker.scope_depth());
                if *mutable {
                    self.ctx.env.mark_mutable_place(name.name.as_str());
                }
                // Register affine bindings for move semantics enforcement.
                // CRITICAL: ref bindings (`ref x`, `ref mut x`) are borrows, NOT ownership
                // transfers. They can be used multiple times without being consumed.
                // Only register affine tracking for non-ref (owning) bindings.
                if !*by_ref {
                    // A finite layout proof is needed to discard the value.
                    // An opaque large layout can still be transferred intact.
                    if self.declared_linear_obligation(&binding_scheme.ty, pattern.span)? != Some(false) {
                        self.affine_tracker.bind_with_kind(
                            name.name.as_str(), binding_scheme.ty.clone(),
                            crate::affine::ResourceKind::Linear, pattern.span,
                        );
                    } else if self.is_exclusive_owned_component(&scheme.ty)
                        || self.type_contains_affine(&scheme.ty)
                    {
                        // Observing an exclusive handle borrows it. Storing it
                        // by value consumes the same lexical binding.
                        self.affine_tracker.bind_container(
                            name.name.as_str(),
                            scheme.ty.clone(),
                            pattern.span,
                        );
                    } else {
                        self.affine_tracker.bind(
                            name.name.as_str(),
                            scheme.ty.clone(),
                            pattern.span,
                        );
                    }
                }
                if let Some(sub) = subpattern {
                    self.bind_place_pattern(sub, scheme, projected)?;
                }
                Ok(())
            }

            PatternKind::Literal(lit) => {
                // Literal patterns must match the type
                let lit_ty = self.infer_literal(lit);
                self.unifier.unify(&lit_ty, &scheme.ty, pattern.span)?;
                Ok(())
            }

            PatternKind::Tuple(patterns) => {
                for (part, field, projection) in self.tuple_pattern_fields(&scheme.ty, patterns, pattern.span)? {
                    self.with_tuple_pattern_receiver(part, projection.clone(), |checker| checker.bind_projected_field(part, &scheme.ty, &field))?;
                    if let Some(value) = projection && pattern_storage(&scheme.ty).reference_parts().is_none()
                        && let PatternKind::Ident {name, by_ref: false, mutable: false, subpattern: None} = &part.kind
                        && let Some(id) = self.ctx.env.flow_binding(&name.name)
                    { self.source_type_registration.body_terms.insert(id, value); }
                }
                Ok(())
            }

            PatternKind::Record {
                path,
                fields: field_patterns,
                rest,
            } => {
                if self.is_dependent_record(&scheme.ty) {
                    return Err(TypeError::Other("dependent record patterns require a stable receiver; use named projections".into()));
                }
                // First, try to resolve as a record type (the original behavior)
                if let Some(field_types) = self.resolve_to_record_type(pattern_referent(&scheme.ty)) {
                    // A named case payload is not a field of the enclosing sum.
                    // Authorize record fields only after resolving an actual record.
                    for field in field_patterns {
                        self.check_record_field_visibility(&scheme.ty, field.name.name.as_str(), field.span)?;
                    }
                    for field_pat in field_patterns {
                        match field_types.get(field_pat.name.name.as_str()) {
                            Some(field_ty) => {
                                // If pattern is provided, bind it; otherwise bind the field name directly
                                if let Some(ref pat) = field_pat.pattern {
                                    self.bind_projected_field(pat, &scheme.ty, field_ty)?;
                                } else {
                                    // Shorthand: { x } means { x: x }
                                    self.ctx.env.insert(
                                        field_pat.name.name.clone(),
                                        TypeScheme::mono(pattern_field_type(&scheme.ty, field_ty)),
                                    );
                                }
                            }
                            None => {
                                return Err(TypeError::Other(verum_common::Text::from(format!(
                                    "field '{}' not found in type 'record'",
                                    field_pat.name.name
                                ))));
                            }
                        }
                    }
                    return Ok(());
                }

                // If not a record type, check if it's a variant type with record-style payload
                // This handles patterns like `OutOfMemory { requested }` when matching on a variant

                // Extract the variant tag name from the path
                let tag = if path.segments.len() == 1 {
                    if let verum_ast::ty::PathSegment::Name(id) = &path.segments[0] {
                        id.name.as_str()
                    } else {
                        return Err(TypeError::Other(verum_common::Text::from(format!(
                            "Invalid record/variant pattern path at {}",
                            span_to_line_col(pattern.span)
                        ))));
                    }
                } else if let Some(verum_ast::ty::PathSegment::Name(id)) = path.segments.last() {
                    id.name.as_str()
                } else {
                    return Err(TypeError::Other(verum_common::Text::from(format!(
                        "Invalid multi-segment pattern path at {}",
                        span_to_line_col(pattern.span)
                    ))));
                };

                // Qualified pattern: `TypeName.Variant { … }` in a multi-type
                // scrutinee context (e.g. the `recover` block of a function
                // that throws `ParseError | ValidationError`) must resolve
                // the variant against the explicit qualifier's type, not
                // against the scrutinee type alone. Without this, the
                // variant lookup silently uses only the first type in the
                // union and reports `Unknown variant constructor` for
                // variants that belong to the second type. The multi-type
                // `recover` pattern is the canonical case.
                let qualifier_name: Option<&str> = if path.segments.len() >= 2 {
                    match &path.segments[path.segments.len() - 2] {
                        verum_ast::ty::PathSegment::Name(id) => Some(id.name.as_str()),
                        _ => None,
                    }
                } else {
                    None
                };

                // Expand the scrutinee type and check if it's a variant
                let mut expanded_ty = self.expand_generic_to_variant(pattern_referent(&scheme.ty))?;

                // If the pattern is explicitly qualified and the qualifier
                // resolves to a known variant type in scope, prefer the
                // qualifier's variants — overrides the scrutinee-derived
                // variant set.
                //
                // QUALIFIED-OVERRIDE GUARD (#41, the third capture door):
                // the override exists to pick the RIGHT type's variants in
                // multi-type contexts (`recover`), NOT to replace the
                // scrutinee's correctly-substituted payloads. The raw
                // type_defs entry is a REGISTRY VAR INSTANCE
                // ({Left: Var(n), Right: Var(n+1)}); binding a pattern
                // against it let the first concrete match pin those shared
                // vars globally — `SelectResult<Int,Int>` then poisoned a
                // later `SelectResult<Int,Text>` ("expected 'Text', found
                // 'Int'"). Only take the override when the scrutinee-derived
                // expansion is NOT already a variant set containing this
                // pattern's tag; when it is, the scrutinee expansion is
                // authoritative (its payloads carry the instance's own
                // substituted types).
                let scrutinee_has_tag = match &expanded_ty {
                    Type::Variant(vs) => {
                        let tag_name = path
                            .segments
                            .last()
                            .and_then(|s| match s {
                                verum_ast::ty::PathSegment::Name(id) => {
                                    Some(id.name.as_str())
                                }
                                _ => None,
                            })
                            .unwrap_or("");
                        vs.keys().any(|k| k.as_str() == tag_name)
                    }
                    _ => false,
                };
                if !scrutinee_has_tag {
                    if let Some(q) = qualifier_name {
                        if let Option::Some(def_ty) = self.ctx.lookup_type(q) {
                            if let Type::Variant(variants) = def_ty.clone() {
                                expanded_ty = freshen_template_vars(&Type::Variant(variants));
                            }
                        }
                    }
                }


                // Unwrap references to get at the variant type
                if let Type::Reference { inner, .. }
                | Type::CheckedReference { inner, .. }
                | Type::UnsafeReference { inner, .. } = &expanded_ty
                {
                    if matches!(&**inner, Type::Variant(_)) {
                        expanded_ty = (**inner).clone();
                    } else if let Type::Named {
                        path: inner_path,
                        args: _,
                    } = &**inner
                    {
                        // Look up Named type that might be a variant
                        let inner_type_name = inner_path
                            .segments
                            .last()
                            .map(|seg| match seg {
                                verum_ast::ty::PathSegment::Name(id) => id.name.as_str(),
                                _ => "",
                            })
                            .unwrap_or("");
                        if let Option::Some(def_ty) = self.ctx.lookup_type(inner_type_name) {
                            if let Type::Variant(variants) = def_ty.clone() {
                                expanded_ty = freshen_template_vars(&Type::Variant(variants));
                            }
                        }
                    }
                }

                // Handle non-reference Named types
                if let Type::Named {
                    path: type_path,
                    args: _,
                } = &expanded_ty
                {
                    let named_type_name = type_path
                        .segments
                        .last()
                        .map(|seg| match seg {
                            verum_ast::ty::PathSegment::Name(id) => id.name.as_str(),
                            _ => "",
                        })
                        .unwrap_or("");
                    if let Option::Some(def_ty) = self.ctx.lookup_type(named_type_name) {
                        if let Type::Variant(variants) = def_ty.clone() {
                            expanded_ty = freshen_template_vars(&Type::Variant(variants));
                        }
                    }
                }

                // Now check if expanded_ty is a Variant
                if let Type::Variant(variants) = &expanded_ty {
                    // Look up the variant constructor
                    match variants.get(tag) {
                        Some(payload_ty) => {
                            if crate::ctor_trace_enabled()
                                && (tag == "Right" || tag == "Left")
                            {
                                eprintln!(
                                    "[ctor-trace] bind_pattern {}: payload={:?}",
                                    tag, payload_ty
                                );
                            }
                            // Delegate to bind_variant_record_payload for consistent handling
                            self.bind_variant_record_payload(
                                tag,
                                field_patterns,
                                *rest,
                                payload_ty,
                                pattern.span,
                                &scheme.ty,
                            )?;
                            return Ok(());
                        }
                        None => {
                            let available: List<_> = variants.keys().map(|s| s.as_str()).collect();
                            return Err(TypeError::Other(verum_common::Text::from(format!(
                                "Unknown variant constructor '{}' at {}. Available variants: [{}]",
                                tag,
                                span_to_line_col(pattern.span),
                                available.join(", ")
                            ))));
                        }
                    }
                }

                // For Unknown or unresolved type variables, bind field patterns with fresh types
                if matches!(&scheme.ty, Type::Unknown | Type::Var(_)) {
                    for field_pat in field_patterns {
                        let fresh_ty = Type::Var(TypeVar::fresh());
                        if let Some(ref pat) = field_pat.pattern {
                            self.bind_pattern(pat, &fresh_ty)?;
                        } else {
                            self.ctx
                                .env
                                .insert(field_pat.name.name.clone(), TypeScheme::mono(fresh_ty));
                        }
                    }
                    return Ok(());
                }

                // Neither a record nor a variant with this constructor
                Err(TypeError::Other(verum_common::Text::from(format!(
                    "Expected record type for record pattern, found {}",
                    scheme.ty
                ))))
            }

            PatternKind::Variant { path, data } => {
                // Sum types (variants): "type T is A | B(payload) | C { fields }" for algebraic data types (Variants)
                // Pattern matching on variant/enum types: Tag(pattern) or Tag { field: pattern }

                // Never type (!) matches any pattern - unreachable code
                if matches!(scheme.ty, Type::Never) {
                    // Bind sub-patterns with fresh type vars so they don't cause errors
                    if let Some(variant_data) = data {
                        use verum_ast::pattern::VariantPatternData;
                        match variant_data {
                            VariantPatternData::Tuple(patterns) => {
                                for p in patterns {
                                    self.bind_pattern(p, &Type::Never)?;
                                }
                            }
                            VariantPatternData::Record { fields, .. } => {
                                for f in fields {
                                    if let Some(ref pat) = f.pattern {
                                        self.bind_pattern(pat, &Type::Never)?;
                                    } else {
                                        // Shorthand field pattern — bind field name as variable
                                        self.ctx.env.insert(
                                            f.name.name.as_str(),
                                            TypeScheme::mono(Type::Never),
                                        );
                                    }
                                }
                            }
                        }
                    }
                    return Ok(());
                }

                // Extract the tag name from the path
                let tag = if path.segments.len() == 1 {
                    if let verum_ast::ty::PathSegment::Name(id) = &path.segments[0] {
                        id.name.as_str()
                    } else {
                        return Err(TypeError::Other(verum_common::Text::from(format!(
                            "Invalid variant constructor path at {}",
                            span_to_line_col(pattern.span)
                        ))));
                    }
                } else {
                    // Multi-segment paths: Module::Type::Variant
                    // For now, take the last segment as the variant tag
                    if let Some(verum_ast::ty::PathSegment::Name(id)) = path.segments.last() {
                        id.name.as_str()
                    } else {
                        return Err(TypeError::Other(verum_common::Text::from(format!(
                            "Invalid multi-segment variant path at {}",
                            span_to_line_col(pattern.span)
                        ))));
                    }
                };

                // Qualified-pattern support: `TypeName.Variant(…)` in a
                // multi-type scrutinee context (e.g. `recover` block of a
                // function with `throws(A | B)`). The penultimate segment
                // names the type; resolve the variant against it rather
                // than against the scrutinee type, which may carry only
                // the first union member's variants.
                let qualifier_name: Option<&str> = if path.segments.len() >= 2 {
                    match &path.segments[path.segments.len() - 2] {
                        verum_ast::ty::PathSegment::Name(id) => Some(id.name.as_str()),
                        _ => None,
                    }
                } else {
                    None
                };

                // Expand Generic types like Maybe<T> and Result<T,E> to their variant form
                let mut expanded_ty = self.expand_generic_to_variant(pattern_referent(&scheme.ty))?;
                if crate::ctor_trace_enabled() {
                    let st = format!("{:?}", scheme.ty);
                    let et = format!("{:?}", expanded_ty);
                    eprintln!(
                        "[ctor-trace] bind_pattern expand: scheme.ty={} -> expanded={}",
                        &st[..st.len().min(600)],
                        &et[..et.len().min(600)]
                    );
                }

                // If the pattern is explicitly qualified and the qualifier
                // resolves to a known variant type in scope, prefer the
                // qualifier's variant set.
                //
                // Two fallback paths after direct lookup_type fails (task
                // #139 AOT divergence): (1) the qualifier may live in
                // `inductive_constructors` registry only (populated for
                // stdlib variant types like VarError, IoError, … by
                // `register_stdlib_constructors_from_metadata` but NOT
                // pushed into `type_defs` for non-Type-table variants);
                // (2) the qualifier may be a type alias that resolves
                // to a Named that itself unpacks to a Variant.  Without
                // these, `match res { Err(VarError.NotPresent) => … }`
                // would surface `Pattern expects a variant type, but
                // scrutinee has type E` because the outer Result<T,E>
                // binds `payload_ty = E` (unsubstituted generic param)
                // and the inner pattern's qualifier never gets a
                // chance to override.
                // The qualifier override below re-derives the variant set from
                // the qualifier TYPE (e.g. `VarError` in `Err(VarError.X)`),
                // discarding the scrutinee's concrete type arguments.  That is
                // correct for a union-MEMBER qualifier that differs from the
                // scrutinee type, but WRONG when the qualifier IS the scrutinee's
                // own type (`Maybe.Some(v)` against `Maybe<Text>`): the raw
                // `lookup_type("Maybe")` variant carries the type's shared
                // (process-global) payload var, which the FIRST match poisons —
                // so a later `Text`/`Bool` match reads the poisoned `Int` and
                // fails `expected 'Int', found 'Text'` (async future_poll_sync).
                // In that case keep the already-substituted `expanded_ty`.
                let qualifier_is_scrutinee_type = qualifier_name.is_some_and(|q| {
                    let scrut_name = match &scheme.ty {
                        Type::Named { path, .. } => {
                            path.segments.last().and_then(|s| match s {
                                verum_ast::ty::PathSegment::Name(id) => Some(id.name.as_str()),
                                _ => None,
                            })
                        }
                        Type::Generic { name, .. } => Some(name.as_str()),
                        _ => None,
                    };
                    scrut_name == Some(q)
                });

                // QUALIFIED-OVERRIDE GUARD — the same rule the RECORD
                // pattern arm above already states in the same words:
                // only take the override when the scrutinee-derived
                // expansion is not already a variant set carrying this
                // pattern's tag. When it is, the scrutinee expansion is
                // authoritative, because its payloads carry the
                // instance's own substituted types.
                //
                // Two paired implementations of one rule, and only one
                // of them had it. The name test above catches a
                // scrutinee that still LOOKS like a named type, but by
                // the time a match arm reaches here the scrutinee has
                // usually been expanded to a `Type::Variant` with no
                // name left to compare — so `Maybe.Some(t)` against
                // `Maybe<Text>` fell through to the override, which
                // re-derives the variant set from the bare
                // `lookup_type("Maybe")` and freshens it: a payload
                // variable in place of the `Text` the expansion had
                // already worked out.
                //
                // Nothing detected that, because a sibling ARM normally
                // pins the variable anyway. Remove it — make the other
                // arm `Maybe.None => return 0` — and the binding has
                // nothing left to determine it:
                //
                //     error<E404>: Ambiguous type for `s`
                //
                // while the same match spelled `Some(t)` compiles.
                // The reference wrapper preserves the same instantiated payload.
                // Inspect through it without replacing the original type: the
                // binding mode below still needs to see that wrapper.
                let mut scrutinee_variant = &expanded_ty;
                while let Type::Reference { inner, .. }
                | Type::CheckedReference { inner, .. }
                | Type::UnsafeReference { inner, .. } = scrutinee_variant
                {
                    scrutinee_variant = inner;
                }
                let scrutinee_has_tag = match scrutinee_variant {
                    Type::Variant(variants) => variants.contains_key(tag),
                    _ => false,
                };

                if let Some(q) = qualifier_name
                    .filter(|_| !qualifier_is_scrutinee_type && !scrutinee_has_tag)
                {
                    // Direct path: lookup_type returns Variant directly.
                    let direct: Option<Type> = self
                        .ctx
                        .lookup_type(q)
                        .and_then(|def_ty| match def_ty.clone() {
                            Type::Variant(variants) => Some(Type::Variant(variants)),
                            _ => None,
                        });
                    if let Some(variant_ty) = direct {
                        // TEMPLATE-VAR-FRESHEN (#41 third door): the raw
                        // `lookup_type` Variant carries the registry's shared
                        // template vars; binding a payload against them lets
                        // the FIRST concrete match pin the var process-wide
                        // (e.g. SelectResult<Int,Int> pins T=Int, then a later
                        // SelectResult<Int,Text> reads Int).  Freshen per use.
                        expanded_ty = freshen_template_vars(&variant_ty);
                    } else {
                        // Fallback: `get_constructors` registry for
                        // stdlib types whose Variant payload lives in
                        // `inductive_constructors` (populated by
                        // `register_stdlib_constructors_from_metadata`)
                        // but never gets pushed into `type_defs` as a
                        // standalone Type::Variant.  Without this
                        // fallback, the AOT typechecker fails on
                        // `match res { Err(VarError.NotPresent) => … }`
                        // with "Pattern expects a variant type, but
                        // scrutinee has type E" — the outer
                        // Result<T,E>'s Err arm binds the inner
                        // pattern against the unsubstituted generic
                        // param `E`, and without resolving the
                        // qualifier `VarError` through the
                        // constructor registry, the inner pattern's
                        // qualifier never gets a chance to override.
                        let q_text = verum_common::Text::from(q);
                        if let Maybe::Some(constructors) =
                            self.ctx.get_constructors(&q_text)
                        {
                            let constructors = constructors.clone();
                            let mut variants: indexmap::IndexMap<
                                verum_common::Text,
                                Type,
                            > = indexmap::IndexMap::new();
                            for ctor in constructors.iter() {
                                let payload_ty = if ctor.args.is_empty() {
                                    Type::Unit
                                } else if ctor.args.len() == 1 {
                                    ctor.args
                                        .first()
                                        .map(|a| a.as_ref().clone())
                                        .unwrap_or(Type::Unit)
                                } else {
                                    Type::Tuple(
                                        ctor.args
                                            .iter()
                                            .map(|a| a.as_ref().clone())
                                            .collect(),
                                    )
                                };
                                variants.insert(ctor.name.clone(), payload_ty);
                            }
                            if !variants.is_empty() {
                                expanded_ty =
                                    freshen_template_vars(&Type::Variant(variants));
                            }
                        }
                    }
                }

                // Reported AFTER the qualifier override, because the
                // override is the decision worth seeing — printing
                // `expanded_ty` before it showed the substituted payload
                // for a pattern that then had it replaced by a fresh
                // variable, and read as proof the binding was fine.
                if crate::ctor_trace_enabled() {
                    let st = format!("{:?}", scheme.ty);
                    let et = format!("{:?}", expanded_ty);
                    eprintln!(
                        "[ctor-trace] bind_pattern tag={} qualifier={:?}                          scrutinee_has_tag={} scheme.ty={} -> expanded={}",
                        tag,
                        qualifier_name,
                        scrutinee_has_tag,
                        &st[..st.len().min(400)],
                        &et[..et.len().min(400)],
                    );
                }

                // Handle unresolved associated type projections (e.g., Item<_>)
                // If the scrutinee is an unresolved generic type that starts with uppercase
                // and has type variable args, treat it as potentially matching any pattern.
                // This handles patterns like: for item in iter { match item { Ok(v) => ..., Err(e) => ... } }
                // where item has type Item<_> (unresolved Iterator::Item).
                if let Type::Generic { name, args } = &expanded_ty {
                    let is_unresolved_assoc = name.as_str().starts_with("::")
                        || (name
                            .as_str()
                            .chars()
                            .next()
                            .is_some_and(|c| c.is_ascii_uppercase())
                            && !args.is_empty()
                            && args.iter().all(|a| matches!(a, Type::Var(_))));
                    if is_unresolved_assoc {
                        // Bind sub-patterns with fresh type vars
                        if let Some(variant_data) = data {
                            use verum_ast::pattern::VariantPatternData;
                            match variant_data {
                                VariantPatternData::Tuple(patterns) => {
                                    for p in patterns {
                                        self.bind_pattern(p, &Type::Var(TypeVar::fresh()))?;
                                    }
                                }
                                VariantPatternData::Record { fields, .. } => {
                                    for f in fields {
                                        if let Some(ref pat) = f.pattern {
                                            self.bind_pattern(pat, &Type::Var(TypeVar::fresh()))?;
                                        } else {
                                            // Shorthand field pattern — bind field name as variable
                                            self.ctx.env.insert(
                                                f.name.name.as_str(),
                                                TypeScheme::mono(Type::Var(TypeVar::fresh())),
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        return Ok(());
                    }
                }

                // Track if we're matching through a reference (for binding mode)
                // When matching &T against a pattern, bindings should be &FieldType

                // If we have a reference to a variant, unwrap it for matching
                // This handles cases like: match &opt { Maybe.Some(x) => ..., Maybe.None => ... }
                if let Type::Reference { inner, .. }
                | Type::CheckedReference { inner, .. }
                | Type::UnsafeReference { inner, .. } = &expanded_ty
                    && matches!(&**inner, Type::Variant(_))
                {
                    expanded_ty = (**inner).clone();
                }

                // Also handle references to Named types that are variants
                // e.g., match &tree { Tree.Node { value, ... } => ... }
                if let Type::Reference { inner, .. }
                | Type::CheckedReference { inner, .. }
                | Type::UnsafeReference { inner, .. } = &expanded_ty
                {
                    if let Type::Named { path, args } = &**inner {
                        let inner_type_name = path
                            .segments
                            .last()
                            .map(|seg| match seg {
                                verum_ast::ty::PathSegment::Name(id) => id.name.as_str(),
                                _ => "",
                            })
                            .unwrap_or("");

                        // Look up the Named type to see if it's a variant
                        if let Option::Some(def_ty) = self.ctx.lookup_type(inner_type_name) {
                            if let Type::Variant(variants) = def_ty.clone() {
                                // Found a variant type - substitute type args and use it
                                // For now, we'll use the variant directly (type args handled later)
                                let _ = args; // Used below in substitution
                                expanded_ty = freshen_template_vars(&Type::Variant(variants));
                            }
                        }
                    }
                }

                // Handle Named types that are variants (non-reference case)
                if let Type::Named { path, args } = &expanded_ty {
                    let named_type_name = path
                        .segments
                        .last()
                        .map(|seg| match seg {
                            verum_ast::ty::PathSegment::Name(id) => id.name.as_str(),
                            _ => "",
                        })
                        .unwrap_or("");

                    // Look up the Named type to see if it's a variant
                    if let Option::Some(def_ty) = self.ctx.lookup_type(named_type_name) {
                        if let Type::Variant(variants) = def_ty.clone() {
                            // Substitute parent type's generic params
                            // when args are present (`Maybe<Int>` /
                            // `Result<Text, E>` etc.).  Without this
                            // substitution every variant payload that
                            // references a parent generic
                            // (`Some(T)` → `Some(Type::Named{T})`)
                            // bound the pattern variable to the raw
                            // generic placeholder, breaking
                            // `m.method()` calls on bound vars.
                            let cloned_args = args.clone();
                            let substituted_variants = if !cloned_args.is_empty() {
                                let metadata_subst = self.core_metadata().and_then(|md| {
                                    md.types
                                        .get(&verum_common::Text::from(named_type_name))
                                        .map(|td| {
                                            let mut s: indexmap::IndexMap<
                                                verum_common::Text,
                                                Type,
                                            > = indexmap::IndexMap::new();
                                            for (gp, arg) in
                                                td.generic_params.iter().zip(cloned_args.iter())
                                            {
                                                s.insert(gp.name.clone(), arg.clone());
                                            }
                                            s
                                        })
                                });
                                if let Some(subst) = metadata_subst {
                                    let mut new_variants = indexmap::IndexMap::new();
                                    for (vname, payload) in variants.iter() {
                                        new_variants.insert(
                                            vname.clone(),
                                            self.substitute_type_params(payload, &subst),
                                        );
                                    }
                                    new_variants
                                } else {
                                    variants
                                }
                            } else {
                                variants
                            };
                            expanded_ty = Type::Variant(substituted_variants);
                        }
                    }
                }

                // The scrutinee type must be a variant type
                if let Type::Variant(variants) = &expanded_ty {
                    // Look up the variant tag in the variant type definition
                    match variants.get(tag) {
                        Some(variant_payload_ty) => {
                            // Validate and bind the payload pattern if present
                            if let Some(variant_data) = data {
                                use verum_ast::pattern::VariantPatternData;
                                match variant_data {
                                    // Tuple-style variant: Some(x), Ok(value), Point(x, y)
                                    VariantPatternData::Tuple(patterns) => {
                                        self.bind_variant_tuple_payload(
                                            tag,
                                            patterns,
                                            variant_payload_ty,
                                            pattern.span,
                                            &scheme.ty,
                                        )?;
                                    }
                                    // Record-style variant: Error { code, message }
                                    VariantPatternData::Record { fields, rest } => {
                                        self.bind_variant_record_payload(
                                            tag,
                                            fields,
                                            *rest,
                                            variant_payload_ty,
                                            pattern.span,
                                            &scheme.ty,
                                        )?;
                                    }
                                }
                            } else if !matches!(variant_payload_ty, Type::Unit) {
                                // No payload pattern provided but variant has a non-Unit payload.
                                // This is intentionally permitted for tag-only checks like
                                // `if x is Some` and `match x { Some => ... }` — the pattern
                                // tests the tag without destructuring the payload. The type
                                // narrowing system handles giving the correct narrowed type
                                // in the body of the match arm.
                            }
                            Ok(())
                        }
                        None => {
                            // Before reporting error, check if this is an active pattern
                            // invocation rather than a variant constructor. This occurs in
                            // And patterns like `IntVal(n) & Sign(Positive)` where Sign is
                            // an active pattern, not a variant of the matched type.
                            let tag_text: Text = tag.into();
                            if let Some((_param_tys, return_ty)) =
                                self.pattern_declarations.get(&tag_text).cloned()
                            {
                                // This is an active pattern! Bind sub-patterns against its return type.
                                let return_scheme = TypeScheme::mono(return_ty);
                                if let Some(variant_data) = data {
                                    use verum_ast::pattern::VariantPatternData;
                                    match variant_data {
                                        VariantPatternData::Tuple(bindings) => {
                                            for binding in bindings.iter() {
                                                self.bind_pattern_scheme(
                                                    binding,
                                                    return_scheme.clone(),
                                                )?;
                                            }
                                        }
                                        VariantPatternData::Record { fields, .. } => {
                                            for f in fields.iter() {
                                                if let Some(ref pat) = f.pattern {
                                                    self.bind_pattern_scheme(
                                                        pat,
                                                        return_scheme.clone(),
                                                    )?;
                                                } else {
                                                    // Shorthand field pattern — bind field name as variable
                                                    self.ctx.env.insert(
                                                        f.name.name.as_str(),
                                                        return_scheme.clone(),
                                                    );
                                                }
                                            }
                                        }
                                    }
                                }
                                Ok(())
                            } else {
                                // Provide helpful error with available variants
                                let available: List<_> =
                                    variants.keys().map(|s| s.as_str()).collect();
                                Err(TypeError::Other(verum_common::Text::from(format!(
                                    "Unknown variant constructor '{}' at {}. Available variants: [{}]",
                                    tag,
                                    pattern.span,
                                    available.join(", ")
                                ))))
                            }
                        }
                    }
                } else if let Type::Named {
                    path: type_path, ..
                } = &expanded_ty
                {
                    // Check if this is a newtype pattern: `let Counter(n) = value;`
                    // Newtypes are Named types with __newtype_inner_{name} stored
                    let type_name = type_path
                        .segments
                        .last()
                        .map(|seg| match seg {
                            verum_ast::ty::PathSegment::Name(id) => id.name.as_str(),
                            _ => "",
                        })
                        .unwrap_or("");

                    // Verify the pattern name matches the type name.
                    // ALIAS HOP (#41 async_ops): the pattern may use an
                    // alias of the scrutinee's type — `JoinHandleOpaque(v)`
                    // over RawJoinHandleOpaque when
                    // `type JoinHandleOpaque is RawJoinHandleOpaque;`.
                    // Resolve the tag's alias chain before comparing, so
                    // newtype/tuple-struct destructure works through the
                    // alias exactly as it does on the underlying name.
                    let tag_matches_type = tag == type_name
                        || matches!(
                            self.ctx.lookup_type(tag),
                            Option::Some(Type::Named { path, .. })
                                if path
                                    .segments
                                    .last()
                                    .and_then(|seg| match seg {
                                        verum_ast::ty::PathSegment::Name(id) =>
                                            Some(id.name.as_str()),
                                        _ => None,
                                    })
                                    == Some(type_name)
                        );
                    if tag_matches_type {
                        // Check for newtype first
                        let inner_key = format!("__newtype_inner_{}", type_name);
                        if let Option::Some(inner_ty) = self.ctx.lookup_type(&inner_key) {
                            // This is a newtype destructure: Counter(n) where Counter wraps Int
                            let inner_ty = inner_ty.clone();
                            if let Some(variant_data) = data {
                                use verum_ast::pattern::VariantPatternData;
                                match variant_data {
                                    VariantPatternData::Tuple(patterns) => {
                                        if patterns.len() == 1 {
                                            // Bind the single pattern to the inner type
                                            self.bind_pattern(&patterns[0], &inner_ty)?;
                                        } else {
                                            return Err(TypeError::Other(
                                                verum_common::Text::from(format!(
                                                    "Newtype pattern {} expects exactly 1 field, but {} were provided at {}",
                                                    tag,
                                                    patterns.len(),
                                                    span_to_line_col(pattern.span)
                                                )),
                                            ));
                                        }
                                    }
                                    VariantPatternData::Record { .. } => {
                                        return Err(TypeError::Other(verum_common::Text::from(
                                            format!(
                                                "Newtype pattern {} cannot use record syntax at {}",
                                                tag,
                                                span_to_line_col(pattern.span)
                                            ),
                                        )));
                                    }
                                }
                            }
                            return Ok(());
                        }

                        // Check for tuple struct: type Color is (Int, Int, Int)
                        let tuple_fields_key = format!("__tuple_fields_{}", type_name);
                        if let Option::Some(Type::Tuple(field_types)) =
                            self.ctx.lookup_type(&tuple_fields_key)
                        {
                            // This is a tuple struct destructure: Color(r, g, b)
                            let field_types = field_types.clone();
                            if let Some(variant_data) = data {
                                use verum_ast::pattern::VariantPatternData;
                                match variant_data {
                                    VariantPatternData::Tuple(patterns) => {
                                        if patterns.len() == field_types.len() {
                                            // Bind each pattern to the corresponding field type
                                            for (pat, field_ty) in
                                                patterns.iter().zip(field_types.iter())
                                            {
                                                self.bind_pattern(pat, field_ty)?;
                                            }
                                        } else {
                                            return Err(TypeError::Other(
                                                verum_common::Text::from(format!(
                                                    "Tuple struct pattern {} expects {} fields, but {} were provided at {}",
                                                    tag,
                                                    field_types.len(),
                                                    patterns.len(),
                                                    span_to_line_col(pattern.span)
                                                )),
                                            ));
                                        }
                                    }
                                    VariantPatternData::Record { .. } => {
                                        return Err(TypeError::Other(verum_common::Text::from(
                                            format!(
                                                "Tuple struct pattern {} cannot use record syntax at {}",
                                                tag,
                                                span_to_line_col(pattern.span)
                                            ),
                                        )));
                                    }
                                }
                            }
                            return Ok(());
                        }
                    }

                    // Handle generic wrapper destructure for Named types: Heap(inner_val) matching Heap<T>
                    if let Type::Named { args, .. } = &expanded_ty {
                        if tag_matches_type && args.len() == 1 {
                            if let Some(variant_data) = data {
                                use verum_ast::pattern::VariantPatternData;
                                match variant_data {
                                    VariantPatternData::Tuple(patterns) => {
                                        if patterns.len() == 1 {
                                            self.bind_pattern(&patterns[0], &args[0])?;
                                        } else {
                                            return Err(TypeError::Other(
                                                verum_common::Text::from(format!(
                                                    "Generic wrapper pattern {} expects exactly 1 field, but {} were provided at {}",
                                                    tag,
                                                    patterns.len(),
                                                    span_to_line_col(pattern.span)
                                                )),
                                            ));
                                        }
                                    }
                                    VariantPatternData::Record { .. } => {
                                        return Err(TypeError::Other(verum_common::Text::from(
                                            format!(
                                                "Generic wrapper pattern {} cannot use record syntax at {}",
                                                tag,
                                                span_to_line_col(pattern.span)
                                            ),
                                        )));
                                    }
                                }
                            }
                            return Ok(());
                        }
                    }

                    // Auto-deref through Heap<T>/Shared<T> for variant pattern matching
                    // This enables `match heap_val { Cons(v, rest) => ..., Nil => ... }`
                    // on a Heap<IntList> scrutinee by unwrapping to IntList first.
                    if WKT::is_smart_pointer_name(type_name) {
                        if let Type::Named { args, .. } = &expanded_ty {
                            if args.len() == 1 {
                                return self.bind_pattern(pattern, &args[0]);
                            }
                        }
                    }

                    // For unknown/unresolved types, allow variant pattern matching
                    if matches!(
                        &expanded_ty,
                        Type::Var(_) | Type::Unknown | Type::Placeholder { .. }
                    ) {
                        if let Maybe::Some(variant_data) = data {
                            use verum_ast::pattern::VariantPatternData;
                            match variant_data {
                                VariantPatternData::Tuple(patterns) => {
                                    for p in patterns.iter() {
                                        self.bind_pattern(p, &Type::Var(TypeVar::fresh()))?;
                                    }
                                }
                                VariantPatternData::Record { fields, .. } => {
                                    for fp in fields.iter() {
                                        if let Maybe::Some(ref pat) = fp.pattern {
                                            self.bind_pattern(pat, &Type::Var(TypeVar::fresh()))?;
                                        } else {
                                            // Shorthand field pattern — bind field name as variable
                                            self.ctx.env.insert(
                                                fp.name.name.as_str(),
                                                TypeScheme::mono(Type::Var(TypeVar::fresh())),
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        return Ok(());
                    }
                    // Check if this is a constant pattern on a numeric Named type
                    // e.g., match rtype { DNS_TYPE_A => ... } where rtype: UInt16
                    let is_numeric_named = matches!(
                        type_name,
                        "Int8"
                            | "Int16"
                            | "Int32"
                            | "Int64"
                            | "UInt8"
                            | "UInt16"
                            | "UInt32"
                            | "UInt64"
                            | "ISize"
                            | "USize"
                            | "Float32"
                            | "Float64"
                            | "Byte"
                    );
                    if is_numeric_named && data.is_none() {
                        if let Some(const_scheme) = self.ctx.env.lookup(tag) {
                            let const_ty = self.unifier.apply(&const_scheme.ty);
                            let is_variant_constructor = matches!(
                                &const_ty,
                                Type::Variant(_) | Type::Generic { .. }
                            ) || matches!(
                                &const_ty,
                                Type::Function { return_type, .. }
                                    if matches!(return_type.as_ref(), Type::Variant(_) | Type::Generic { .. })
                            );
                            if !is_variant_constructor {
                                let resolved_scrutinee = self.unifier.apply(&expanded_ty);
                                if self
                                    .unifier
                                    .unify(&const_ty, &resolved_scrutinee, pattern.span)
                                    .is_ok()
                                {
                                    return Ok(());
                                }
                            }
                        }
                    }

                    // Try resolving Type::Named to a Type::Variant via the
                    // inductive_constructors registry — populated by
                    // `register_stdlib_constructors_from_metadata` for
                    // stdlib variant types (Result, Maybe, Ordering, …)
                    // and by user-side `register_inductive_type` calls
                    // for user-declared sum types.  Without this fall-
                    // back, every `match res { Ok(p) => …, Err(e) => …
                    // }` over a Result/Maybe/IoResult scrutinee fails
                    // `Pattern expects a variant type` despite the
                    // constructor info being available.
                    let type_name_text = verum_common::Text::from(type_name);
                    if let Maybe::Some(constructors) =
                        self.ctx.get_constructors(&type_name_text)
                    {
                        let constructors = constructors.clone();
                        let mut variants: indexmap::IndexMap<verum_common::Text, Type> =
                            indexmap::IndexMap::new();
                        for ctor in constructors.iter() {
                            let payload_ty = if ctor.args.is_empty() {
                                Type::Unit
                            } else if ctor.args.len() == 1 {
                                ctor.args
                                    .first()
                                    .map(|a| a.as_ref().clone())
                                    .unwrap_or(Type::Unit)
                            } else {
                                Type::Tuple(
                                    ctor.args.iter().map(|a| a.as_ref().clone()).collect(),
                                )
                            };
                            variants.insert(ctor.name.clone(), payload_ty);
                        }
                        if !variants.is_empty() {
                            let variant_type =
                                freshen_template_vars(&Type::Variant(variants));
                            return self.bind_pattern(pattern, &variant_type);
                        }
                    }

                    // Not a newtype or tuple struct
                    Err(TypeError::Other(verum_common::Text::from(format!(
                        "Pattern expects a variant type, but scrutinee has type {} at {}",
                        expanded_ty,
                        span_to_line_col(pattern.span)
                    ))))
                } else if let Type::Generic {
                    name: generic_name,
                    args,
                } = &expanded_ty
                {
                    // Handle generic wrapper destructure: Heap(inner_val) matching Heap<T>
                    if tag == generic_name.as_str() && args.len() == 1 {
                        if let Some(variant_data) = data {
                            use verum_ast::pattern::VariantPatternData;
                            match variant_data {
                                VariantPatternData::Tuple(patterns) => {
                                    if patterns.len() == 1 {
                                        self.bind_pattern(&patterns[0], &args[0])?;
                                    } else {
                                        return Err(TypeError::Other(verum_common::Text::from(
                                            format!(
                                                "Generic wrapper pattern {} expects exactly 1 field, but {} were provided at {}",
                                                tag,
                                                patterns.len(),
                                                span_to_line_col(pattern.span)
                                            ),
                                        )));
                                    }
                                }
                                VariantPatternData::Record { .. } => {
                                    return Err(TypeError::Other(verum_common::Text::from(
                                        format!(
                                            "Generic wrapper pattern {} cannot use record syntax at {}",
                                            tag,
                                            span_to_line_col(pattern.span)
                                        ),
                                    )));
                                }
                            }
                        }
                        Ok(())
                    } else if WKT::is_smart_pointer_name(generic_name.as_str()) && args.len() == 1 {
                        // Auto-deref through Heap<T>/Shared<T> for variant pattern matching
                        self.bind_pattern(pattern, &args[0])
                    } else {
                        // Generic variant pattern matching for any named sum type (e.g., Maybe<T>, Result<T,E>).
                        // Look up the type definition to discover its registered variants
                        // instead of hardcoding specific type names like Maybe/Result.
                        let type_def = self.ctx.lookup_type(generic_name.as_str()).cloned();
                        let mut variant_map = match &type_def {
                            Some(Type::Variant(variants)) => Some(variants.clone()),
                            _ => None,
                        };

                        // Lazy-path fallback: when `type_def` is not a
                        // Type::Variant (typical when stdlib types
                        // were registered via `ensure_stdlib_type_loaded`
                        // which stores them as Type::Named/Generic
                        // handles), build the variant map from the
                        // inductive_constructors registry.  Closes
                        // pattern-matching errors on `IoResult<T>` /
                        // `Result<T,E>` / `Maybe<T>` scrutinees that
                        // resolve to type aliases of variant types.
                        if variant_map.is_none() {
                            let gname = verum_common::Text::from(generic_name.as_str());
                            if let Maybe::Some(constructors) = self.ctx.get_constructors(&gname) {
                                let mut variants: indexmap::IndexMap<verum_common::Text, Type> =
                                    indexmap::IndexMap::new();
                                for ctor in constructors.iter() {
                                    let payload_ty = if ctor.args.is_empty() {
                                        Type::Unit
                                    } else if ctor.args.len() == 1 {
                                        ctor.args
                                            .first()
                                            .map(|a| a.as_ref().clone())
                                            .unwrap_or(Type::Unit)
                                    } else {
                                        Type::Tuple(
                                            ctor.args
                                                .iter()
                                                .map(|a| a.as_ref().clone())
                                                .collect(),
                                        )
                                    };
                                    variants.insert(ctor.name.clone(), payload_ty);
                                }
                                if !variants.is_empty() {
                                    let freshened =
                                        freshen_template_vars(&Type::Variant(variants));
                                    if let Type::Variant(vs) = freshened {
                                        variant_map = Some(vs);
                                    }
                                }
                            }
                        }
                        // Type-alias fallback: if generic_name resolves
                        // to an alias target via the unifier's alias
                        // registry (e.g. IoResult<T> → Result<T, IoError>),
                        // expand and recurse.
                        if variant_map.is_none() {
                            if let Some(expanded) = self.unifier.try_expand_alias(&expanded_ty) {
                                if !matches!(&expanded, Type::Generic { .. } | Type::Named { .. })
                                    || matches!(&expanded, Type::Variant(_))
                                {
                                    return self.bind_pattern(pattern, &expanded);
                                }
                                // The expansion is itself a Named/Generic
                                // — recurse so its constructor/variant
                                // resolution kicks in.
                                return self.bind_pattern(pattern, &expanded);
                            }
                        }

                        // Strip qualified prefix (e.g., "Maybe.Some" -> "Some")
                        let bare_tag = tag.rsplit('.').next().unwrap_or(tag);

                        if let Some(ref variants) = variant_map {
                            if variants.contains_key(bare_tag) {
                                // This tag is a valid variant of the type
                                let variant_payload =
                                    variants.get(bare_tag).cloned().unwrap_or(Type::Unit);
                                let is_unit_variant = matches!(&variant_payload, Type::Unit);

                                if is_unit_variant {
                                    // Unit variant (like None): no payload expected
                                    Ok(())
                                } else if let Some(variant_data) = data {
                                    // Data-carrying variant: bind pattern to the
                                    // inner type with positional generic
                                    // substitution.  Build a name → arg map
                                    // from the parent type's type_params (e.g.
                                    // for `Result<Text, StreamError>`,
                                    // `T → Text, E → StreamError`) and
                                    // recursively rewrite the variant payload
                                    // using that map.  Closes
                                    // `m.len() / .find() / .as_path()` failures
                                    // on `Ok(m)` patterns where m landed as
                                    // raw `T` instead of the concrete arg.
                                    let type_params_key =
                                        format!("__type_params_{}", generic_name);
                                    let mut subst: indexmap::IndexMap<verum_common::Text, Type> =
                                        indexmap::IndexMap::new();
                                    if let Some(Type::Record(params_map)) =
                                        self.ctx.lookup_type(type_params_key.as_str()).cloned()
                                    {
                                        for ((param_name, _param_ty), arg) in
                                            params_map.iter().zip(args.iter())
                                        {
                                            subst.insert(param_name.clone(), arg.clone());
                                        }
                                    }
                                    // Fallback: if no type_params recorded
                                    // (lazy-loaded stdlib types), use the
                                    // generic args' positional names
                                    // T/E/K/V from the parent type's
                                    // declared `generic_params` in
                                    // CoreMetadata.  This is what the
                                    // typechecker has at bind time when
                                    // type_params_key isn't populated.
                                    if subst.is_empty() {
                                        if let Some(metadata) = self.core_metadata() {
                                            let gname = verum_common::Text::from(
                                                generic_name.as_str(),
                                            );
                                            if let Some(td) = metadata.types.get(&gname) {
                                                for (gp, arg) in td
                                                    .generic_params
                                                    .iter()
                                                    .zip(args.iter())
                                                {
                                                    subst.insert(gp.name.clone(), arg.clone());
                                                }
                                            }
                                        }
                                    }
                                    let concrete_payload = if !subst.is_empty() {
                                        self.substitute_type_params(&variant_payload, &subst)
                                    } else if args.len() == 1 {
                                        // Last-resort: single-arg
                                        // positional substitution (the
                                        // pre-existing fallback for
                                        // `Maybe<T>` etc.).
                                        match &variant_payload {
                                            Type::Var(_) => args[0].clone(),
                                            _ => args[0].clone(),
                                        }
                                    } else {
                                        variant_payload.clone()
                                    };

                                    use verum_ast::pattern::VariantPatternData;
                                    match variant_data {
                                        VariantPatternData::Tuple(patterns) => {
                                            if patterns.len() == 1 {
                                                self.bind_pattern(&patterns[0], &concrete_payload)?;
                                            } else {
                                                return Err(TypeError::Other(
                                                    verum_common::Text::from(format!(
                                                        "{} pattern expects exactly 1 field, but {} were provided at {}",
                                                        bare_tag,
                                                        patterns.len(),
                                                        span_to_line_col(pattern.span)
                                                    )),
                                                ));
                                            }
                                        }
                                        VariantPatternData::Record { .. } => {
                                            return Err(TypeError::Other(
                                                verum_common::Text::from(format!(
                                                    "{} pattern cannot use record syntax at {}",
                                                    bare_tag,
                                                    span_to_line_col(pattern.span)
                                                )),
                                            ));
                                        }
                                    }
                                    Ok(())
                                } else {
                                    // Data-carrying variant without data in pattern - ok (ignores payload)
                                    Ok(())
                                }
                            } else {
                                Err(TypeError::Other(verum_common::Text::from(format!(
                                    "Pattern '{}' is not a variant of {} at {}",
                                    tag,
                                    generic_name,
                                    span_to_line_col(pattern.span)
                                ))))
                            }
                        } else {
                            // No variant definition found for this generic type.
                            // Allow pattern matching with fresh type variables - the type
                            // may come from a module that hasn't fully registered its variants.
                            if let Maybe::Some(variant_data) = data {
                                use verum_ast::pattern::VariantPatternData;
                                match variant_data {
                                    VariantPatternData::Tuple(patterns) => {
                                        for p in patterns.iter() {
                                            self.bind_pattern(p, &Type::Var(TypeVar::fresh()))?;
                                        }
                                    }
                                    VariantPatternData::Record { fields, .. } => {
                                        for fp in fields.iter() {
                                            if let Maybe::Some(ref pat) = fp.pattern {
                                                self.bind_pattern(
                                                    pat,
                                                    &Type::Var(TypeVar::fresh()),
                                                )?;
                                            } else {
                                                // Shorthand field pattern — bind field name as variable
                                                self.ctx.env.insert(
                                                    fp.name.name.as_str(),
                                                    TypeScheme::mono(Type::Var(TypeVar::fresh())),
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                            Ok(())
                        }
                    }
                } else if let Type::Reference { inner, .. }
                | Type::CheckedReference { inner, .. }
                | Type::UnsafeReference { inner, .. } = &expanded_ty
                {
                    // Handle reference to newtype: `let Counter(n) = &counter;`
                    if let Type::Named {
                        path: type_path, ..
                    } = &**inner
                    {
                        let type_name = type_path
                            .segments
                            .last()
                            .map(|seg| match seg {
                                verum_ast::ty::PathSegment::Name(id) => id.name.as_str(),
                                _ => "",
                            })
                            .unwrap_or("");

                        if tag == type_name {
                            let inner_key = format!("__newtype_inner_{}", type_name);
                            if let Option::Some(inner_ty) = self.ctx.lookup_type(&inner_key) {
                                let inner_ty = inner_ty.clone();
                                if let Some(variant_data) = data {
                                    use verum_ast::pattern::VariantPatternData;
                                    match variant_data {
                                        VariantPatternData::Tuple(patterns) => {
                                            if patterns.len() == 1 {
                                                // For references, bind to reference of inner type
                                                let ref_inner = Type::Reference {
                                                    inner: Box::new(inner_ty.clone()),
                                                    mutable: false,
                                                };
                                                self.bind_pattern(&patterns[0], &ref_inner)?;
                                            } else {
                                                return Err(TypeError::Other(
                                                    verum_common::Text::from(format!(
                                                        "Newtype pattern {} expects exactly 1 field at {}",
                                                        tag,
                                                        span_to_line_col(pattern.span)
                                                    )),
                                                ));
                                            }
                                        }
                                        VariantPatternData::Record { .. } => {
                                            return Err(TypeError::Other(
                                                verum_common::Text::from(format!(
                                                    "Newtype pattern {} cannot use record syntax at {}",
                                                    tag,
                                                    span_to_line_col(pattern.span)
                                                )),
                                            ));
                                        }
                                    }
                                }
                                return Ok(());
                            }
                        }
                    }
                    // Reference to unresolvable type - allow permissive matching
                    if let Maybe::Some(variant_data) = data {
                        use verum_ast::pattern::VariantPatternData;
                        match variant_data {
                            VariantPatternData::Tuple(patterns) => {
                                for p in patterns.iter() {
                                    self.bind_pattern(p, &Type::Var(TypeVar::fresh()))?;
                                }
                            }
                            VariantPatternData::Record { fields, .. } => {
                                for fp in fields.iter() {
                                    if let Maybe::Some(ref pat) = fp.pattern {
                                        self.bind_pattern(pat, &Type::Var(TypeVar::fresh()))?;
                                    } else {
                                        // Shorthand field pattern — bind field name as variable
                                        self.ctx.env.insert(
                                            fp.name.name.as_str(),
                                            TypeScheme::mono(Type::Var(TypeVar::fresh())),
                                        );
                                    }
                                }
                            }
                        }
                    }
                    Ok(())
                } else if matches!(
                    &expanded_ty,
                    Type::Int | Type::Char | Type::Bool | Type::Float | Type::Text
                ) || matches!(&expanded_ty, Type::Named { path, .. } if {
                    let name = path.segments.last().map(|seg| match seg {
                        verum_ast::ty::PathSegment::Name(id) => id.name.as_str(),
                        _ => "",
                    }).unwrap_or("");
                    matches!(name, "Int8" | "Int16" | "Int32" | "Int64"
                        | "UInt8" | "UInt16" | "UInt32" | "UInt64"
                        | "ISize" | "USize" | "Float32" | "Float64"
                        | "Byte")
                }) {
                    // Constant pattern matching for primitive types
                    // This enables: match rtype { DNS_TYPE_A => ..., DNS_TYPE_AAAA => ... }
                    // where DNS_TYPE_A is a const Int = 1
                    //

                    // Also supports:
                    // - Guards: DNS_TYPE_A if condition => ...
                    // - Or-patterns: DNS_TYPE_CNAME | DNS_TYPE_NS => ...
                    // - Wildcard: _ => ... (handled separately)

                    if data.is_none() {
                        // Simple identifier pattern with no payload - check if it's a constant
                        if let Some(const_scheme) = self.ctx.env.lookup(tag) {
                            let const_ty = self.unifier.apply(&const_scheme.ty);
                            // Skip variant constructors from unrelated types — they are not
                            // constants. E.g., DnsRecordType.A should not match when
                            // scrutinee is Int/Char/Bool/Float/Text. Only true constants
                            // should be considered for constant-pattern matching.
                            let is_variant_constructor = matches!(
                                &const_ty,
                                Type::Variant(_) | Type::Generic { .. }
                            ) || matches!(
                                &const_ty,
                                Type::Function { return_type, .. }
                                    if matches!(return_type.as_ref(), Type::Variant(_) | Type::Generic { .. })
                            );
                            if !is_variant_constructor {
                                let resolved_scrutinee = self.unifier.apply(&expanded_ty);
                                // Verify the constant type is compatible with scrutinee type
                                if self
                                    .unifier
                                    .unify(&const_ty, &resolved_scrutinee, pattern.span)
                                    .is_ok()
                                {
                                    // Valid constant pattern - will be checked for equality at runtime
                                    return Ok(());
                                } else {
                                    return Err(TypeError::Other(verum_common::Text::from(
                                        format!(
                                            "Constant pattern '{}' has type {}, but scrutinee has type {} at {}",
                                            tag,
                                            const_ty,
                                            resolved_scrutinee,
                                            span_to_line_col(pattern.span)
                                        ),
                                    )));
                                }
                            }
                            // Fall through: variant constructor in env doesn't apply to
                            // primitive scrutinee — treat as unresolved pattern below
                        }
                    }
                    // Before reporting error, check if this is an active pattern
                    // invocation on a primitive type. Active patterns like Even(half)
                    // take the matched value and return a result type.
                    {
                        let tag_text: Text = tag.into();
                        if let Some((_param_tys, return_ty)) =
                            self.pattern_declarations.get(&tag_text).cloned()
                        {
                            // This is an active pattern! Bind sub-patterns against its return type.
                            let return_scheme = TypeScheme::mono(return_ty);
                            if let Some(variant_data) = data {
                                use verum_ast::pattern::VariantPatternData;
                                match variant_data {
                                    VariantPatternData::Tuple(bindings) => {
                                        for binding in bindings.iter() {
                                            self.bind_pattern_scheme(
                                                binding,
                                                return_scheme.clone(),
                                            )?;
                                        }
                                    }
                                    VariantPatternData::Record { fields, .. } => {
                                        for f in fields.iter() {
                                            if let Some(ref pat) = f.pattern {
                                                self.bind_pattern_scheme(
                                                    pat,
                                                    return_scheme.clone(),
                                                )?;
                                            } else {
                                                // Shorthand field pattern — bind field name as variable
                                                self.ctx.env.insert(
                                                    f.name.name.as_str(),
                                                    return_scheme.clone(),
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                            return Ok(());
                        }
                    }
                    // Not a constant or active pattern - could be a variable binding attempt on a primitive
                    // In Verum, single identifiers without 'let' in match arms are constants, not bindings
                    Err(TypeError::Other(verum_common::Text::from(format!(
                        "Pattern '{}' is not a defined constant. To match {} values, use literal patterns (e.g., 1, 'a') or define a constant. At {}",
                        tag,
                        expanded_ty,
                        span_to_line_col(pattern.span)
                    ))))
                } else if let Type::Var(tv) = &expanded_ty {
                    // The scrutinee type is an unresolved type variable.
                    // Try applying unifier to resolve it, then retry matching.
                    let resolved = self.unifier.apply(&expanded_ty);
                    let _ = tv; // suppress unused warning
                    if !matches!(&resolved, Type::Var(_)) {
                        // Resolved to a concrete type - retry by recursing with resolved type
                        self.bind_pattern_scheme(pattern, TypeScheme::mono(resolved))
                    } else {
                        // Unresolved type variable: allow variant pattern matching
                        // by binding sub-patterns with fresh type variables.
                        // This handles cases like `match iter_item { Ok(v) => ... }`
                        // where the item type hasn't been fully resolved yet.
                        if let Maybe::Some(variant_data) = data {
                            use verum_ast::pattern::VariantPatternData;
                            match variant_data {
                                VariantPatternData::Tuple(patterns) => {
                                    for p in patterns.iter() {
                                        self.bind_pattern(p, &Type::Var(TypeVar::fresh()))?;
                                    }
                                }
                                VariantPatternData::Record { fields, .. } => {
                                    for fp in fields.iter() {
                                        if let Maybe::Some(ref pat) = fp.pattern {
                                            self.bind_pattern(pat, &Type::Var(TypeVar::fresh()))?;
                                        } else {
                                            // Shorthand field pattern — bind field name as variable
                                            self.ctx.env.insert(
                                                fp.name.name.as_str(),
                                                TypeScheme::mono(Type::Var(TypeVar::fresh())),
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        Ok(())
                    }
                } else {
                    // For unresolvable types (e.g., `Unknown`, imported types without variant
                    // definitions), allow variant matching with fresh type variables rather than
                    // hard-erroring. This enables gradual typing and dynamic dispatch patterns.
                    if let Maybe::Some(variant_data) = data {
                        use verum_ast::pattern::VariantPatternData;
                        match variant_data {
                            VariantPatternData::Tuple(patterns) => {
                                for p in patterns.iter() {
                                    self.bind_pattern(p, &Type::Var(TypeVar::fresh()))?;
                                }
                            }
                            VariantPatternData::Record { fields, .. } => {
                                for fp in fields.iter() {
                                    if let Maybe::Some(ref pat) = fp.pattern {
                                        self.bind_pattern(pat, &Type::Var(TypeVar::fresh()))?;
                                    } else {
                                        // Shorthand field pattern — bind field name as variable
                                        self.ctx.env.insert(
                                            fp.name.name.as_str(),
                                            TypeScheme::mono(Type::Var(TypeVar::fresh())),
                                        );
                                    }
                                }
                            }
                        }
                    }
                    Ok(())
                }
            }

            PatternKind::Or(patterns) => {
                // Or patterns: "A | B" must bind identical variable names with compatible types in both arms
                // All alternatives must bind same variables with same types
                if patterns.is_empty() {
                    return Ok(());
                }

                // Collect bindings from first pattern
                let first_bindings = self.collect_place_bindings(&patterns[0], &scheme.ty, projected)?;

                // Check all other patterns have same bindings
                for (i, pat) in patterns.iter().enumerate().skip(1) {
                    let bindings = self.collect_place_bindings(pat, &scheme.ty, projected)?;

                    // Check that binding sets are identical
                    if first_bindings.len() != bindings.len() {
                        return Err(TypeError::Other(verum_common::Text::from(format!(
                            "or-pattern alternative {} binds {} variables, but first alternative binds {}",
                            i,
                            bindings.len(),
                            first_bindings.len()
                        ))));
                    }

                    for (name, ty) in &first_bindings {
                        match bindings.iter().find(|(n, _)| n == name) {
                            Some((_, alt_ty)) => {
                                // Verify types match
                                if !self.subtyping.is_subtype(ty, alt_ty)
                                    || !self.subtyping.is_subtype(alt_ty, ty)
                                {
                                    return Err(TypeError::Other(verum_common::Text::from(
                                        format!(
                                            "or-pattern alternative {} binds variable '{}' with type {}, but first alternative has type {}",
                                            i, name, alt_ty, ty
                                        ),
                                    )));
                                }
                            }
                            None => {
                                return Err(TypeError::Other(verum_common::Text::from(format!(
                                    "or-pattern alternative {} does not bind variable '{}' which is bound in first alternative",
                                    i, name
                                ))));
                            }
                        }
                    }

                    // Check for extra bindings
                    for (name, _) in &bindings {
                        if !first_bindings.iter().any(|(n, _)| n == name) {
                            return Err(TypeError::Other(verum_common::Text::from(format!(
                                "or-pattern alternative {} binds variable '{}' which is not bound in first alternative",
                                i, name
                            ))));
                        }
                    }
                }

                // Matching binding sets is not proof that the alternatives
                // are valid patterns. Check every alternative through the
                // ordinary binder, preserving reference and ownership state.
                // The first alternative supplies the final common bindings.
                for pattern in patterns.iter().rev() {
                    self.bind_place_pattern(pattern, scheme.clone(), projected)?;
                }

                Ok(())
            }

            PatternKind::Range {
                start,
                end,
                inclusive: _,
            } => {
                // Range patterns are for matching literals
                // Range patterns: "a..=b" requires Ord protocol on the matched type for comparison
                // Validate that bound literals are compatible with the type
                if let Some(start_lit) = start {
                    let start_ty = self.infer_literal(start_lit);
                    self.unifier.unify(&start_ty, &scheme.ty, pattern.span)?;
                }
                if let Some(end_lit) = end {
                    let end_ty = self.infer_literal(end_lit);
                    self.unifier.unify(&end_ty, &scheme.ty, pattern.span)?;
                }
                Ok(())
            }

            PatternKind::Rest => {
                // Rest pattern (..) - used in slice patterns
                // Captures remaining elements, type inferred from context
                // No bindings introduced directly
                Ok(())
            }

            PatternKind::Array(patterns) => {
                // Array pattern: [a, b, c]
                // Array patterns: match fixed-length arrays with element patterns, length must match at compile time
                // When matching through a reference (&[T]), bindings get reference type (&T)
                let is_reference = matches!(
                    &scheme.ty,
                    Type::Reference { .. }
                        | Type::CheckedReference { .. }
                        | Type::UnsafeReference { .. }
                );
                // Auto-deref: if matching &[T] or &&[T] with array pattern, use inner type
                let effective_ty = self.unwrap_references(&scheme.ty);
                // Handle Array, Slice, and collection types ([...] syntax works on all)
                let element: Type = if let Some(elem) = self.element_type_of(&effective_ty) {
                    elem
                } else {
                    return Err(TypeError::Other(verum_common::Text::from(format!(
                        "Expected array type for array pattern, found {}",
                        scheme.ty
                    ))));
                };
                // LENGTH IS PART OF THE TYPE, so a pattern of the wrong
                // length is a type error and not a runtime surprise.
                //
                // Measured 2026-09-03 before this check existed:
                //
                //     let [x, y]:       [Int;3] = f();  compiled, printed 2,
                //                                       dropping the third
                //     let [w, x, y, z]: [Int;3] = f();  compiled, died at RUN
                //                                       time, index out of bounds
                //
                // Both lengths are static: the annotation says 3, the
                // pattern says 2 or 4. `docs/language/destructuring.md`
                // promised exactly this diagnostic; the promise was
                // right and the behaviour was not.
                //
                // A `..` rest pattern means "and the others", so a
                // pattern containing one is checked as a LOWER bound.
                if let Type::Array { size: Some(crate::ty::ArrayLength::Known(n)), .. } = &effective_ty {
                    let has_rest = patterns
                        .iter()
                        .any(|p| matches!(p.kind, verum_ast::PatternKind::Rest));
                    let bound = patterns.len() - usize::from(has_rest);
                    let wrong = if has_rest { bound > *n } else { bound != *n };
                    if wrong {
                        return Err(TypeError::OtherWithCodeSpanned {
                            code: verum_common::Text::from("E400"),
                            msg: verum_common::Text::from(format!(
                                "this pattern binds {bound} element(s), but the type is \
                                 `[_; {n}]`\n         help: write {n} binding(s), or use \
                                 `..` to match the rest"
                            )),
                            span: pattern.span,
                        });
                    }
                }
                // If matching through reference, bind with reference to element type
                let bind_ty = if is_reference {
                    Type::reference(false, element.clone())
                } else {
                    element.clone()
                };
                for pat in patterns {
                    self.bind_pattern(pat, &bind_ty)?;
                }
                Ok(())
            }

            PatternKind::Slice {
                before,
                rest,
                after,
            } => {
                // Slice pattern: [a, .., b] or [a, rest @ .., b]
                // Slice patterns: "[first, .., last]" matches variable-length with ".." capturing the middle elements
                // When matching through a reference (&[T]), bindings get reference type (&T)
                let is_reference = matches!(
                    &scheme.ty,
                    Type::Reference { .. }
                        | Type::CheckedReference { .. }
                        | Type::UnsafeReference { .. }
                );
                // Auto-deref: if matching &[T] or &&[T] with slice pattern, use inner type
                let effective_ty = self.unwrap_references(&scheme.ty);

                // A SLICE PATTERN IS A LOWER BOUND, and it can still be
                // too long. `[a, b, c, d, ..]` against `[Int; 3]` binds
                // four whatever the rest absorbs — measured before this
                // check, it compiled and died at run time with "Index
                // out of bounds".
                //
                // The sibling check on `PatternKind::Array` (T1125) did
                // not see this case at all: `..` makes the parser emit
                // `Slice`, not `Array`, so the two forms take two arms.
                // Recorded as unreached in that commit rather than
                // guessed at; this is where it lives.
                if let Type::Array { size: Some(crate::ty::ArrayLength::Known(n)), .. } = &effective_ty {
                    let bound = before.len() + after.len();
                    if bound > *n {
                        return Err(TypeError::OtherWithCodeSpanned {
                            code: verum_common::Text::from("E400"),
                            msg: verum_common::Text::from(format!(
                                "this pattern binds at least {bound} element(s), but the \
                                 type is `[_; {n}]`\n         help: a `..` matches the \
                                 rest, so it cannot make room for more than {n}"
                            )),
                            span: pattern.span,
                        });
                    }
                }
                // Handle Array, Slice, and collection types ([...] syntax works on all)
                let is_array_or_slice =
                    matches!(&effective_ty, Type::Array { .. } | Type::Slice { .. });
                let element: Type = if let Some(elem) = self.element_type_of(&effective_ty) {
                    elem
                } else {
                    return Err(TypeError::Other(verum_common::Text::from(format!(
                        "Expected array type for slice pattern, found {}",
                        scheme.ty
                    ))));
                };

                // If matching through reference, bind with reference to element type
                let bind_ty = if is_reference {
                    Type::reference(false, element.clone())
                } else {
                    element.clone()
                };

                // Bind 'before' patterns
                for pat in before {
                    self.bind_pattern(pat, &bind_ty)?;
                }

                // Bind rest pattern if present (binds to remaining sequence of same type)
                if let Some(rest_pat) = rest {
                    // Rest of an array/slice is [T]; rest of a collection is the same collection type
                    let base_rest_ty = if is_array_or_slice {
                        Type::array(element.clone(), None)
                    } else {
                        effective_ty.clone()
                    };
                    let rest_ty = if is_reference {
                        Type::reference(false, base_rest_ty)
                    } else {
                        base_rest_ty
                    };
                    self.bind_pattern(rest_pat, &rest_ty)?;
                }

                // Bind 'after' patterns
                for pat in after {
                    self.bind_pattern(pat, &bind_ty)?;
                }

                Ok(())
            }

            PatternKind::Reference { mutable, inner } => {
                // An explicit dereference removes the wrapper for binding. It
                // cannot give a nested ref mut more authority than this loan.
                if !*mutable && scheme.ty.reference_parts().is_some_and(|(_, writable, _)| !writable)
                    && tuple_pattern_borrows_mutably(inner)
                {
                    return Err(TypeError::OtherWithCodeSpanned {
                        code: "E310".into(), span: pattern.span,
                        msg: "cannot borrow a field through a shared reference as mutable".into(),
                    });
                }
                // Reference pattern: &x or &mut x
                // Reference patterns: matching "&x" auto-dereferences the reference, binding x to the inner value
                if let Type::Reference {
                    inner: ref_inner,
                    mutable: ref_mut,
                } = &scheme.ty
                {
                    // Check mutability compatibility
                    if *mutable && !ref_mut {
                        return Err(TypeError::Other(verum_common::Text::from(
                            "Cannot match &mut pattern against shared reference",
                        )));
                    }
                    // Bind inner pattern to dereferenced type
                    self.bind_pattern(inner, ref_inner)?;
                    Ok(())
                } else if let Type::CheckedReference {
                    inner: ref_inner,
                    mutable: ref_mut,
                } = &scheme.ty
                {
                    if *mutable && !ref_mut {
                        return Err(TypeError::Other(verum_common::Text::from(
                            "Cannot match &mut pattern against shared checked reference",
                        )));
                    }
                    self.bind_pattern(inner, ref_inner)?;
                    Ok(())
                } else if let Type::UnsafeReference {
                    inner: ref_inner,
                    mutable: ref_mut,
                } = &scheme.ty
                {
                    if *mutable && !ref_mut {
                        return Err(TypeError::Other(verum_common::Text::from(
                            "Cannot match &mut pattern against shared unsafe reference",
                        )));
                    }
                    self.bind_pattern(inner, ref_inner)?;
                    Ok(())
                } else if matches!(
                    &scheme.ty,
                    Type::Var(_) | Type::Unknown | Type::Placeholder { .. }
                ) {
                    // For unknown/inferred types, bind the inner pattern to a fresh var
                    let fresh = TypeScheme::mono(Type::Var(TypeVar::fresh()));
                    self.bind_pattern_scheme(inner, fresh)?;
                    Ok(())
                } else {
                    // For concrete non-reference types, allow as gradual typing
                    // (the type may be wrapped in a reference at runtime)
                    self.bind_pattern_scheme(inner, scheme.clone())?;
                    Ok(())
                }
            }

            PatternKind::Paren(inner) => {
                // Parenthesized pattern - just unwrap and process inner
                self.bind_place_pattern(inner, scheme, projected)
            }

            #[allow(deprecated)]
            PatternKind::View { pattern, .. } => {
                // View patterns: bind the inner pattern
                self.bind_place_pattern(pattern, scheme, projected)
            }

            PatternKind::Active {
                name,
                params,
                bindings,
            } => {
                // Active patterns (F#-style) - user-defined pattern matchers
                // Type system improvements: refinement evidence tracking, flow-sensitive propagation, prototype mode — Section 11 - Pattern Matching Enhancements
                //

                // Active patterns are functions that take a value and return:
                // - Bool for total patterns (test-only, no binding)
                // - Maybe<T> for partial patterns (extract and bind on match)
                //

                // Example:
                //  pattern Even(n: Int) -> Bool = n % 2 == 0;
                //  match x { Even() => "even", _ => "odd" }
                //

                //  pattern ParseInt(s: Text) -> Maybe<Int> = s.parse_int();
                //  match s { ParseInt(n) => use(n), _ => error() }
                //

                // Type checking strategy:
                // 1. Pattern parameters are expressions that must be type-checked
                // 2. For partial patterns, bindings must be type-checked against
                //  the inner type of Maybe<T>
                // 3. Full pattern definition lookup is deferred until pattern definitions
                //  are properly tracked in the type environment
                //

                // Type-check parameter expressions
                for arg in params.iter() {
                    let _ = self.synth_expr(arg)?;
                }

                // Look up the pattern declaration to get its return type
                let pattern_name_text: Text = name.name.clone();

                if let Some((_param_tys, return_ty)) =
                    self.pattern_declarations.get(&pattern_name_text).cloned()
                {
                    // Bind the bindings against the pattern's return type
                    let return_scheme = TypeScheme::mono(return_ty);
                    for binding in bindings.iter() {
                        self.bind_pattern_scheme(binding, return_scheme.clone())?;
                    }
                } else {
                    // Pattern not found — fall back to binding variables as Unknown
                    for binding in bindings.iter() {
                        self.bind_active_pattern_variables(binding)?;
                    }
                }

                Ok(())
            }

            PatternKind::And(patterns) => {
                // And patterns: all sub-patterns must match the same value
                // Each pattern can bind different variables
                for pat in patterns.iter() {
                    self.bind_pattern_scheme(pat, scheme.clone())?;
                }
                Ok(())
            }

            PatternKind::TypeTest { binding, test_type } => {
                // TypeTest pattern: `x is Type` or `x is VariantName` - type test with narrowing
                // Type test patterns: "x is Type" narrows the type of x in the true branch (flow-sensitive typing)
                //

                // The binding variable gets the narrowed type in the match arm:
                //  - For protocol/standalone types: `x is Showable`, `x is Int`
                //  - For sum-type variants: `x is Dog`, `c is Circle`
                //

                // Example:
                //  match value { x is Int => x + 1, x is Text => x.len() }
                //  match animal { x is Dog => "woof", x is Cat => "meow" }

                // Convert AST type to internal type representation.
                // Fallback: if the name is not a standalone type, check if it is a variant
                // constructor of the scrutinee's sum type.
                //

                // CRITICAL: When the scrutinee is a variant type, variant tag names take
                // priority over standalone type names. This handles cases like:
                //  type Message is | Text { content: Text, sender: Text } | ...
                //  match m { t is Text => t.sender } // "Text" is the variant, not the primitive
                let variant_name_str = match &test_type.kind {
                    verum_ast::ty::TypeKind::Path(path) if path.segments.len() == 1 => {
                        if let verum_ast::ty::PathSegment::Name(ident) = &path.segments[0] {
                            Some(ident.name.as_str().to_string())
                        } else {
                            None
                        }
                    }
                    // Also handle built-in type keywords that might shadow variant names
                    verum_ast::ty::TypeKind::Text => Some("Text".to_string()),
                    verum_ast::ty::TypeKind::Int => Some("Int".to_string()),
                    verum_ast::ty::TypeKind::Float => Some("Float".to_string()),
                    verum_ast::ty::TypeKind::Bool => Some("Bool".to_string()),
                    verum_ast::ty::TypeKind::Char => Some("Char".to_string()),
                    verum_ast::ty::TypeKind::Unit => Some("Unit".to_string()),
                    _ => None,
                };

                // Try variant resolution first if scrutinee is a variant type
                let variant_resolved = if let Some(ref name) = variant_name_str {
                    let expanded = self.expand_generic_to_variant(pattern_referent(&scheme.ty))?;
                    if let Type::Variant(variants) = expanded {
                        variants
                            .get(name.as_str())
                            .map(|payload_ty| match payload_ty {
                                Type::Unit => scheme.ty.clone(),
                                ty => ty.clone(),
                            })
                    } else {
                        None
                    }
                } else {
                    None
                };

                let narrowed_type = if let Some(variant_ty) = variant_resolved {
                    // Variant tag matched - use the payload type
                    variant_ty
                } else {
                    // No variant match - try resolving as a standalone type
                    self.ast_to_type(test_type)?
                };

                // Bind the variable name to the narrowed type in scope
                self.ctx.env.insert(
                    binding.name.as_str(),
                    TypeScheme::mono(narrowed_type.clone()),
                );

                // Register in affine tracker for move semantics
                let contains_affine = self.type_contains_affine(&narrowed_type);
                if contains_affine {
                    self.affine_tracker.bind_container(
                        binding.name.as_str(),
                        narrowed_type,
                        pattern.span,
                    );
                } else {
                    self.affine_tracker
                        .bind(binding.name.as_str(), narrowed_type, pattern.span);
                }

                Ok(())
            }

            PatternKind::Stream {
                head_patterns,
                rest,
            } => {
                // Stream pattern: stream[first, second, ...rest]
                // Type system improvements: refinement evidence tracking, flow-sensitive propagation, prototype mode — Section 18.3 - Stream Pattern Matching
                //

                // Stream patterns consume elements from an iterator and optionally bind
                // the remaining iterator to a variable. The scrutinee must implement Iterator.
                //

                // Type checking strategy:
                // 1. The scrutinee type should be an iterator producing items of type T
                // 2. Each head_pattern binds to T
                // 3. The rest binding (if present) gets the remaining iterator type

                // For now, infer element type from context or use fresh type variable
                // Full iterator protocol resolution would require looking up Iterator::Item
                let elem_ty = Type::Var(TypeVar::fresh());

                // Bind each head pattern to the element type
                for pat in head_patterns.iter() {
                    self.bind_pattern(pat, &elem_ty)?;
                }

                // If there's a rest binding, bind it to the iterator type (same as scrutinee)
                if let verum_common::Maybe::Some(rest_ident) = rest {
                    self.ctx
                        .env
                        .insert(rest_ident.name.as_str(), scheme.clone());
                    // Register in affine tracker
                    self.affine_tracker.bind(
                        rest_ident.name.as_str(),
                        scheme.ty.clone(),
                        pattern.span,
                    );
                }

                Ok(())
            }

            PatternKind::Guard { pattern, .. } => {
                // Guard pattern: (pattern if expr)
                // Spec: Rust RFC 3637 - Guard Patterns
                //

                // The guard is an expression that must evaluate to bool at runtime.
                // For type binding purposes, we only need to bind the inner pattern.
                // The guard expression is type-checked separately in match arm processing.
                self.bind_place_pattern(pattern, scheme, projected)
            }

            PatternKind::Cons { head, tail } => {
                // Cons pattern: head :: tail
                // The type should be a variant type with Cons(T, Tail) structure.
                // Bind head to the element type and tail to the stream/list type.
                // For now, bind both with fresh type variables.
                let elem_ty = Type::Var(crate::ty::TypeVar::fresh());
                let head_scheme = TypeScheme {
                    ty: elem_ty,
                    ..scheme.clone()
                };
                self.bind_pattern_scheme(head, head_scheme)?;
                // Tail has the same type as the overall stream
                self.bind_pattern_scheme(tail, scheme)
            }
        }
    }

    /// Collect all variable bindings from a pattern (used for OR pattern validation).
    /// Or patterns: "A | B" must bind identical variable names with compatible types in both arms
    /// Returns a list of (variable_name, type) pairs.
    pub(crate) fn collect_pattern_bindings(
        &mut self,
        pattern: &Pattern,
        ty: &Type,
    ) -> Result<List<(Text, Type)>> {
        self.collect_place_bindings(pattern, ty, false)
    }

    fn collect_field_bindings(
        &mut self, pattern: &Pattern, scrutinee: &Type, field: &Type,
    ) -> Result<List<(Text, Type)>> {
        self.collect_place_bindings(
            pattern,
            &pattern_field_type(scrutinee, field),
            pattern_storage(scrutinee).reference_parts().is_some(),
        )
    }

    fn collect_place_bindings(&mut self, pattern: &Pattern, ty: &Type, projected: bool) -> Result<List<(Text, Type)>> {
        use verum_ast::pattern::PatternKind;

        let subject = self.pattern_subject(pattern, ty)?;
        let ty = subject.as_ref().unwrap_or(ty);

        match &pattern.kind {
            PatternKind::Wildcard => Ok(List::new()),

            PatternKind::Ident {
                name, subpattern, by_ref, mutable,
            } => {
                // Check if this identifier is actually a variant constructor (unit variant)
                // when the type context is a variant type
                if let Type::Variant(variants) = ty {
                    let ident_name: Text = name.name.clone();
                    // If the identifier matches a variant constructor, it's not a variable binding
                    if variants.contains_key(&ident_name) {
                        // Unit variant constructor (like Completed in Status type)
                        // This binds NO variables
                        return Ok(List::new());
                    }
                }

                // Normal variable binding
                let binding_ty = pattern_binding_type(ty, *by_ref, *mutable, projected, pattern.span)?;
                let mut bindings = List::from_iter([(name.name.clone(), binding_ty)]);
                if let Some(sub) = subpattern {
                    let sub_bindings = self.collect_place_bindings(sub, ty, projected)?;
                    bindings.extend(sub_bindings);
                }
                Ok(bindings)
            }

            PatternKind::Literal(_) => {
                // Literals don't bind variables
                Ok(List::new())
            }

            PatternKind::Tuple(patterns) => {
                let mut bindings = List::new();
                for (part, field, _) in self.tuple_pattern_fields(ty, patterns, pattern.span)? {
                    bindings.extend(self.collect_field_bindings(part, ty, &field)?);
                }
                Ok(bindings)
            }

            PatternKind::Variant { path, data } => {
                // A named constant or nullary constructor introduces no
                // bindings. bind_pattern validates its declaration and type;
                // this pass only needs payload types for actual binders.
                if data.is_none() {
                    return Ok(List::new());
                }
                // Variant pattern
                // Extract only the variant tag (last segment) from the path
                let tag = if path.segments.len() == 1 {
                    if let verum_ast::ty::PathSegment::Name(id) = &path.segments[0] {
                        verum_common::Text::from(id.name.as_str())
                    } else {
                        self.path_to_string(path)
                    }
                } else {
                    // Multi-segment path like Color.Red - take only the last segment
                    if let Some(verum_ast::ty::PathSegment::Name(id)) = path.segments.last() {
                        verum_common::Text::from(id.name.as_str())
                    } else {
                        self.path_to_string(path)
                    }
                };

                let expanded_ty = self.expand_generic_to_variant(pattern_referent(ty))?;

                if let Type::Variant(variants) = &expanded_ty {
                    if let Some(payload_ty) = variants.get(&tag) {
                        if let Some(variant_data) = data {
                            // Extract patterns from variant data
                            use verum_ast::pattern::VariantPatternData;
                            match variant_data {
                                VariantPatternData::Tuple(patterns) => {
                                    let fields = variant_tuple_fields(self, ty, &tag, patterns, payload_ty, pattern.span)?;
                                    let mut all_bindings = List::new();
                                    for (pat, field) in patterns.iter().zip(fields) {
                                        all_bindings.extend(self.collect_field_bindings(pat, ty, field)?);
                                    }
                                    Ok(all_bindings)
                                }
                                VariantPatternData::Record { fields, .. } => {
                                    // Record-style variant: Error { code, message }
                                    let mut all_bindings = List::new();

                                    // Payload must be a record type
                                    if let Type::Record(field_types) = payload_ty {
                                        for field_pat in fields {
                                            let field_name = field_pat.name.name.as_str();

                                            if let Some(field_ty) = field_types.get(field_name) {
                                                // If pattern is provided, collect from it; otherwise bind field name
                                                if let Some(ref pat) = field_pat.pattern {
                                                    let mut bindings = self
                                                        .collect_field_bindings(pat, ty, field_ty)?;
                                                    all_bindings.append(&mut bindings);
                                                } else {
                                                    // Shorthand: { code, message } means { code: code, message: message }
                                                    all_bindings.push((
                                                        field_name.into(),
                                                        pattern_field_type(ty, field_ty),
                                                    ));
                                                }
                                            }
                                        }
                                    }

                                    Ok(all_bindings)
                                }
                            }
                        } else {
                            Ok(List::new())
                        }
                    } else {
                        Err(TypeError::Other(verum_common::Text::from(format!(
                            "unknown variant constructor '{}' in type {}",
                            tag, expanded_ty
                        ))))
                    }
                } else if matches!(&expanded_ty, Type::Unknown | Type::Var(_)) {
                    // For Unknown/unresolved types, allow variant pattern with fresh bindings
                    Ok(List::new())
                } else {
                    Err(TypeError::OtherWithCodeSpanned {
                        code: "E400".into(),
                        msg: format!("variant pattern requires variant type, found {expanded_ty} (expanded from {ty})").into(),
                        span: pattern.span,
                    })
                }
            }

            PatternKind::Or(patterns) => {
                // For nested OR patterns, just use the first alternative's bindings
                // (they should all be the same, which will be checked recursively)
                if let Some(first) = patterns.first() {
                    self.collect_place_bindings(first, ty, projected)
                } else {
                    Ok(List::new())
                }
            }

            PatternKind::Range { .. } => {
                // Range patterns don't bind variables
                Ok(List::new())
            }

            PatternKind::Rest => {
                // Rest pattern (..) - doesn't bind variables directly
                Ok(List::new())
            }

            PatternKind::Array(patterns) => {
                // Array pattern: collect bindings from each element pattern
                if let Type::Array { element, .. } = ty {
                    let mut all_bindings = List::new();
                    for pat in patterns {
                        let mut bindings = self.collect_pattern_bindings(pat, element)?;
                        all_bindings.append(&mut bindings);
                    }
                    Ok(all_bindings)
                } else {
                    Ok(List::new())
                }
            }

            PatternKind::Slice {
                before,
                rest,
                after,
            } => {
                // Slice pattern: collect bindings from before, rest, and after patterns
                if let Type::Array { element, .. } = ty {
                    let mut all_bindings = List::new();

                    // Collect from before patterns
                    for pat in before {
                        let mut bindings = self.collect_pattern_bindings(pat, element)?;
                        all_bindings.append(&mut bindings);
                    }

                    // Collect from rest pattern if present
                    if let Some(rest_pat) = rest {
                        let rest_ty = Type::array(element.as_ref().clone(), None);
                        let mut bindings = self.collect_pattern_bindings(rest_pat, &rest_ty)?;
                        all_bindings.append(&mut bindings);
                    }

                    // Collect from after patterns
                    for pat in after {
                        let mut bindings = self.collect_pattern_bindings(pat, element)?;
                        all_bindings.append(&mut bindings);
                    }

                    Ok(all_bindings)
                } else {
                    Ok(List::new())
                }
            }

            PatternKind::Reference { inner, .. } => {
                // Reference pattern: collect bindings from dereferenced pattern
                let inner_ty = match ty {
                    Type::Reference { inner, .. } => inner.as_ref(),
                    Type::CheckedReference { inner, .. } => inner.as_ref(),
                    Type::UnsafeReference { inner, .. } => inner.as_ref(),
                    _ => return Ok(List::new()),
                };
                self.collect_pattern_bindings(inner, inner_ty)
            }

            PatternKind::Paren(inner) => {
                // Parenthesized pattern: just collect from inner
                self.collect_place_bindings(inner, ty, projected)
            }

            PatternKind::Record { fields, .. } => {
                if self.is_dependent_record(ty) {
                    return Err(TypeError::Other("dependent record patterns require a stable receiver; use named projections".into()));
                }
                // Record pattern: collect bindings from each field pattern
                if let Some(field_types) = self.resolve_to_record_type(pattern_referent(ty)) {
                    let mut all_bindings = List::new();

                    for field_pat in fields {
                        let field_name = field_pat.name.name.as_str();

                        if let Some(field_ty) = field_types.get(field_name) {
                            // If pattern is provided, collect from it; otherwise bind field name
                            if let Some(ref pat) = field_pat.pattern {
                                let mut bindings = self.collect_field_bindings(pat, ty, field_ty)?;
                                all_bindings.append(&mut bindings);
                            } else {
                                // Shorthand: { x, y } means { x: x, y: y }
                                all_bindings
                                    .push((verum_common::Text::from(field_name), pattern_field_type(ty, field_ty)));
                            }
                        }
                    }

                    Ok(all_bindings)
                } else {
                    Ok(List::new())
                }
            }

            #[allow(deprecated)]
            PatternKind::View { pattern, .. } => {
                // View patterns: collect bindings from the inner pattern
                self.collect_pattern_bindings(pattern, ty)
            }

            PatternKind::Active { .. } => {
                // Active patterns don't bind variables directly
                // (the pattern result is matched, not bound)
                Ok(List::new())
            }

            PatternKind::And(patterns) => {
                // And patterns: collect bindings from all sub-patterns
                let mut all_bindings = List::new();
                for pat in patterns.iter() {
                    let mut bindings = self.collect_pattern_bindings(pat, ty)?;
                    all_bindings.append(&mut bindings);
                }
                Ok(all_bindings)
            }

            PatternKind::TypeTest { binding, test_type } => {
                // TypeTest pattern binds the variable to the narrowed type.
                // When the test type is a variant constructor of the scrutinee,
                // use the scrutinee type (consistent with bind_pattern logic).
                // This ensures or-patterns like `x is Dog | x is Cat` have
                // compatible binding types (both get `Animal`, not `Dog`/`Cat`).
                let variant_name_str = match &test_type.kind {
                    verum_ast::ty::TypeKind::Path(path) if path.segments.len() == 1 => {
                        if let verum_ast::ty::PathSegment::Name(ident) = &path.segments[0] {
                            Some(ident.name.as_str().to_string())
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                let narrowed_type = if let Some(ref name) = variant_name_str {
                    let expanded = self.expand_generic_to_variant(ty)?;
                    if let Type::Variant(variants) = expanded {
                        if let Some(payload_ty) = variants.get(name.as_str()) {
                            match payload_ty {
                                Type::Unit => ty.clone(),
                                other => other.clone(),
                            }
                        } else {
                            self.ast_to_type_lenient(test_type)
                        }
                    } else {
                        self.ast_to_type_lenient(test_type)
                    }
                } else {
                    self.ast_to_type_lenient(test_type)
                };
                Ok(List::from_iter([(binding.name.clone(), narrowed_type)]))
            }

            PatternKind::Stream {
                head_patterns,
                rest,
            } => {
                // Stream pattern: collect bindings from head patterns and optional rest binding
                // Type system improvements: refinement evidence tracking, flow-sensitive propagation, prototype mode — Section 18.3 - Stream Pattern Matching
                let mut all_bindings = List::new();

                // Collect bindings from each head pattern
                // Element type is inferred from iterator - use fresh variable for now
                let elem_ty = Type::Var(TypeVar::fresh());
                for pat in head_patterns.iter() {
                    let mut bindings = self.collect_pattern_bindings(pat, &elem_ty)?;
                    all_bindings.append(&mut bindings);
                }

                // If there's a rest binding, add it (binds to iterator type)
                if let verum_common::Maybe::Some(rest_ident) = rest {
                    all_bindings.push((rest_ident.name.clone(), ty.clone()));
                }

                Ok(all_bindings)
            }

            PatternKind::Guard { pattern, .. } => {
                // Guard pattern: (pattern if expr)
                // Spec: Rust RFC 3637 - Guard Patterns
                //

                // Collect bindings from the inner pattern only.
                // The guard expression doesn't introduce new bindings.
                self.collect_place_bindings(pattern, ty, projected)
            }

            PatternKind::Cons { head, tail } => {
                // Cons pattern: head :: tail
                let elem_ty = Type::Var(crate::ty::TypeVar::fresh());
                let mut bindings = self.collect_pattern_bindings(head, &elem_ty)?;
                bindings.extend(self.collect_pattern_bindings(tail, ty)?);
                Ok(bindings)
            }
        }
    }

    /// Inspect structural patterns without transferring their subject. The
    /// established binding types decide which payloads require ownership;
    /// computed patterns retain the ordinary consuming contract.
    pub(super) fn match_pattern_use(
        &self, pattern: &Pattern, bindings: &[(Text, Type)],
    ) -> (bool, List<PatternBorrow>) {
        use verum_ast::pattern::{PatternKind as P, VariantPatternData as V};
        let mut pending = List::from_iter([(pattern, List::<Text>::new())]);
        let mut consumes = false;
        let mut borrows = List::new();
        let owns = |name: &Text| {
            let Some((_, ty)) = bindings.iter().find(|(bound, _)| bound == name) else { return true };
            self.type_contains_affine(ty) || !ty.is_monotype()
                || matches!(ty, Type::Unknown | Type::Placeholder { .. })
                || self.conversion_nominal_head(ty).is_some_and(|(key, _)|
                    self.declared_resource_discipline(&key) == verum_common::ResourceDiscipline::Unknown)
        };
        while let Some((pattern, fields)) = pending.pop() {
            match &pattern.kind {
                P::Wildcard | P::Rest | P::Literal(_) | P::Range { .. } => {},
                P::Ident { name, by_ref, mutable, subpattern } => {
                    if *by_ref {
                        if !borrows.iter().any(|binding: &PatternBorrow| binding.name == name.name
                            && binding.mutable == *mutable && binding.fields == fields)
                        {
                            borrows.push(PatternBorrow { name: name.name.clone(), mutable: *mutable, fields: fields.clone() });
                        }
                    } else { consumes |= owns(&name.name); }
                    if let Some(inner) = subpattern.as_deref() { pending.push((inner, fields)); }
                }
                P::Tuple(parts) | P::Variant { data: Some(V::Tuple(parts)), .. } => {
                    for (index, part) in parts.iter().enumerate() {
                        let mut projection = fields.clone();
                        projection.push(index.to_string().into());
                        pending.push((part, projection));
                    }
                }
                P::Array(parts) => {
                    for (index, part) in parts.iter().enumerate() {
                        let mut projection = fields.clone();
                        projection.push(format!("[{index}]").into());
                        pending.push((part, projection));
                    }
                }
                P::Or(parts) | P::And(parts) => pending.extend(parts.iter().map(|part| (part, fields.clone()))),
                P::Paren(inner) | P::Reference { inner, .. } => pending.push((inner, fields)),
                P::Record { fields: members, .. } | P::Variant { data: Some(V::Record { fields: members, .. }), .. } => {
                    for field in members {
                        if let Some(pattern) = &field.pattern {
                            let mut projection = fields.clone();
                            projection.push(field.name.name.clone());
                            pending.push((pattern, projection));
                        } else { consumes |= owns(&field.name.name); }
                    }
                }
                P::Variant { data: None, .. } => {},
                P::Slice { before, rest, after } => {
                    // Without a fixed length, a suffix/rest binding may alias
                    // the same element; retain the enclosing storage.
                    pending.extend(before.iter().chain(rest.as_deref()).chain(after.iter())
                        .map(|part| (part, fields.clone())));
                }
                // These patterns invoke computations or establish a narrowed
                // carrier. Their independent contracts still govern transfer.
                _ => consumes = true,
            }
        }
        (consumes, borrows)
    }

    /// Check if a pattern contains complex forms that the exhaustiveness checker
    /// cannot reliably analyze (TypeTest patterns, nested arrays, view patterns, etc.)
    pub(crate) fn pattern_has_complex_forms(pattern: &verum_ast::pattern::Pattern) -> bool {
        use verum_ast::pattern::PatternKind;
        match &pattern.kind {
            PatternKind::TypeTest { .. } => true,
            PatternKind::And(pats) => pats.iter().any(Self::pattern_has_complex_forms),
            PatternKind::Or(pats) => pats.iter().any(Self::pattern_has_complex_forms),
            PatternKind::Variant { data, .. } => {
                if let verum_common::Maybe::Some(data) = data {
                    match data {
                        verum_ast::pattern::VariantPatternData::Tuple(pats) => {
                            pats.iter().any(Self::pattern_has_complex_forms)
                        }
                        verum_ast::pattern::VariantPatternData::Record { fields, .. } => {
                            fields.iter().any(|f| {
                                f.pattern
                                    .as_ref()
                                    .is_some_and(Self::pattern_has_complex_forms)
                            })
                        }
                    }
                } else {
                    false
                }
            }
            PatternKind::Array(_) | PatternKind::Slice { .. } => true,
            PatternKind::Tuple(pats) => pats.iter().any(Self::pattern_has_complex_forms),
            PatternKind::Record { .. } => true, // Nested records confuse exhaustiveness checker
            PatternKind::View { .. } => true,
            PatternKind::Paren(inner) => Self::pattern_has_complex_forms(inner),
            PatternKind::Reference { inner, .. } => Self::pattern_has_complex_forms(inner),
            _ => false,
        }
    }

    /// Bind patterns in a tuple-style variant payload.
    ///
    /// Examples:
    /// - `Some(x)` where Some has payload type T
    /// - `Ok(value, error)` where Ok has payload type (T, E)
    /// - `Point(x, y, z)` where Point has payload type (Int, Int, Int)
    pub(crate) fn bind_variant_tuple_payload(
        &mut self,
        tag: &str,
        patterns: &[Pattern],
        payload_ty: &Type,
        span: Span,
        scrutinee: &Type,
    ) -> Result<()> {
        self.check_variant_construction_visibility(scrutinee, tag, span)?;
        let fields = variant_tuple_fields(self, scrutinee, tag, patterns, payload_ty, span)?;
        for (pattern, field) in patterns.iter().zip(fields) {
            self.bind_projected_field(pattern, scrutinee, field)?;
        }
        Ok(())
    }

    /// Bind patterns in a record-style variant payload.
    ///
    /// Examples:
    /// - `Error { code, message }` where Error has payload { code: Int, message: Text }
    /// - `Person { name, age, .. }` with rest pattern ignoring extra fields
    ///
    /// Record-style variant patterns: matching "Node { left, right }" to destructure named-field variants
    pub(crate) fn bind_variant_record_payload(
        &mut self,
        tag: &str,
        field_patterns: &[verum_ast::pattern::FieldPattern],
        allow_rest: bool,
        payload_ty: &Type,
        span: Span,
        scrutinee: &Type,
    ) -> Result<()> {
        for field in field_patterns {
            self.check_variant_field_visibility(scrutinee, tag, field.name.name.as_str(), field.span)?;
        }
        // Payload must be a record type.
        // Handle both direct Type::Record AND Type::Named that resolves to a record.
        let resolved_payload = match payload_ty {
            Type::Record(_) => payload_ty.clone(),
            Type::Named { path, .. } => {
                // Try to resolve the named type to see if it's a record
                let type_name = path
                    .segments
                    .last()
                    .map(|seg| match seg {
                        verum_ast::ty::PathSegment::Name(id) => id.name.as_str(),
                        _ => "",
                    })
                    .unwrap_or("");
                if let Option::Some(def_ty) = self.ctx.lookup_type(type_name) {
                    def_ty.clone()
                } else {
                    payload_ty.clone()
                }
            }
            _ => payload_ty.clone(),
        };
        // SIDE-CHANNEL UPGRADE (T0148/T0701 retry leg): metadata ctor
        // registration flattens record payloads POSITIONALLY into
        // `with_args` (Linear{delay_ms: Int} → payload `Int`,
        // Exponential{…} → a tuple) but ALSO registers the true field
        // map as `__struct_fields_<Variant>` (env.rs Record arm) —
        // consult it before rejecting, so record-style patterns on
        // archive-loaded record-payload variants resolve their fields
        // exactly like source-declared ones.
        let resolved_payload = match &resolved_payload {
            Type::Record(_) => resolved_payload,
            _ => {
                // Candidate keys: PARENT-QUALIFIED spellings first (the
                // bare key collides across types — two stdlib `Linear`
                // variants left RetryBackoff's pattern resolving a
                // stranger's field set), then the bare key. Among
                // candidates, prefer the record that actually carries
                // the pattern's field names — the pattern itself is the
                // collision-free disambiguator.
                let mut candidates: Vec<Type> = Vec::new();
                if let Some(parents) = self
                    .variant_constructor_parents
                    .get(&verum_common::Text::from(tag))
                {
                    for parent in parents.iter() {
                        let leaf = parent
                            .as_str()
                            .rsplit('.')
                            .next()
                            .unwrap_or(parent.as_str());
                        if let Some(Type::Record(m)) = self
                            .ctx
                            .lookup_type(format!("__struct_fields_{}.{}", leaf, tag).as_str())
                        {
                            candidates.push(Type::Record(m.clone()));
                        }
                    }
                }
                if let Some(Type::Record(m)) = self
                    .ctx
                    .lookup_type(format!("__struct_fields_{}", tag).as_str())
                {
                    candidates.push(Type::Record(m.clone()));
                }
                let wanted: Vec<&str> =
                    field_patterns.iter().map(|f| f.name.name.as_str()).collect();
                let best = candidates
                    .iter()
                    .find(|c| match c {
                        Type::Record(m) => {
                            wanted.iter().all(|w| m.contains_key(&verum_common::Text::from(*w)))
                        }
                        _ => false,
                    })
                    .or_else(|| candidates.first());
                match best {
                    Some(rec) => rec.clone(),
                    None => resolved_payload,
                }
            }
        };
        if let Type::Record(field_types) = &resolved_payload {
            // Track which fields have been matched
            let mut matched_fields = indexmap::IndexSet::new();

            // Check each field pattern
            for field_pat in field_patterns {
                let field_name = field_pat.name.name.as_str();

                // Look up the field type in the payload
                match field_types.get(field_name) {
                    Some(field_ty) => {
                        matched_fields.insert(field_name);

                        // When matching through a reference, bind field as reference
                        // e.g., match &tree { Tree.Node { value, ... } => ... }
                        // value should be &Int, not Int

                        // Bind the pattern (or use shorthand)
                        if let Some(ref pat) = field_pat.pattern {
                            // Explicit pattern: { code: c, message: msg }
                            self.bind_projected_field(pat, scrutinee, field_ty)?;
                        } else {
                            // Shorthand: { code, message } means { code: code, message: message }
                            self.ctx
                                .env
                                .insert(field_name.to_text(), TypeScheme::mono(pattern_field_type(scrutinee, field_ty)));
                        }
                    }
                    None => {
                        // Field not found in payload type
                        let available: List<_> = field_types.keys().map(|s| s.as_str()).collect();
                        return Err(TypeError::Other(verum_common::Text::from(format!(
                            "field '{}' not found in type '{}' payload at {}. Available fields: [{}]",
                            field_name,
                            tag,
                            field_pat.span,
                            available.join(", ")
                        ))));
                    }
                }
            }

            // Check if all required fields are matched (unless rest pattern is used)
            if !allow_rest {
                for (field_name, _) in field_types.iter() {
                    if !matched_fields.contains(field_name.as_str()) {
                        return Err(TypeError::Other(verum_common::Text::from(format!(
                            "Missing field '{}' in pattern for variant '{}' at {}. Use '..' to ignore extra fields.",
                            field_name, tag, span
                        ))));
                    }
                }
            }

            Ok(())
        } else {
            // Payload is not a record - cannot use record-style pattern
            Err(TypeError::Other(verum_common::Text::from(format!(
                "Variant '{}' has payload type {}, which is not a record. Cannot use record-style pattern at {}",
                tag,
                payload_ty,
                span_to_line_col(span)
            ))))
        }
    }

    /// Register an active pattern declaration in the type environment.
    /// This stores the pattern's parameter types and return type so that
    /// active pattern invocations in match arms can be type-checked.
    /// Spec: grammar/verum.ebnf line 1817 - pattern_def
    pub(crate) fn register_pattern_declaration(
        &mut self,
        pattern_decl: &verum_ast::decl::PatternDecl,
    ) -> Result<()> {
        let name: Text = pattern_decl.name.name.clone();

        // Register generic type parameters into scope before converting types
        // This is critical for patterns like `pattern First<T>(list: List<T>) -> Maybe<T>`
        let mut type_param_vars: List<TypeVar> = List::new();
        for generic_param in &pattern_decl.generics {
            use verum_ast::ty::GenericParamKind;
            match &generic_param.kind {
                GenericParamKind::Type {
                    name: param_name, ..
                } => {
                    let fresh_var = TypeVar::fresh();
                    let type_var = Type::Var(fresh_var);
                    let name_text: Text = param_name.name.clone();
                    self.ctx.define_type(name_text, type_var);
                    type_param_vars.push(fresh_var);
                }
                _ => {}
            }
        }

        // Convert parameter types
        let mut param_types = List::new();
        for param in pattern_decl.params.iter() {
            if let verum_ast::decl::FunctionParamKind::Regular { ty, .. } = &param.kind {
                let param_ty = self.ast_to_type(ty)?;
                param_types.push(param_ty);
            }
        }

        // Convert return type
        let return_ty = self.ast_to_type(&pattern_decl.return_type)?;

        // Store in pattern declarations map
        self.pattern_declarations
            .insert(name.clone(), (param_types.clone(), return_ty.clone()));

        // Also register the pattern as a function in the type environment
        // so it can be called like a regular function if needed
        let func_ty = Type::Function {
            property_requirement: crate::computational_properties::PropertyRequirement::Unrestricted,
            params: param_types,
            return_type: Box::new(return_ty),
            contexts: None,
            type_params: List::new(),
            properties: None,
        };

        self.ctx.env.insert(name.as_str(), TypeScheme::poly(type_param_vars, func_ty));

        Ok(())
    }

    /// Check if a pattern binds a variable name
    pub(crate) fn pattern_binds_var(
        &self,
        pattern: &verum_ast::pattern::Pattern,
        var_name: &Text,
    ) -> bool {
        use verum_ast::pattern::PatternKind;

        match &pattern.kind {
            PatternKind::Ident { name, .. } => name.name.as_str() == var_name.as_str(),
            PatternKind::Tuple(patterns) => {
                patterns.iter().any(|p| self.pattern_binds_var(p, var_name))
            }
            PatternKind::Variant {
                data: Some(data), ..
            } => {
                use verum_ast::pattern::VariantPatternData;
                match data {
                    VariantPatternData::Tuple(patterns) => {
                        patterns.iter().any(|p| self.pattern_binds_var(p, var_name))
                    }
                    VariantPatternData::Record { fields, .. } => {
                        for field in fields {
                            if let Some(ref pat) = field.pattern {
                                if self.pattern_binds_var(pat, var_name) {
                                    return true;
                                }
                            } else if field.name.name.as_str() == var_name.as_str() {
                                return true;
                            }
                        }
                        false
                    }
                }
            }
            PatternKind::Record { fields, .. } => {
                for field in fields {
                    if let Some(ref pat) = field.pattern {
                        if self.pattern_binds_var(pat, var_name) {
                            return true;
                        }
                    } else if field.name.name.as_str() == var_name.as_str() {
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }

    /// Collect all bindings introduced by a pattern (for capture analysis)
    pub(crate) fn collect_capture_pattern_bindings(
        &self,
        pattern: &verum_ast::pattern::Pattern,
        bindings: &mut std::collections::HashSet<Text>,
    ) {
        use verum_ast::pattern::PatternKind;

        match &pattern.kind {
            PatternKind::Ident { name, .. } => {
                bindings.insert(verum_common::Text::from(name.name.as_str()));
            }
            PatternKind::Tuple(patterns) => {
                for p in patterns {
                    self.collect_capture_pattern_bindings(p, bindings);
                }
            }
            PatternKind::Array(patterns) => {
                for p in patterns {
                    self.collect_capture_pattern_bindings(p, bindings);
                }
            }
            PatternKind::Slice {
                before,
                rest,
                after,
            } => {
                for p in before {
                    self.collect_capture_pattern_bindings(p, bindings);
                }
                if let verum_common::Maybe::Some(r) = rest {
                    self.collect_capture_pattern_bindings(r, bindings);
                }
                for p in after {
                    self.collect_capture_pattern_bindings(p, bindings);
                }
            }
            PatternKind::Variant { data, .. } => {
                if let verum_common::Maybe::Some(data) = data {
                    use verum_ast::pattern::VariantPatternData;
                    match data {
                        VariantPatternData::Tuple(patterns) => {
                            for p in patterns {
                                self.collect_capture_pattern_bindings(p, bindings);
                            }
                        }
                        VariantPatternData::Record { fields, .. } => {
                            for field in fields {
                                if let Some(ref pat) = field.pattern {
                                    self.collect_capture_pattern_bindings(pat, bindings);
                                } else {
                                    bindings
                                        .insert(verum_common::Text::from(field.name.name.as_str()));
                                }
                            }
                        }
                    }
                }
            }
            PatternKind::Record { fields, .. } => {
                for field in fields {
                    if let Some(ref pat) = field.pattern {
                        self.collect_capture_pattern_bindings(pat, bindings);
                    } else {
                        bindings.insert(verum_common::Text::from(field.name.name.as_str()));
                    }
                }
            }
            PatternKind::Or(patterns) => {
                // For or-patterns, all alternatives must bind the same variables
                if let Some(first) = patterns.first() {
                    self.collect_capture_pattern_bindings(first, bindings);
                }
            }
            _ => {}
        }
    }
}
