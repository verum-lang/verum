//! Diagnose fixed scalar signatures at declaration and generic transfers after inference.
//! A signature check supplies no borrow, ownership or
//! value-validity evidence and never converts an unknown layout to a scalar.
use super::{
    TypeChecker,
    callable_properties::{direct_intrinsic_body, forwarded_parameter_index},
};
use crate::{Result, Type, TypeError};
use verum_ast::{FunctionDecl, Span};
use verum_vbc::{TypeId, TypeRef, intrinsics::registry::CodegenStrategy};

impl TypeChecker {
    // A fixed opcode has both widths before contextual inference. Translate
    // the registry signature for either source spelling. Generic bitcasts
    // still need independent witnesses, resolved after checking the call.
    fn fixed_scalar_signature(
        operation: &verum_vbc::intrinsics::registry::Intrinsic,
    ) -> Option<(usize, TypeId, Type, Type)> {
        use verum_vbc::intrinsics::registry::OpcodeType::Scalar;

        fn representation(id: TypeId) -> Option<Type> {
            match id {
                TypeId::F32 => Some(Type::f32_refined(0.0)),
                TypeId::F64 => Some(Type::float()),
                TypeId::U32 => Some(Type::u32_refined(0)),
                TypeId::U64 => Some(Type::uint64()),
                _ => None,
            }
        }

        // Discarded expressions have no result context. Their checked type
        // still determines which cleanup the selected callback must prove.
        if let Some((words, Scalar(TypeId::INT))) = operation.raw_syscall_signature() {
            return Some((words.len(), TypeId::INT, Type::Int, Type::Int));
        }
        let ([Scalar(input)], Scalar(output)) = operation.opcode_signature()? else {
            return None;
        };
        // A fixed-width operand may return a managed Text. Keep it out of
        // numeric representation discovery and bitcast witnesses.
        let source = representation(*input)?;
        let result = if output == TypeId::TEXT { Type::Text } else { representation(output)? };
        Some((1, *input, source, result))
    }

    // Before publishing either the source name or the opcode name, validate
    // the actual types without numeric coercion. A prototype has no body from
    // which the operand or result could later acquire the right width.
    pub(super) fn check_fixed_scalar_declaration(
        &self,
        function: &FunctionDecl,
        params: &[Type],
        result: Option<&Type>,
    ) -> Result<()> {
        let Some(info) = crate::core_pipeline::extract_intrinsic_name(function)
            .and_then(|key| verum_vbc::intrinsics::lookup_intrinsic(&key))
        else {
            return Ok(());
        };
        if Self::fixed_scalar_signature(info.intrinsic).is_none()
            || !self.cfg_evaluator.should_include(&function.attributes)
        {
            return Ok(());
        }

        let scalar = |ty: &Type| {
            self.concrete_scalar(&self.unifier.normalize_aliases(&self.unifier.apply(ty)))
        };
        let operands: verum_common::List<_> = params.iter().map(scalar).collect();
        let output = result.and_then(|ty| {
            let ty = self.unifier.normalize_aliases(&self.unifier.apply(ty));
            if matches!(ty, Type::Text) {
                Some(TypeRef::Concrete(TypeId::TEXT))
            } else {
                self.concrete_scalar(&ty)
            }
        });
        if let Some(reason) = info.intrinsic.opcode_signature_error(
            operands.iter().map(Option::as_ref),
            output.as_ref(),
            |_| None,
        ) {
            let inputs = params
                .iter()
                .map(ToString::to_string)
                .collect::<verum_common::List<_>>()
                .join(", ");
            let output = result.map_or_else(|| "()".into(), ToString::to_string);
            return Err(TypeError::OtherWithCodeSpanned {
                code: "E0444".into(),
                msg: format!(
                    "{reason}, declared {}({inputs}) -> {output}",
                    function.name.name
                )
                .into(),
                span: function.name.span,
            });
        }
        Ok(())
    }

    pub(super) fn fixed_scalar_operation(
        &mut self,
        operation: &verum_vbc::intrinsics::registry::Intrinsic,
        args: &[verum_ast::Expr],
        span: Span,
    ) -> Option<Result<Type>> {
        let (arity, input, source, result) = Self::fixed_scalar_signature(operation)?;
        if args.len() != arity + 1 {
            let actual = args.len().saturating_sub(1);
            let noun = if arity == 1 { "operand" } else { "operands" };
            return Some(Err(TypeError::OtherWithCodeSpanned {
                code: "E0443".into(),
                msg: format!(
                    "operation `{}` requires {arity} {noun} of type `{source}` after the selector, found {actual}",
                    operation.name,
                ).into(),
                span: args.get(arity + 1).map_or(span, |extra| extra.span),
            }));
        }
        Some(
            args[1..]
                .iter()
                .try_for_each(|value| self.check_fixed_operand(value, &source, input))
                .map(|_| result),
        )
    }

    // Ordinary numeric unification permits cross-width coercion. A direct
    // opcode result must retain its declared width until an explicit cast.
    pub(super) fn check_fixed_result(
        &self,
        mut expr: &verum_ast::Expr,
        expected: &Type,
    ) -> Result<()> {
        use verum_ast::ExprKind;
        use verum_vbc::intrinsics::{lookup_intrinsic, registry::OpcodeType::Scalar};

        while let ExprKind::Paren(inner) = &expr.kind {
            expr = inner;
        }
        let ExprKind::MetaFunction { name, args, .. } = &expr.kind else {
            return Ok(());
        };
        let Some(info) = super::callable_properties::intrinsic_operation_name(name.name.as_str(), args)
            .and_then(|key| lookup_intrinsic(&key))
        else {
            return Ok(());
        };
        let output = match info.intrinsic.raw_syscall_signature() {
            Some((_, Scalar(output))) => output,
            _ => match info.intrinsic.opcode_signature() {
                Some(([Scalar(_)], Scalar(output))) => output,
                _ => return Ok(()),
            },
        };
        let expected = self
            .unifier
            .normalize_aliases(&self.unifier.apply(expected));
        if let Some(actual) = self.concrete_scalar(&expected)
            && actual != TypeRef::Concrete(output)
        {
            return Err(TypeError::OtherWithCodeSpanned {
                code: "E0444".into(),
                msg: format!(
                    "operation returns `{}`, expected `{expected}`",
                    output.well_known_name().unwrap_or("scalar")
                )
                .into(),
                span: expr.span,
            });
        }
        Ok(())
    }

    fn check_fixed_operand(
        &mut self,
        value: &verum_ast::Expr,
        expected: &Type,
        id: TypeId,
    ) -> Result<()> {
        use verum_ast::{ExprKind, LiteralKind};

        // A bare numeric literal has no width until checked. An already
        // typed value must keep its representation through the operation.
        if let ExprKind::Literal(lit) = &value.kind {
            match &lit.kind {
                LiteralKind::Int(n)
                    if n.suffix.is_none() && matches!(id, TypeId::U32 | TypeId::U64) =>
                {
                    return self.check_expr(value, expected).map(|_| ());
                }
                LiteralKind::Float(n)
                    if n.suffix.is_none() && matches!(id, TypeId::F32 | TypeId::F64) =>
                {
                    return self.check_expr(value, expected).map(|_| ());
                }
                _ => {}
            }
        }
        let actual = self.synth_expr(value)?.ty;
        let actual = self.unifier.normalize_aliases(&self.unifier.apply(&actual));
        if self.concrete_scalar(&actual) == Some(TypeRef::Concrete(id)) {
            return Ok(());
        }
        Err(TypeError::OtherWithCodeSpanned {
            code: "E0444".into(),
            msg: format!("fixed representation requires `{expected}`, found `{actual}`").into(),
            span: value.span,
        })
    }

    /// The selected declaration supplies the operation identity. Typed
    /// reference overloads and ordinary integer functions keep their own
    /// parameters, even when they share a name with an address operation.
    pub(super) fn integer_address_operation(
        &self,
        span: Span,
        params: &[Type],
        output: &Type,
    ) -> Option<&'static verum_vbc::intrinsics::registry::Intrinsic> {
        if !matches!(output, Type::Int) || !params.iter().all(|ty| matches!(ty, Type::Int)) {
            return None;
        }
        let (_, declaration) = self.type_registry.callable_declaration(span)?;
        if declaration.body.is_none() || !declaration.generics.is_empty()
            || declaration.extern_abi.is_some() || declaration.is_async
        {
            return None;
        }
        let key = crate::core_pipeline::extract_intrinsic_name(declaration)?;
        let operation = verum_vbc::intrinsics::lookup_intrinsic(&key)?.intrinsic;
        (params.len() == usize::from(operation.param_count)).then_some(operation)
    }

    pub(super) fn scalar_transfer_candidate(&self, span: Span) -> bool {
        let Some((_, source)) = self.type_registry.callable_declaration(span) else {
            return false;
        };
        if source.params.len() != 1 || source.is_async || source.extern_abi.is_some() {
            return false;
        }
        if source.body.is_none() {
            // Keep body-free candidates only. Their shape alone proves nothing.
            // Safety qualifiers describe the caller's obligations. Only the
            // paired executable member proves which operation actually runs.
            return source.generics.len() == 2;
        }
        matches!(direct_intrinsic_body(source), Some((op, [value]))
            if matches!(op.strategy, CodegenStrategy::ScalarBitcast)
                && forwarded_parameter_index(source, value) == Some(0))
    }

    pub(super) fn concrete_scalar(&self, ty: &Type) -> Option<TypeRef> {
        if !self.forwarding_scalar(ty) {
            return None;
        }
        let name = match ty {
            Type::Named { path, .. } => path.as_ident()?.name.as_str(),
            _ => ty.primitive_name()?,
        };
        // register_primitives keeps short builtins such as U32 nominally
        // spelled U32. Only fold their spelling *after* proving the builtin
        // identity. Preserve dedicated IDs (notably Int and USize).
        let id = TypeId::from_well_known_scalar_name(name).or_else(|| {
            TypeId::from_well_known_scalar_name(Type::canonical_primitive(name))
        })?;
        (id != TypeId::PTR).then_some(TypeRef::Concrete(id))
    }

    // Reject a structural non-scalar even when its ABI size is a machine
    // word. Leave aliases without a resolved declaration, type variables
    // and dependent applications for witness resolution.
    fn transfer_contradiction(&self, input: &Type, output: &Type) -> Option<&'static str> {
        let input = self.unifier.normalize_aliases(input);
        let output = self.unifier.normalize_aliases(output);
        for ty in [&input, &output] {
            if matches!(
                ty,
                Type::Text
                    | Type::Bool
                    | Type::Char
                    | Type::Unit
                    | Type::Reference { .. }
                    | Type::CheckedReference { .. }
                    | Type::UnsafeReference { .. }
                    | Type::Pointer { .. }
                    | Type::VolatilePointer { .. }
                    | Type::Ownership { .. }
                    | Type::Array { .. }
                    | Type::Slice { .. }
                    | Type::Tuple(_)
                    | Type::Function { .. }
                    | Type::Record(_)
                    | Type::Variant(_)
            ) {
                return Some("bitcast requires declared numeric scalars");
            }
        }
        let from = self.concrete_scalar(&input)?;
        let to = self.concrete_scalar(&output)?;
        verum_vbc::type_layout::scalar_bitcast_with(&from, &to, |_| None).err()
    }

    pub(super) fn check_scalar_transfers(&self) -> Result<()> {
        for &span in &self.source_type_registration.pending_scalar_calls {
            // Agreement on the exact target is required even if sites share a span.
            let Some((owner, declaration)) = self.type_registry.callable_declaration(span) else {
                continue;
            };
            let Some(Type::Function {
                params,
                return_type,
                ..
            }) = self.type_registry.lookup_call_target(span)
            else {
                continue;
            };
            let [input] = params.as_slice() else { continue };
            let (input, output) = (self.unifier.apply(input), self.unifier.apply(return_type));
            let Some(reason) = self.transfer_contradiction(&input, &output) else {
                continue;
            };
            // Never load a runtime member for a valid pair or unresolved call.
            if declaration.body.is_none()
                && !self
                    .core_metadata
                    .as_deref()
                    .is_some_and(|meta| meta.archived_scalar_transfer(owner, declaration).is_some())
            {
                continue;
            }
            return Err(TypeError::OtherWithCodeSpanned {
                code: "E0444".into(),
                msg: format!("{reason}: `{input}` to `{output}`").into(),
                span,
            });
        }
        Ok(())
    }
}
