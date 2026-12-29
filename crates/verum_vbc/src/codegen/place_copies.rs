//! Semantic authority for explicit dereference copies at existing value boundaries.
//! ABI layouts and missing declaration facts do not authorize duplication.
use super::VbcCodegen;
use crate::{Instruction, instruction::Reg, types::TypeRef};
use verum_ast::{Expr, ExprKind, UnOp};
use verum_common::Maybe;

/// A branch join retains a declaration only if every returning arm agrees.
/// Divergence contributes no value; an unknown arm never borrows another arm's
/// ownership authority.
pub(super) fn join_result_types(left: Maybe<TypeRef>, right: Maybe<TypeRef>) -> Maybe<TypeRef> {
    let (left, right) = (left?, right?);
    let never = TypeRef::Concrete(crate::types::TypeId::NEVER);
    if left == never { Some(right) }
    else if right == never || left == right { Some(left) }
    else { None }
}

impl VbcCodegen {
    /// Reading a constant produces its declared value, including when its initializer was folded.
    pub(super) fn constant_expression_result(&self, expression: &Expr) -> Maybe<TypeRef> {
        let scope = self.current_count_module_scope();
        if let Some(name) = Self::named_place_binding(expression) {
            if self.lexical_constant(name).is_none()
                && let Some(selected) = self.mounted_data_value(name).ok()?
            {
                return selected.return_type.clone();
            }
            return self.scoped_constant_binding(name, scope, None, true)
                .and_then(|info| info.return_type);
        }
        let path = Self::constant_path(expression)?;
        self.scoped_constant_binding(&path, scope, None, true)?.return_type
    }

    /// A bound name's display and emission queries share its active declaration.
    /// A nested pattern need not publish a second, textual type hint.
    pub(super) fn declared_binding_type_name(&self, expression: &Expr) -> Maybe<verum_common::Text> {
        if !matches!(Self::normalized_place(expression).kind, ExprKind::Path(_)) {
            return None;
        }
        let ty = self.expand_declared_alias(self.declared_expression_result(expression, None, 0, 0)?)?;
        self.scoped_callable_type_name(&ty, Some(&self.ctx.current_generic_param_ids))
    }

    /// Resolve a carried declaration in the active callable's binder scope.
    /// Undeclared names never become positional generic placeholders.
    pub(super) fn semantic_type_in_current_scope(&self, name: &str) -> Maybe<TypeRef> {
        let ast = verum_fast_parser::Parser::new(name).parse_type().ok()?;
        self.source_type_in_current_scope(&ast)
    }

    pub(super) fn source_type_in_current_scope(&self, ast: &verum_ast::Type) -> Maybe<TypeRef> {
        let ids: Vec<_> = self.ctx.current_generic_param_ids.values()
            .copied().map(crate::types::TypeParamId).collect();
        self.semantic_formal_type(ast, &self.ctx.current_generic_param_ids, &ids)
    }

    pub(super) fn declared_expression_result(
        &self, expr: &Expr, reg: Maybe<Reg>, start: usize, end: usize,
    ) -> Maybe<TypeRef> {
        self.copy_source_type_inner(expr, reg.map(|reg| (reg, start, end)), 0)
    }

    pub(super) fn declared_block_result(
        &self, block: &verum_ast::Block, reg: Maybe<Reg>, start: usize, end: usize,
    ) -> Maybe<TypeRef> {
        if let Some(expr) = &block.expr {
            return self.declared_expression_result(expr, reg, start, end);
        }
        // A semicolon discards a value but cannot make a diverging edge return.
        let never = TypeRef::Concrete(crate::types::TypeId::NEVER);
        if let Some(verum_ast::Stmt { kind: verum_ast::StmtKind::Expr { expr, .. }, .. }) = block.stmts.last()
            && self.declared_expression_result(expr, reg, start, end) == Some(never.clone()) {
            return Some(never);
        }
        Some(TypeRef::Concrete(crate::types::TypeId::UNIT))
    }

    /// Parentheses preserve a place for both copies and consuming handoffs.
    pub(super) fn normalized_place(mut expr: &Expr) -> &Expr {
        while let ExprKind::Paren(inner) = &expr.kind { expr = inner; }
        expr
    }

    /// Receiver syntax names the same active binding as a regular local. Its
    /// distinct AST segment must not turn an owned place into a temporary.
    pub(super) fn named_place_binding(expr: &Expr) -> Maybe<&str> {
        let ExprKind::Path(path) = &Self::normalized_place(expr).kind else { return None; };
        match path.segments.as_slice() {
            [verum_ast::PathSegment::Name(name)] => Some(name.name.as_str()),
            [verum_ast::PathSegment::SelfValue] => Some("self"),
            _ => None,
        }
    }

    /// `start..end` belongs to this expression evaluation, captured before any
    /// later operand or destination binding can replace its registers/names.
    pub(super) fn copy_source_type(
        &self, expr: &Expr, reg: Reg, start: usize, end: usize,
    ) -> Maybe<TypeRef> {
        self.copy_source_type_inner(expr, Some((reg, start, end)), 0)
    }

    fn copy_source_type_inner(
        &self, expr: &Expr, emitted: Maybe<(Reg, usize, usize)>, depth: usize,
    ) -> Maybe<TypeRef> {
        let declared = self.copy_source_type_unrefined(expr, emitted, depth)?;
        self.body_declaration_type(&declared)
    }

    fn copy_source_type_unrefined(
        &self, expr: &Expr, emitted: Maybe<(Reg, usize, usize)>, depth: usize,
    ) -> Maybe<TypeRef> {
        use crate::types::{CbgrTier, Mutability};
        if depth >= 64 { return None; }
        let expr = Self::normalized_place(expr);
        // These leaves can deliver an owned pointee at a callable return. The
        // branch joins that result even though its source binding is still a borrow.
        if matches!(expr.kind, ExprKind::Comprehension { .. } | ExprKind::MapComprehension { .. }
            | ExprKind::MapLiteral { .. }
            | ExprKind::SetComprehension { .. } | ExprKind::Path(_) | ExprKind::Field { .. } | ExprKind::TupleIndex { .. }
            | ExprKind::Index { .. } | ExprKind::Unary { .. })
            && let Some(Some(declared)) = self.ctx.declared_result_types.get(&expr.span)
        {
            return Some(declared.clone());
        }
        // Both endpoints determine the canonical Range<T>. Preserve that
        // declaration after emission so a method on the range can select its
        // actual receiver implementation, including through parentheses.
        if matches!(expr.kind, ExprKind::Range { start: Some(_), end: Some(_), .. }) {
            return self.source_expression_declaration(expr, None, depth + 1);
        }
        if let Some(result) = self.type_property_result(expr) { return Some(result); }
        if let Some(name) = Self::literal_default_type_name(expr)
            && let Some(id) = crate::types::TypeId::from_well_known_scalar_name(&name) {
            return Some(TypeRef::Concrete(id.declared_scalar_identity(&name)));
        }
        // A protected expression has several exits. Even a concrete producer
        // from one arm cannot replace their checked result declaration.
        if matches!(expr.kind, ExprKind::TryRecover { .. } | ExprKind::TryFinally { .. }
            | ExprKind::TryRecoverFinally { .. }) {
            if expr.span.start >= expr.span.end { return None; }
            return self.ctx.declared_result_types.get(&expr.span)?.clone();
        }
        // A selected intrinsic has the same semantic result at every syntax
        // boundary. Inspect its actual producer, never the method's spelling or
        // a register's machine representation. This also covers formatted Text.
        if let Some((reg, start, end)) = emitted
            && let Some((_, producer)) = self.copy_result_producer(reg, start, end)
        {
            if let Some((_, result)) = producer.intrinsic_result_type() {
                return Some(result);
            }
            if let Instruction::MakeVariantTyped { type_id, tag, field_count: 0, .. } = producer {
                let expected = self.ctx.declared_result_types.get(&expr.span)
                    .and_then(Option::as_ref);
                return self.selected_variant_declaration(
                    crate::types::TypeId(*type_id), *tag, &[], expected);
            }
        }
        // Both call syntaxes retain the selected producer's declaration.
        // An intrinsic's actual result above is stronger than an unresolved
        // source-method entry; physical register width never supplies a type.
        if matches!(expr.kind, ExprKind::Call { .. } | ExprKind::MethodCall { .. } | ExprKind::MetaFunction { .. })
            && let Some(result) = self.ctx.declared_result_types.get(&expr.span) {
            return result.clone();
        }
        // A borrow of an enum constructor must retain the same declared payload
        // and generic witnesses as the top-level expression, even without a register.
        if matches!(&expr.kind, ExprKind::Field { .. } | ExprKind::MethodCall { .. } | ExprKind::Call { .. })
            && let Some(owner) = self.constructor_declaration(expr, None, None, depth + 1) {
            return Some(owner);
        }
        let nested = |value, emitted| self.copy_source_type_inner(value, emitted, depth + 1);
        match &expr.kind {
            ExprKind::InterpolatedString { .. }
            | ExprKind::Literal(verum_ast::Literal {
                kind: verum_ast::LiteralKind::InterpolatedString(_), ..
            }) => Some(TypeRef::Concrete(crate::types::TypeId::TEXT)),
            ExprKind::Literal(verum_ast::literal::Literal {
                kind: verum_ast::literal::LiteralKind::ByteString(_),
                ..
            }) => Some(TypeRef::reference(
                TypeRef::Slice(verum_common::Heap::new(TypeRef::Concrete(crate::types::TypeId::U8))),
                Mutability::Immutable,
                CbgrTier::Tier0,
            )),
            ExprKind::Array(verum_ast::ArrayExpr::List(elements)) => {
                if let Some(result) = self.ctx.declared_result_types.get(&expr.span) {
                    return result.clone();
                }
                let element = nested(elements.first()?, None)?;
                if !elements.iter().skip(1).all(|value| nested(value, None).as_ref() == Some(&element)) {
                    return None;
                }
                Some(TypeRef::Array { element: Box::new(element), length: elements.len() as u64 })
            }
            ExprKind::Array(verum_ast::ArrayExpr::Repeat { value, count }) => {
                let length = u64::try_from(self.const_eval_i64(count).ok()??).ok()?;
                Some(TypeRef::Array { element: Box::new(nested(value, None)?), length })
            }
            ExprKind::Tuple(elements) => {
                if let Some(declared) = self.ctx.declared_result_types.get(&expr.span) {
                    return declared.clone();
                }
                if elements.is_empty() {
                    return Some(TypeRef::Concrete(crate::types::TypeId::UNIT));
                }
                Some(TypeRef::Tuple(elements.iter()
                    .map(|element| nested(element, None)).collect::<Option<_>>()?))
            }
            ExprKind::Return(_) | ExprKind::Throw(_) | ExprKind::Break { .. } | ExprKind::Continue { .. } =>
                Some(TypeRef::Concrete(crate::types::TypeId::NEVER)),
            ExprKind::While { .. } => Some(TypeRef::Concrete(crate::types::TypeId::UNIT)),
            ExprKind::Block(block) | ExprKind::Unsafe(block) =>
                self.ctx.declared_result_types.get(&block.span).cloned().flatten(),
            ExprKind::Cast { ty, .. } => self.source_type_in_current_scope(ty),
            ExprKind::Match { .. } | ExprKind::Select { .. } | ExprKind::Loop { .. } =>
                self.ctx.declared_result_types.get(&expr.span).cloned().flatten(),
            ExprKind::Await(inner) => match self.ctx.declared_result_types.get(&expr.span) {
                Some(declared) => declared.clone(),
                None => self.eager_call_output(Self::normalized_place(inner), None, depth + 1).ok()?,
            },
            ExprKind::Try(inner) => {
                if let Some(result) = self.ctx.declared_result_types.get(&expr.span) {
                    return result.clone();
                }
                // A generic call can select its arguments before lowering the ?.
                // Only the selected carrier's successful arm produces that value.
                use verum_common::well_known_types::{maybe_success_tag, result_success_tag};
                let carrier = self.expand_declared_alias(nested(inner, None)?)?;
                let tag = match carrier.base_type_id()? {
                    crate::types::TypeId::RESULT => result_success_tag(),
                    crate::types::TypeId::MAYBE => maybe_success_tag(),
                    _ => return None,
                };
                self.projected_variant_field(&carrier, tag, 0)
            }
            ExprKind::If { then_branch, else_branch, .. } => {
                let left_ty = self.ctx.declared_result_types.get(&then_branch.span).cloned().flatten();
                let right_ty = else_branch.as_ref().map_or(
                    Some(TypeRef::Concrete(crate::types::TypeId::UNIT)),
                    |branch| nested(branch, None),
                );
                use super::formal_parameters::ReturnEvidence;
                let left = left_ty.clone().map(ReturnEvidence::Exact)
                    .or_else(|| self.branch_result_evidence(then_branch.expr.as_deref()?))?;
                let right = right_ty.clone().map(ReturnEvidence::Exact)
                    .or_else(|| self.branch_result_evidence(else_branch.as_deref()?))?;
                if let Some(joined) = left.join(right).and_then(ReturnEvidence::complete) {
                    return Some(joined);
                }
                // An unsuffixed numeric literal in one branch takes the sibling
                // branch's declared numeric type when it fits that type's range.
                if let (Some(l_ty), Some(r_ty)) = (left_ty, right_ty)
                    && l_ty != r_ty
                {
                    let then_tail = then_branch.expr.as_deref();
                    let else_tail = else_branch.as_deref().and_then(|branch| match &branch.kind {
                        ExprKind::Block(block) => block.expr.as_deref(),
                        _ => Some(branch),
                    });
                    if let Some(coerced) = then_tail.and_then(|e| self.contextual_numeric_literal(e, &r_ty)) {
                        return coerced;
                    }
                    if let Some(coerced) = else_tail.and_then(|e| self.contextual_numeric_literal(e, &l_ty)) {
                        return coerced;
                    }
                }
                None
            }
            ExprKind::Closure { .. } => self.compiled_callable_signature(expr).cloned(),
            ExprKind::Path(_) => {
                if let Some(function) = self.selected_function_value(expr).ok()? {
                    return self.function_value_signature(function, self.ctx.expected_value_type.as_ref());
                }
                if let Some(name) = Self::named_place_binding(expr) {
                    if let Some(binding) = self.ctx.lookup_var(name) {
                        return self.declared_named_binding_type(name, binding.reg);
                    }
                    if let Some((witness, domain)) = self.current_source_substitution.get_value(name) {
                        return witness.semantic.then(|| domain.clone());
                    }
                    if let Some(slot) = self.static_place_slot(name) {
                        return self.static_cell_type(slot);
                    }
                }
                self.constant_expression_result(expr)
                    .or_else(|| self.named_unit_value(Self::named_place_binding(expr)?))
            }
            ExprKind::TensorLiteral { .. } => Some(TypeRef::Concrete(crate::types::TypeId::TENSOR)),
            ExprKind::Is { .. } => Some(TypeRef::Concrete(crate::types::TypeId::BOOL)),
            ExprKind::Binary { op, left, right } => {
                use verum_ast::expr::BinOpCategory;
                let boolean = TypeRef::Concrete(crate::types::TypeId::BOOL);
                if op.is_comparison() { return Some(boolean); }
                if let Some(result) = self.ctx.declared_result_types.get(&expr.span) {
                    return result.clone();
                }
                let left_type = nested(left, None)
                    .or_else(|| self.refined_primitive_operand_type(left))?;
                let right_type = nested(right, None)
                    .or_else(|| self.refined_primitive_operand_type(right))?;
                let primitive_left = self.expand_declared_alias(left_type.clone())?;
                let primitive_right = self.expand_declared_alias(right_type.clone())?;
                // A primitive shift takes its result width from the shifted value.
                // The integer count can have an independent declaration.
                if matches!(op, verum_ast::expr::BinOp::Shl | verum_ast::expr::BinOp::Shr)
                    && let (TypeRef::Concrete(value), TypeRef::Concrete(count)) = (&primitive_left, &primitive_right)
                    && value.is_integer() && count.is_integer() {
                    return Some(primitive_left);
                }
                if primitive_left == primitive_right {
                    if op.category() == BinOpCategory::Logical && primitive_left == boolean {
                        return Some(boolean);
                    }
                    if let TypeRef::Concrete(id) = primitive_left
                        && ((op.category() == BinOpCategory::Arithmetic && id.is_numeric())
                            || (op.category() == BinOpCategory::Bitwise && id.is_integer())) {
                        return Some(TypeRef::Concrete(id));
                    }
                } else if (matches!(op, verum_ast::expr::BinOp::BitAnd | verum_ast::expr::BinOp::BitOr | verum_ast::expr::BinOp::BitXor)
                    && matches!((&primitive_left, &primitive_right),
                        (TypeRef::Concrete(a), TypeRef::Concrete(b)) if a.is_integer() && b.is_integer()))
                    || (op.category() == BinOpCategory::Arithmetic
                        && matches!((&primitive_left, &primitive_right),
                            (TypeRef::Concrete(a), TypeRef::Concrete(b))
                                if (a.is_integer() && b.is_integer()) || (a.is_float() && b.is_float())))
                {
                    // These primitive operations are homogeneous. A representable
                    // unsuffixed literal takes the other operand's numeric type.
                    if let Some(result) = self.contextual_numeric_literal(right, &primitive_left)
                        .or_else(|| self.contextual_numeric_literal(left, &primitive_right))
                    {
                        return result;
                    }
                }
                let (protocol, member) = op.standard_protocol_member()?;
                self.bounded_binary_output(&left_type, protocol, member, &right_type)
            }
            ExprKind::Unary { op: UnOp::Not | UnOp::Neg | UnOp::BitNot, expr: operand } => {
                let operand_ty = nested(operand, None)
                    .or_else(|| self.refined_primitive_operand_type(operand))?;
                let operand = self.expand_declared_alias(operand_ty)?;
                if matches!(&expr.kind, ExprKind::Unary { op: UnOp::Neg, .. })
                    && let Some(method) = self.declared_negation_method(&operand)
                {
                    return method.ok().map(|member| member.output);
                }
                let TypeRef::Concrete(id) = operand else { return None; };
                let allowed = match &expr.kind {
                    ExprKind::Unary { op: UnOp::Not, .. } => id == crate::types::TypeId::BOOL || id.is_integer(),
                    ExprKind::Unary { op: UnOp::Neg, .. } => id.is_numeric(),
                    ExprKind::Unary { op: UnOp::BitNot, .. } => id.is_integer(),
                    _ => false,
                };
                allowed.then_some(TypeRef::Concrete(id))
            }
            ExprKind::Record { path, .. } => {
                if let Some(declared) = self.constructor_declaration(expr, None, None, depth + 1) {
                    return Some(declared);
                }
                let ast = verum_ast::Type::new(verum_ast::ty::TypeKind::Path(path.clone()), expr.span);
                self.semantic_formal_type(&ast, &self.ctx.current_generic_param_ids, &[])
                    .filter(|ty| match ty {
                        TypeRef::Concrete(id) => self
                            .type_by_id(*id)
                            .is_none_or(|desc| desc.type_params.is_empty()),
                        _ => true,
                    })
            }
            ExprKind::Field { expr: receiver, field } => {
                if let Some(slot) = self.declared_static_place(expr) {
                    return self.static_cell_type(slot);
                }
                // The receiver's semantic declaration owns this projection.
                // A layout offset or a same-named field on another type cannot
                // supply its ownership or replace missing archive evidence.
                self.constant_expression_result(expr).or_else(||
                    self.projected_field_declaration(nested(receiver, None)?, &field.name))
            }
            ExprKind::TupleIndex { expr: receiver, index } => {
                let mut owner = nested(receiver, None)?;
                for _ in depth..64 {
                    owner = self.expand_declared_alias(owner)?;
                    match owner {
                        TypeRef::Reference { inner, .. } => owner = *inner,
                        _ => return self.positional_field(&owner, *index as usize),
                    }
                }
                None
            }
            ExprKind::Index { expr: base, index } => self.indexed_element_declaration(base, index),
            ExprKind::Unary { op: UnOp::Deref, expr: inner } => {
                let input = emitted.and_then(|(reg, start, end)| {
                    let (index, op) = self.copy_result_producer(reg, start, end)?;
                    if let Instruction::Deref { ref_reg, .. } = op {
                        Some((*ref_reg, start, index))
                    } else { None }
                });
                match nested(inner, input)? {
                    TypeRef::Reference { inner, mutability, .. } => {
                        // Loading a reference through a shared slot can only
                        // reborrow its referent for reading. Keep this fact for
                        // inferred locals as well as direct call arguments.
                        if mutability == Mutability::Immutable
                            && let Some(TypeRef::Reference { inner, mutability: Mutability::Mutable, tier }) =
                                self.expand_declared_alias((*inner).clone())
                        {
                            return Some(TypeRef::Reference { inner, mutability: Mutability::Immutable, tier });
                        }
                        Some(*inner)
                    }
                    owner => self.declared_protocol_member(
                        &owner, verum_common::well_known_types::WellKnownProtocol::Deref, "Target",
                    ),
                }
            }
            ExprKind::Unary { op, expr: inner } if matches!(op, UnOp::Ref | UnOp::RefMut)
                && let ExprKind::Index { expr: base, index } = &inner.kind =>
                self.indexed_borrow_declaration(base, index, *op == UnOp::RefMut),
            ExprKind::Unary { op, expr: inner } if matches!(op,
                UnOp::Ref | UnOp::RefMut | UnOp::RefChecked | UnOp::RefCheckedMut
                    | UnOp::RefUnsafe | UnOp::RefUnsafeMut) => Some(TypeRef::Reference {
                inner: Box::new(nested(inner, None)?),
                mutability: if matches!(op, UnOp::RefMut | UnOp::RefCheckedMut | UnOp::RefUnsafeMut) {
                    Mutability::Mutable
                } else { Mutability::Immutable },
                tier: match op {
                    UnOp::RefChecked | UnOp::RefCheckedMut => CbgrTier::Tier1,
                    UnOp::RefUnsafe | UnOp::RefUnsafeMut => CbgrTier::Tier2,
                    _ => CbgrTier::Tier0,
                },
            }),
            ExprKind::MethodCall { receiver, method, type_args, args } => {
                if matches!(expr.resolved_call_target, Some(verum_ast::expr::ResolvedCallTarget::ValueCopy))
                    && args.is_empty()
                    && type_args.is_empty()
                {
                    let mut carrier = self
                        .projection_operand_declaration(receiver)
                        .or_else(|| nested(receiver, None))?;
                    let mut refs = 0usize;
                    while let TypeRef::Reference { inner, .. } = carrier {
                        refs += 1;
                        if refs > 64 {
                            return None;
                        }
                        carrier = *inner;
                    }
                    return Some(carrier);
                }
                // Slice parameters require the element declaration before
                // emitting their operands, including in protocol calls.
                if method.name == "as_bytes" && args.is_empty() && type_args.is_empty()
                    && self.is_text_projection_receiver(receiver, nested(receiver, None).as_ref())
                {
                    return Some(crate::instruction::TextSubOpcode::as_bytes_result());
                }
                // A structural length has an Int result when queried before
                // emission as well as after selecting Len, SliceLen or LoadI.
                if method.name == "len" && args.is_empty() && type_args.is_empty()
                    && let Some(declaration) = nested(receiver, None)
                        .and_then(|ty| self.expand_declared_alias(ty))
                    && matches!(crate::receiver_methods::pointee(&declaration),
                        TypeRef::Slice(_) | TypeRef::Array { .. })
                {
                    return Some(TypeRef::Concrete(crate::types::TypeId::INT));
                }
                if type_args.is_empty()
                    && let Some(member) = self.default_static_member(receiver, method.name.as_str(), args.len()).ok()?
                    && !member.is_async
                {
                    return Some(member.output);
                }
                if args.len() == 1 && type_args.is_empty()
                    && matches!(method.name.as_str(), "offset" | "add" | "sub")
                    && let Some(pointer @ TypeRef::Reference { tier: CbgrTier::Tier2, .. }) = nested(receiver, None)
                {
                    return Some(pointer);
                }
                if let Some(witness) = self.type_parameter_static_receiver(receiver).ok()? {
                    if let Some(member) = self.bounded_static_method(&witness, method.name.as_str(), args, type_args, depth + 1).transpose().ok()?
                        && !member.is_async {
                        return Some(member.output);
                    }
                    if matches!(witness, TypeRef::Generic(_)) { return None; }
                    let owner = self.resolve_declared_associated_types(&witness)?;
                    let name = self.declaration_type_name(&owner, depth + 1)?;
                    return self.declared_method_result_type(&name, method.name.as_str(), type_args);
                }
                let selected = emitted.and_then(|(reg, start, end)|
                    self.copy_selected_call_result(reg, start, end, type_args, args, depth));
                if selected.is_some() { return selected; }
                if let Some(result) = self.source_call_declaration(expr, None, depth + 1) {
                    return Some(result);
                }
                let owner = self.extract_expr_type_name(receiver)?;
                if let Some(result) = self.dynamic_call_result(&owner, method.name.as_str(), args.len(), type_args) {
                    return result;
                }
                self.declared_method_result_type(&owner, method.name.as_str(), type_args)
            }
            ExprKind::Call { type_args, args, .. } => {
                if let Some(result) = self.lexical_call_result(expr) {
                    return result;
                }
                if emitted.is_none() {
                    return self.source_call_declaration(expr, None, depth + 1);
                }
                let (reg, start, end) = emitted?;
                self.copy_selected_call_result(reg, start, end, type_args, args, depth)
            }
            // Raw pointers, dynamic calls and unresolved
            // expressions cannot establish the missing declaration authority.
            _ => None,
        }
    }

    /// Recognize only an uninterrupted result flow within the captured interval.
    /// Retiring a different operand preserves this register. Branches and
    /// unknown writes still end the proof instead of guessing a prior producer.
    pub(super) fn copy_result_producer(&self, mut reg: Reg, start: usize, end: usize) -> Maybe<(usize, &Instruction)> {
        let instructions = self.ctx.instructions.get(start..end)?;
        for (offset, instruction) in instructions.iter().enumerate().rev().take(128) {
            match instruction {
                Instruction::Mov { dst, src } if *dst == reg => reg = *src,
                Instruction::ChkRef { ref_reg } if *ref_reg == reg => {},
                Instruction::DropTyped { src, .. } | Instruction::DropRef { src }
                    if *src != reg => {},
                producer if producer.intrinsic_result_type().is_some_and(|(dst, _)| dst == reg)
                    || matches!(producer, Instruction::Call { dst, .. } | Instruction::CallG { dst, .. }
                        | Instruction::Deref { dst, .. } | Instruction::MakeVariantTyped { dst, .. } if *dst == reg) =>
                {
                    let index = start + offset;
                    // Branches computing arguments can join at or before the
                    // producer. Only an entry after it can bypass this result.
                    return (!self.ctx.has_label_in_instruction_range(index + 1, end))
                        .then_some((index, producer));
                }
                _ => return None,
            }
        }
        None
    }

    /// Actual call operands may forward a declaration; they do not derive a
    /// semantic type from a Load/Ref opcode or a runtime carrier's shape.
    fn copy_argument_declaration(&self, mut reg: Reg, start: usize, end: usize) -> Maybe<TypeRef> {
        if let Some(ty) = self.copy_active_declaration(reg) { return Some(ty); }
        for instruction in self.ctx.instructions.get(start..end)?.iter().rev().take(128) {
            match instruction {
                Instruction::Mov { dst, src } => {
                    if *dst == reg {
                        reg = *src;
                        if let Some(ty) = self.copy_active_declaration(reg) { return Some(ty); }
                    }
                }
                Instruction::ChkRef { .. } => {},
                _ => return None,
            }
        }
        None
    }

    /// A variant can leave type arguments open even when it has a payload.
    /// Collect only facts retained while the actual constructors were in scope.
    pub(super) fn branch_result_evidence(&self, branch: &Expr) -> Maybe<super::formal_parameters::ReturnEvidence> {
        use super::formal_parameters::ReturnEvidence;
        use verum_common::List;
        enum Work<'a> { Visit(&'a Expr, usize), Tuple(usize), Join }
        let mut pending = List::from_iter([Work::Visit(branch, crate::types::MAX_TYPE_REF_DEPTH)]);
        let mut values = List::<ReturnEvidence>::new();
        let mut remaining = crate::types::MAX_TYPE_REF_NODES;
        while let Some(work) = pending.pop() {
            remaining = remaining.checked_sub(1)?;
            let (value, depth) = match work {
                Work::Visit(value, depth) => (value, depth.checked_sub(1)?),
                Work::Tuple(count) => {
                    let start = values.len().checked_sub(count)?;
                    let fields = values.split_off(start);
                    values.push(ReturnEvidence::tuple(fields));
                    continue;
                }
                Work::Join => {
                    let right = values.pop()?;
                    let left = values.pop()?;
                    values.push(left.join(right)?);
                    continue;
                }
            };
            let value = Self::normalized_place(value);
            if let Some(Some(ty)) = self.ctx.declared_result_types.get(&value.span) {
                values.push(ReturnEvidence::Exact(ty.clone()));
                continue;
            }
            if let Some(&(owner, tag)) = self.ctx.nullary_result_variants.get(&value.span) {
                values.push(self.selected_variant_application(owner, tag, &[], None)?);
                continue;
            }
            match &value.kind {
                ExprKind::Call { type_args, .. } | ExprKind::MethodCall { type_args, .. }
                    if type_args.is_empty() =>
                {
                    values.push(self.ctx.partial_variant_results.get(&value.span)?.clone());
                }
                ExprKind::Block(block) | ExprKind::Unsafe(block) =>
                    pending.push(Work::Visit(block.expr.as_deref()?, depth)),
                ExprKind::Tuple(elements) if elements.len() <= remaining => {
                    pending.push(Work::Tuple(elements.len()));
                    pending.extend(elements.iter().rev().map(|element| Work::Visit(element, depth)));
                }
                ExprKind::If { then_branch, else_branch, .. } => {
                    pending.push(Work::Join);
                    pending.push(Work::Visit(else_branch.as_deref()?, depth));
                    pending.push(Work::Visit(then_branch.expr.as_deref()?, depth));
                }
                _ => return None,
            }
            if pending.len() > remaining { return None; }
        }
        values.pop()
    }

    fn copy_active_declaration(&self, reg: Reg) -> Maybe<TypeRef> {
        let fact = self.ctx.registers.value_uses.active.get(&reg)?;
        let binding = self.ctx.registers.lookup_binding_by_identity(reg, fact.id)?;
        if binding.is_cell || binding.pattern_alias == Some(super::registers::PatternAlias::Explicit) {
            return None;
        }
        fact.declaration_type.clone()
    }

    fn copy_selected_call_result(
        &self, reg: Reg, start: usize, end: usize, type_args: &[verum_ast::ty::GenericArg],
        source_args: &[Expr], depth: usize,
    ) -> Maybe<TypeRef> {
        let (index, op) = self.copy_result_producer(reg, start, end)?;
        let (id, args) = match op {
            Instruction::Call { func_id, args, .. } | Instruction::CallG { func_id, args, .. } => (*func_id, args),
            _ => return None,
        };
        let info = self.ctx.lookup_function_by_id(crate::module::FunctionId(id))?;
        let Some((params, return_type)) = self.declared_call_signature(info) else {
            // Non-refined dependent/cubical return carriers (e.g. `HottPath<...>(...)`
            // -> `Unit`) are independent of free generic parameters and carry no
            // erased refinement predicate.
            if let Some(carrier) = self.dependent_return_carrier(info)
                && !carrier.is_generic()
            {
                return Some(carrier);
            }
            // The emitted call identifies the declaration. An independent
            // codomain can be exact even when a parameter has a refinement
            // that cannot be represented as a complete function TypeRef.
            if !matches!(op, Instruction::Call { .. }) || !type_args.is_empty()
                || !info.type_param_ids.is_empty() || source_args.len() != usize::from(args.count)
            { return None; }
            let descriptor = self.declared_callable_descriptors.get(&info.id)?;
            let signature = descriptor.source_signature.as_ref()?;
            if signature.is_async || signature.is_generator || !signature.contexts.is_empty()
                || !signature.generics.is_empty() || signature.params.len() != source_args.len()
            { return None; }
            let params = self.ctx.semantic_fn_params.get(&info.id)?;
            if params.len() != source_args.len() || params.iter().all(Option::is_some) { return None; }
            for (slot, (formal, operand)) in params.iter().zip(source_args).enumerate() {
                let formal = formal.clone().or_else(|| self.refined_parameter_carrier(info, slot))?;
                let actual = self.source_expression_declaration(operand, Some(&formal), depth + 1)?;
                if actual != formal { return None; }
            }
            return self.retained_formal_type(info, descriptor, signature, signature.return_type.as_ref()?);
        };
        if params.len() != usize::from(args.count) { return None; }
        let mut substitution = crate::mono::TypeSubstitution::empty();
        self.bind_source_type_arguments(info, type_args, &mut substitution).ok()?;
        let source_offset = if params.len() == source_args.len() {
            Some(0usize)
        } else if params.len() == source_args.len() + 1
            && info.param_names.first().is_some_and(|name| name == "self")
        {
            Some(1usize)
        } else {
            None
        };
        for (offset, formal) in params.iter().enumerate() {
            let argument = Reg(args.start.0.checked_add(u16::try_from(offset).ok()?)?);
            // A representation-preserving cast (`axis as ISize`) can reuse the
            // operand register (`axis: USize`), so the source cast target owns
            // the argument's post-cast declaration instead of the pre-cast binding.
            let cast_target = source_offset
                .and_then(|shift| offset.checked_sub(shift))
                .and_then(|arg_index| source_args.get(arg_index))
                .and_then(|operand| match &Self::normalized_place(operand).kind {
                    ExprKind::Cast { ty, .. } => Some(self.source_type_in_current_scope(ty)),
                    _ => None,
                });
            let actual = match cast_target {
                Some(Some(ty)) => ty,
                Some(None) => continue,
                None => {
                    let Some(ty) = self.copy_argument_declaration(argument, start, index) else { continue; };
                    ty
                }
            };
            // The declaration's self parameter permits the same outer auto-borrow
            // as the selected method call. Nested generic arguments are not peeled.
            let (formal, actual) = if offset == 0
                && info.param_names.first().is_some_and(|name| name == "self") {
                let mut formal = formal;
                let mut actual = &actual;
                while let TypeRef::Reference { inner, .. } = formal { formal = inner; }
                while let TypeRef::Reference { inner, .. } = actual { actual = inner; }
                if !matches!(formal, TypeRef::Concrete(_) | TypeRef::Instantiated { .. }) { return None; }
                (formal, actual)
            } else { (formal, &actual) };
            self.bind_declared_operand(info, offset, formal, actual, &mut substitution)?;
        }
        if let Instruction::CallG { type_args: witnesses, .. } = op
            && let Some(roster) = self.callable_generic_roster(info)
            && roster.iter().any(|parameter| parameter.value_parameter().is_some())
        {
            if info.type_param_ids.len() != witnesses.len() { return None; }
            let arguments = info.type_param_ids.iter().zip(witnesses)
                .map(|(id, witness)| (id.0, witness.clone())).collect();
            self.validate_callable_value_bindings(info, &arguments).ok()?;
            // A value witness is the exact scalar consumed by this selected
            // call. Type-role ABI witnesses still cannot recover references or
            // supply missing source declarations.
            for parameter in roster.iter().filter(|parameter| parameter.value_parameter().is_some()) {
                let id = parameter.witness_slot?;
                if !self.bind_source_declaration(
                    &TypeRef::Generic(id), arguments.get(&id.0)?, &mut substitution,
                ) { return None; }
            }
        }
        // A representation-preserving cast can reuse an operand register.
        // Its old binding cannot contradict the actual selected call's
        // witness, even when it appears to bind every result parameter.
        let witnesses = match op {
            Instruction::CallG { type_args: emitted, .. } => {
                if info.type_param_ids.len() != emitted.len() { return None; }
                let mut explicit_by_slot = None;
                for (id, witness) in info.type_param_ids.iter().zip(emitted) {
                    let Some(bound) = substitution.get(*id) else { continue };
                    if bound == witness { continue; }
                    // Only the written argument for this exact slot can explain
                    // a word-layout marker. Preserve the source substitution for
                    // the result, including its reference and array structure.
                    if info.nominal_constructor_type().is_some() { return None; }
                    let explicit = explicit_by_slot.get_or_insert_with(|| {
                        info.explicit_type_param_ids.iter().zip(type_args)
                            .filter_map(|(slot, arg)| slot.map(|slot| (slot, arg)))
                            .collect::<verum_common::Map<_, _>>()
                    });
                    let mut projected = bound.clone();
                    self.retain_call_word_witness(&mut projected, explicit.get(id)?);
                    if &projected != witness { return None; }
                }
                Some(emitted)
            }
            _ => None,
        };
        // Layout-only archive returns and unbound slots remain unknown. In
        // particular, CallG's ABI witnesses cannot reconstruct reference layers.
        if super::constructor_types::fully_bound(&return_type, &substitution) {
            return substitution.apply(&return_type).ok();
        }
        // Temporaries such as literal arguments have no lexical binding. For a
        // direct call, independently instantiate the selected source signature
        // from its operands and require agreement with the emitted call.
        let witnesses = witnesses?;
        if params.len() != source_args.len() { return None; }
        let result = self.source_call_result(info, None, type_args, source_args, None, depth)?;
        for (id, witness) in info.type_param_ids.iter().zip(witnesses) {
            if substitution.get(*id).is_none() {
                substitution.bind(*id, witness.clone());
            }
        }
        (super::constructor_types::fully_bound(&return_type, &substitution)
            && result == substitution.apply(&return_type).ok()?).then_some(result)
    }

    pub(super) fn copy_type_is_value(&self, ty: &TypeRef) -> bool {
        use crate::types::{TypeId, TypeKind};
        match ty {
            TypeRef::Concrete(id) | TypeRef::Instantiated { base: id, .. }
                if *id != TypeId::PTR && *id != TypeId::RESERVED => {
                match self.type_by_id(*id) {
                    Some(declaration) => matches!(declaration.kind, TypeKind::Record | TypeKind::Sum
                            | TypeKind::Tuple | TypeKind::Array | TypeKind::Primitive | TypeKind::Unit),
                    None => id.is_builtin(),
                }
            }
            // A callable read from a field or element is still a place. Its
            // declared signature selects the copy operation; the actual
            // environment producer supplies the lifecycle permission.
            TypeRef::Tuple(_) | TypeRef::Array { .. }
            | TypeRef::Function { .. } | TypeRef::Rank2Function { .. } => true,
            _ => false,
        }
    }

    /// Recover the concrete primitive scalar carrier (`Int`, `Float`, `Bool`,
    /// sized integers) stored in `refinement_storage` or `refined_storage_results`
    /// for a refined parameter, local, or call result when it participates as an
    /// operand of a primitive arithmetic, bitwise, or logical operator
    /// (`n - 1` where `n: Int{>= 1}`, or `e / scale` where `e = abs(...)`).
    /// Does NOT expose refined carriers for bare forwarding or generic inference
    /// so generic refinement checks remain strict.
    pub(super) fn refined_primitive_operand_type(&self, expr: &Expr) -> Option<TypeRef> {
        let carrier = self.expr_refined_storage(expr)?;
        let expanded = self.expand_declared_alias(carrier)?;
        matches!(expanded, TypeRef::Concrete(id) if id.is_numeric() || id == crate::types::TypeId::BOOL)
            .then_some(expanded)
    }
}

#[cfg(test)]
#[path = "../../tests/codegen/copy_argument_declaration.rs"]
mod copy_argument_declaration_tests;
