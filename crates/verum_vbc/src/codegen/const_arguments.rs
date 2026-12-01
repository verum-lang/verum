//! Evaluate closed generic value arguments in the constant's lexical scope.
use super::{CodegenError, CodegenErrorKind, CodegenResult, FunctionInfo, VbcCodegen};
use crate::{
    const_sequence::{ConstSequence, sequence_domain},
    module::FunctionId,
    types::{TypeId, TypeRef},
};
use verum_ast::{ArrayExpr, Expr, ExprKind, Span, checked_const::Scalar};
use verum_common::const_value::{MAX_SEQUENCE_DEPTH, MAX_SEQUENCE_ELEMENTS};
use verum_common::{Map, Set, Text};

#[derive(Clone, Copy)]
struct Scope<'a> {
    owner: Option<&'a str>,
    bindings: Option<&'a Map<Text, FunctionInfo>>,
    at_call: bool,
}

struct Constants<'a> {
    cg: &'a VbcCodegen,
    active: Set<FunctionId>,
    scalars: Map<FunctionId, Scalar>,
    remaining: usize,
}

fn invalid(span: Span, message: impl Into<String>) -> CodegenError {
    CodegenError::with_span(CodegenErrorKind::TypeInference(message.into()), span)
}

impl VbcCodegen {
    pub(super) fn closed_value_argument(
        &self,
        expression: &Expr,
        domain: &TypeRef,
    ) -> CodegenResult<TypeRef> {
        let scope = Scope {
            owner: self.current_count_module_scope(),
            bindings: None,
            at_call: true,
        };
        let mut constants = Constants {
            cg: self,
            active: Set::new(),
            scalars: Map::new(),
            remaining: MAX_SEQUENCE_ELEMENTS,
        };
        if *domain == TypeRef::Concrete(TypeId::INT) {
            constants
                .integer(expression, scope)
                .map(TypeRef::ConstValue)
        } else if domain.integer_witness_range().is_some() {
            constants
                .bounded_integer(expression, scope, domain, 0)
                .map(TypeRef::ConstValue)
        } else {
            constants
                .sequence(expression, domain, scope, 0)
                .map(TypeRef::ConstSequence)
        }
    }
}

impl Constants<'_> {
    fn declaration(
        &self,
        expr: &Expr,
        scope: Scope<'_>,
        expected: &TypeRef,
    ) -> Option<FunctionInfo> {
        let name = VbcCodegen::constant_path(expr)?;
        let info =
            self.cg
                .scoped_constant_binding(&name, scope.owner, scope.bindings, scope.at_call)?;
        (self
            .cg
            .runtime_value_carrier(info.return_type.as_ref()?)
            .as_ref()
            == Some(expected))
        .then_some(info)
    }

    fn integer(&mut self, expr: &Expr, scope: Scope<'_>) -> CodegenResult<i64> {
        super::source_substitution::checked_scalar_expression(expr, &mut |leaf| {
            if self
                .declaration(leaf, scope, &TypeRef::Concrete(TypeId::INT))
                .is_none()
            {
                return Ok(None);
            }
            self.cg.const_eval_i64_in_scope(
                leaf,
                scope.owner,
                scope.bindings,
                scope.at_call,
                &mut self.active,
                &mut self.scalars,
                0,
            )
        })
    }

    // A non-Int declaration owns both its signed width and the source of a named
    // constant. Follow names in their declaring scope, with a bounded dependency
    // chain. The scalar evaluator supplies the existing closed arithmetic rules.
    fn bounded_integer(
        &mut self,
        expr: &Expr,
        scope: Scope<'_>,
        domain: &TypeRef,
        depth: usize,
    ) -> CodegenResult<i64> {
        if depth >= 128 {
            return Err(invalid(
                expr.span,
                "integer witness dependency limit exceeded",
            ));
        }
        let expr = VbcCodegen::normalized_place(expr);
        let value = if VbcCodegen::constant_path(expr).is_some() {
            let info = self.declaration(expr, scope, domain).ok_or_else(|| {
                invalid(
                    expr.span,
                    "integer constant has a different declared domain or scope",
                )
            })?;
            if let Some(Scalar::Int(value)) = self.scalars.get(&info.id) {
                return Ok(*value);
            }
            let (init, owner, bindings) =
                self.cg.constant_initializers.get(&info.id).ok_or_else(|| {
                    invalid(
                        expr.span,
                        "integer constant has no checked source initializer",
                    )
                })?;
            if !self.active.insert(info.id) {
                return Err(invalid(expr.span, "cyclic integer witness dependency"));
            }
            let value = self.bounded_integer(
                init,
                Scope {
                    owner: owner.as_deref(),
                    bindings: Some(bindings),
                    at_call: false,
                },
                domain,
                depth + 1,
            );
            self.active.remove(&info.id);
            let value = value?;
            self.scalars.insert(info.id, Scalar::Int(value));
            value
        } else {
            integer_term(expr, domain)?
        };
        if domain
            .integer_witness_range()
            .is_some_and(|range| range.contains(&i128::from(value)))
        {
            Ok(value)
        } else {
            Err(invalid(
                expr.span,
                "integer witness is outside its declared domain",
            ))
        }
    }

    fn charge(&mut self, count: usize, span: Span) -> CodegenResult<()> {
        self.remaining = self.remaining.checked_sub(count).ok_or_else(|| {
            invalid(
                span,
                format!("constant sequence exceeds {MAX_SEQUENCE_ELEMENTS} elements"),
            )
        })?;
        Ok(())
    }

    fn sequence(
        &mut self,
        expr: &Expr,
        domain: &TypeRef,
        scope: Scope<'_>,
        depth: usize,
    ) -> CodegenResult<ConstSequence> {
        if depth >= MAX_SEQUENCE_DEPTH {
            return Err(invalid(expr.span, "constant sequence nesting is too deep"));
        }
        let expr = VbcCodegen::normalized_place(expr);
        let ExprKind::Array(array) = &expr.kind else {
            let info = self.declaration(expr, scope, domain).ok_or_else(|| {
                invalid(
                    expr.span,
                    "expected a constant sequence of the declared type",
                )
            })?;
            let (init, owner, bindings) =
                self.cg.constant_initializers.get(&info.id).ok_or_else(|| {
                    invalid(expr.span, "sequence constant has no source initializer")
                })?;
            if !self.active.insert(info.id) {
                return Err(invalid(expr.span, "cyclic sequence constant"));
            }
            let result = self.sequence(
                init,
                domain,
                Scope {
                    owner: owner.as_deref(),
                    bindings: Some(bindings),
                    at_call: false,
                },
                depth + 1,
            );
            self.active.remove(&info.id);
            return result;
        };
        let (element, extent) = sequence_domain(domain)
            .ok_or_else(|| invalid(expr.span, "expected a sequence value parameter"))?;
        let count = match array {
            ArrayExpr::List(values) => values.len(),
            ArrayExpr::Repeat { count, .. } => usize::try_from(self.integer(count, scope)?)
                .map_err(|_| invalid(count.span, "sequence repeat count must be nonnegative"))?,
        };
        if extent.is_some_and(|n| n != count as u64) {
            return Err(invalid(
                expr.span,
                format!(
                    "constant sequence length {count} differs from the declared extent {}",
                    extent.unwrap()
                ),
            ));
        }
        self.charge(count, expr.span)?;
        if *element == TypeRef::Concrete(TypeId::INT) {
            return self
                .elements(array, count, |this, item| this.integer(item, scope))
                .map(|values| ConstSequence::Integers(values.into()));
        }
        self.elements(array, count, |this, item| {
            this.sequence(item, element, scope, depth + 1)
        })
        .map(|values| ConstSequence::Arrays(values.into()))
    }

    fn elements<T: Clone>(
        &mut self,
        array: &ArrayExpr,
        count: usize,
        mut evaluate: impl FnMut(&mut Self, &Expr) -> CodegenResult<T>,
    ) -> CodegenResult<Vec<T>> {
        match array {
            ArrayExpr::List(items) => items.iter().map(|item| evaluate(self, item)).collect(),
            ArrayExpr::Repeat { value, .. } => {
                let before = self.remaining;
                // Even a zero-length repeat has a typed element expression.
                let item = evaluate(self, value)?;
                let cost = before - self.remaining;
                self.remaining = before;
                let total = cost
                    .checked_mul(count)
                    .ok_or_else(|| invalid(value.span, "sequence extent overflow"))?;
                self.charge(total, value.span)?;
                Ok(vec![item; count])
            }
        }
    }
}

/// A suffixed literal has its own scalar sort. Untyped arithmetic first computes
/// a checked integer, then the receiving declaration checks its result. Typed
/// arithmetic needs width-specific intermediates and is refused here.
fn integer_term(expr: &Expr, domain: &TypeRef) -> CodegenResult<i64> {
    use verum_ast::{expr::UnOp, literal::LiteralKind};
    let (operand, negative) = match &expr.kind {
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: operand,
        } => (VbcCodegen::normalized_place(operand), true),
        _ => (expr, false),
    };
    if let ExprKind::Literal(literal) = &operand.kind
        && let LiteralKind::Int(integer) = &literal.kind
    {
        if integer.suffix.is_some() {
            let declared = VbcCodegen::literal_type_name(literal, false).and_then(|name| {
                TypeId::from_well_known_scalar_name(name)
                    .map(|id| TypeRef::Concrete(id.declared_scalar_identity(name)))
            });
            if declared.as_ref() != Some(domain) {
                return Err(invalid(
                    operand.span,
                    "integer literal has a different declared domain",
                ));
            }
        }
        let value = if negative {
            integer.value.checked_neg()
        } else {
            Some(integer.value)
        };
        return value.and_then(|n| i64::try_from(n).ok()).ok_or_else(|| {
            invalid(
                expr.span,
                "integer witness exceeds its runtime representation",
            )
        });
    }
    // Closed arithmetic may contain only contextual (unsuffixed) integers.
    // In particular, do not erase an explicit Int64 sort in a narrow domain.
    let mut pending = verum_common::List::from_single(expr);
    let mut remaining = 4096usize;
    while let Some(term) = pending.pop() {
        remaining = remaining
            .checked_sub(1)
            .ok_or_else(|| invalid(term.span, "integer witness is too large"))?;
        match &term.kind {
            ExprKind::Literal(literal) if matches!(&literal.kind, LiteralKind::Int(integer) if integer.suffix.is_none()) => {
                ()
            }
            ExprKind::Paren(inner)
            | ExprKind::Unary {
                op: UnOp::Neg,
                expr: inner,
            } => pending.push(inner),
            ExprKind::Binary { left, right, .. } => {
                pending.push(right);
                pending.push(left);
            }
            _ => {
                return Err(invalid(
                    term.span,
                    "expected closed arithmetic with untyped integer literals",
                ));
            }
        }
    }
    verum_ast::checked_const::evaluate_closed_integer(expr).map_err(|_| {
        invalid(
            expr.span,
            "integer witness is not checked closed arithmetic",
        )
    })
}
