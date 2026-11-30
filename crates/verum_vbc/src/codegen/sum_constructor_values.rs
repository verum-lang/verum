//! A payload case used as a function has the selected sum's parameters and result.
use super::{CodegenError, CodegenErrorKind, CodegenResult, Reg, VbcCodegen};
use crate::{
    mono::TypeSubstitution,
    types::{TypeId, TypeRef, VariantKind},
};
use verum_ast::{ClosureParam, Expr, ExprKind, Ident, Path, PathSegment, Pattern, Span};
use verum_common::{Heap, List};

impl VbcCodegen {
    pub(super) fn takes_callable_input_hints(&self, expr: &Expr) -> bool {
        if matches!(expr.kind, ExprKind::Closure { .. }) {
            return true;
        }
        if let Some(name) = Self::named_place_binding(expr) {
            // Bare expressions still go through ordinary lexical and overload selection.
            return !self.ctx.registers.contains(name)
                && self
                    .ctx
                    .lookup_function_in_scope(name)
                    .is_some_and(|info| info.variant_tag.is_some() && info.param_count != 0);
        }
        self.qualified_payload_constructor_value(expr).is_some()
    }

    pub(super) fn qualified_payload_constructor_value(&self, expr: &Expr) -> Option<(TypeId, u32)> {
        if !matches!(expr.kind, ExprKind::Path(_) | ExprKind::Field { .. }) {
            return None;
        }
        let parts = self.qualified_constructor_value_path(expr)?;
        let (name, owner) = parts.split_last()?;
        if owner.is_empty() {
            return None;
        }
        let sum = self.declared_sum_descriptor(&owner.join("."))?;
        let case = sum.variants.iter().find(|case| {
            case.kind != VariantKind::Unit
                && self.ctx.strings.get(case.name.0 as usize) == Some(name)
        })?;
        Some((sum.id, case.tag))
    }

    pub(super) fn compile_payload_constructor_value(
        &mut self,
        id: TypeId,
        tag: u32,
        span: Span,
    ) -> CodegenResult<Option<Reg>> {
        let invalid = || {
            CodegenError::with_span(CodegenErrorKind::TypeInference(
            "payload constructor requires a complete declaration and compatible callable inputs".into()), span)
        };
        let sum = self.type_by_id(id).ok_or_else(invalid)?;
        let case = sum
            .variants
            .iter()
            .find(|case| case.tag == tag)
            .ok_or_else(invalid)?;
        let owner = self.type_declaration_identity(sum).ok_or_else(invalid)?;
        let name = self
            .ctx
            .strings
            .get(case.name.0 as usize)
            .ok_or_else(invalid)?
            .clone();
        let expected = (self.ctx.expected_value_span == Some(span))
            .then_some(self.ctx.expected_value_type.as_ref())
            .flatten();
        let signature = match expected {
            Some(TypeRef::Function {
                params,
                return_type,
                is_async: false,
                contexts,
            }) if contexts.is_empty() => Some((params, return_type.as_ref())),
            _ => None,
        };
        let fields: List<_> = case
            .fields
            .iter()
            .map(|field| field.declaration_type.as_ref())
            .collect::<Option<_>>()
            .ok_or_else(invalid)?;
        if fields.is_empty()
            || (case.kind == VariantKind::Tuple && usize::from(case.arity) != fields.len())
            || signature.is_some_and(|(params, _)| params.len() != fields.len())
        {
            return Err(invalid());
        }
        let result = if sum.type_params.is_empty() {
            TypeRef::Concrete(id)
        } else {
            TypeRef::Instantiated {
                base: id,
                args: sum
                    .type_params
                    .iter()
                    .map(|parameter| TypeRef::Generic(parameter.id))
                    .collect(),
            }
        };
        let mut bindings = TypeSubstitution::empty();
        if let Some((_, expected)) = signature
            && !self.bind_source_declaration(&result, expected, &mut bindings)
        {
            return Err(invalid());
        }
        let hints = self.ctx.closure_param_type_hints.get(&span);
        for (index, field) in fields.iter().enumerate() {
            let from_bound = hints
                .and_then(|hints| hints.get(index))
                .and_then(Option::as_ref);
            for actual in signature
                .map(|(params, _)| &params[index])
                .into_iter()
                .chain(from_bound)
            {
                if !self.bind_source_declaration(field, actual, &mut bindings) {
                    return Err(invalid());
                }
            }
        }
        if !super::super::constructor_types::fully_bound(&result, &bindings) {
            return Err(invalid());
        }
        let applied = bindings.apply(&result).map_err(|_| invalid())?;
        let inputs: List<_> = (0..fields.len())
            .map(|index| self.projected_variant_field(&applied, tag, index as u32))
            .collect::<Option<_>>()
            .ok_or_else(invalid)?;
        let callable = TypeRef::Function {
            params: inputs.iter().cloned().collect(),
            return_type: Heap::new(applied),
            is_async: false,
            contexts: Default::default(),
        };
        let mut params = List::new();
        let mut args = List::new();
        // Only the original case expression owns the callable result receipt.
        // Its synthetic operand reads the declaration of its parameter register.
        for index in 0..inputs.len() {
            let ident = Ident::new(format!("$case_arg{index}"), Span::dummy());
            params.push(ClosureParam {
                pattern: Pattern::ident(ident.clone(), false, span),
                ty: None,
                span,
            });
            args.push(Expr::ident(ident));
        }
        let path = Path::new(
            owner
                .as_str()
                .split('.')
                .map(|segment| PathSegment::Name(Ident::new(segment, span)))
                .collect(),
            span,
        );
        let mut body = Expr::new(
            ExprKind::MethodCall {
                receiver: Heap::new(Expr::path(path)),
                method: Ident::new(name, span),
                type_args: List::new(),
                args,
            },
            span,
        );
        body.resolved_call_target = Some(verum_ast::expr::ResolvedCallTarget::VariantCtor {
            tag,
            parent_type_name: Some(owner),
        });
        self.ctx
            .closure_param_type_hints
            .insert(span, inputs.into_iter().map(Some).collect());
        let saved = self.ctx.push_disambig_context(None);
        self.ctx.expected_value_span = Some(span);
        self.ctx.expected_value_type = Some(callable);
        let closure = self.compile_closure(&params, &body, None, Some(span), true, false);
        self.ctx.pop_disambig_context(saved);
        closure
    }
}
