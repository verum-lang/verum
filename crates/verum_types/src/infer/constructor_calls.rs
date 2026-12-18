//! Selected data constructors share argument, ownership and callable evidence.
use super::{InferResult, TypeChecker};
use crate::{Result, Type, TypeError, context::TypeScheme};
use verum_ast::{Expr, Span};
use verum_common::{List, Text};

impl TypeChecker {
    pub(super) fn nominal_constructor_scheme(
        &self,
        owner: &Text,
        parameters: &[Type],
        params: Option<List<Type>>,
        span: Span,
    ) -> Result<TypeScheme> {
        let result = Type::Named {
            path: Self::text_to_path(owner),
            args: parameters.iter().cloned().collect(),
        };
        let ty = match params {
            Some(params) => Type::data_constructor(params, result),
            None => result,
        };
        let mut scheme = TypeScheme::mono(ty);
        let mut slots = List::new();
        for parameter in parameters {
            let binder = match parameter {
                Type::Var(variable) => {
                    scheme.vars.push(*variable);
                    crate::context::GenericBinder::Type(*variable)
                }
                value @ Type::Meta { .. } => {
                    scheme.value_parameters.push(value.clone());
                    crate::context::GenericBinder::Value(value.clone())
                }
                _ => {
                    return Err(TypeError::OtherWithCodeSpanned {
                        code: "E407".into(),
                        msg: "nominal constructor parameter lacks a declaration-owned identity".into(),
                        span,
                    });
                }
            };
            slots.push(Some(binder));
        }
        scheme.explicit_method_vars = Some(slots);
        if self.source_type_registration.declaration(owner)
            .is_some_and(|declaration| declaration.has_application_bounds())
        {
            scheme.nominal_applications.push(crate::context::NominalApplication {
                owner: owner.clone(), arguments: parameters.iter().cloned().collect(),
            });
        }

        Ok(scheme)
    }

    /// Reading or constructing a case requires the selected sum's visibility.
    /// An inferred private result retains its nominal key even though its
    /// representation is available to the checker.
    pub(super) fn check_sum_case_visibility(
        &self, receiver: &Type, case: &str, span: Span,
    ) -> Result<()> {
        let mut carrier = receiver;
        while let Some((inner, _, _)) = carrier.reference_parts() {
            carrier = inner;
        }
        let key = match carrier {
            Type::Named { path, .. } => self.path_to_string(path),
            Type::Generic { name, .. } => name.clone(),
            _ => return Ok(()),
        };
        let Some(declaration) = self.source_type_registration.declaration(&key) else {
            return Ok(());
        };
        let verum_ast::TypeDeclBody::Variant(cases) = &declaration.body else {
            return Ok(());
        };
        if declaration.visibility.is_public() || !cases.iter().any(|declared| declared.name.name == case) {
            return Ok(());
        }
        let Some((owner, type_name)) = key.rsplit_once('.') else {
            return Ok(());
        };
        self.check_declared_member_visibility(
            &owner.into(), &case.into(), &Some(declaration.visibility.clone()), span,
            || self.registered_type_declaration(owner, type_name).map(|(_, source)| source.name.span),
        )
    }

    /// Acquiring a constructor grants access to every supplied payload field.
    /// Merely inspecting a tag or matching public fields does not.
    pub(super) fn check_sum_constructor_visibility(
        &self, receiver: &Type, case: &str, span: Span,
    ) -> Result<()> {
        self.check_sum_case_visibility(receiver, case, span)?;
        self.check_variant_construction_visibility(receiver, case, span)
    }

    pub(super) fn check_selected_constructor_type_visibility(
        &self, constructor: &Type, case: &str, span: Span,
    ) -> Result<()> {
        let result = match constructor {
            Type::Function { return_type, .. } => return_type.as_ref(),
            other => other,
        };
        self.check_sum_constructor_visibility(result, case, span)
    }

    pub(super) fn instantiate_qualified_value(
        &mut self, scheme: TypeScheme, span: Span,
    ) -> Result<InferResult> {
        let ty = self.instantiate_value_scheme(&scheme, span)?;
        let mut result = InferResult::new(ty);
        if scheme.is_constructor_callable() {
            result.qualified_constructor = Some(verum_common::Heap::new(scheme));
        }
        Ok(result)
    }

    /// Value-position constructors retain the same nominal application and
    /// fresh parameter telescope as call-position constructors.
    pub(super) fn selected_constructor_value(
        &mut self,
        owner: &str,
        case: &str,
        span: Span,
    ) -> Result<InferResult> {
        let owner = self.canonical_alias_target(owner);
        let owner = self.declared_sum_key(&owner).unwrap_or(owner);
        // The registration transaction publishes its staged schemes to
        // the root on success. A cached template or an unrelated callable
        // in that slot does not establish the identity of this case.
        let key: Text = format!("{owner}.{case}").into();
        if let Some(scheme) = self.source_type_registration.constructor_values.get(&key)
            .or_else(|| self.ctx.env.lookup_in_root_only(&key))
            .filter(|scheme| scheme.value_declaration.as_ref().is_some_and(|item|
                item.name.as_str() == case && matches!(&item.constructor,
                    Some(crate::context::ConstructorIdentity::Case(sum)) if *sum == owner)))
            .cloned()
        {
            return self.instantiate_qualified_value(scheme, span);
        }
        let unavailable = || TypeError::OtherWithCodeSpanned {
            code: "E405".into(),
            msg: format!("constructor `{owner}.{case}` has no declaration-owned carrier").into(),
            span,
        };
        let (parameters, body) = self
            .unifier
            .declared_variant_template(&owner)
            .ok_or_else(unavailable)?;
        let Type::Variant(cases) = body else {
            return Err(unavailable());
        };
        let payload = cases.get(case).ok_or_else(unavailable)?;
        let params = match payload {
            Type::Unit => None,
            Type::Tuple(params) => Some(params.clone()),
            Type::Record(fields) => Some(fields.values().cloned().collect()),
            other => Some(List::from_single(other.clone())),
        };
        self.check_sum_constructor_visibility(&Type::Named { path: Self::text_to_path(&owner), args: parameters.clone() }, case, span)?;
        let constructor = self.nominal_constructor_scheme(&owner, parameters, params, span)?;
        self.instantiate_value_scheme(&constructor, span).map(InferResult::new)
    }

    /// Records and selected sum constructors store their components by
    /// value. A callable with the same parameter types can instead reborrow.
    pub(super) fn transfer_constructor_handle(
        &mut self, value: &Expr, declared: &Type,
    ) -> Result<()> {
        if !self.is_exclusive_owned_component(&self.unifier.apply(declared)) {
            return Ok(());
        }
        // A plain call only checked this address for overlap. A constructor
        // stores the reference and therefore needs a live loan before the
        // next operand can read or mutate the same place. Record operands
        // already acquired their loans in ordinary value context.
        if self.in_call_arg_context {
            let mut operand = value;
            while let verum_ast::ExprKind::Paren(expr) = &operand.kind { operand = expr; }
            if let verum_ast::ExprKind::Unary {
                op: verum_ast::UnOp::RefMut | verum_ast::UnOp::RefCheckedMut,
                expr,
            } = &operand.kind {
                return self.track_stored_address(expr, operand.span);
            }
        }
        // Argument checking temporarily borrows projections. Outside this
        // context ordinary field access already recorded the partial move.
        if self.in_call_arg_context
            && let Some((root, field)) = Self::named_field_place(value)
            && self.affine_tracker.is_affine_binding(&root)
        {
            return self.affine_tracker.use_field_value(&root, &field, value.span);
        }
        self.move_named_handle(value)
    }

    pub(super) fn check_constructor_call(
        &mut self,
        args: &[Expr],
        params: &[Type],
        result: &Type,
        span: Span,
    ) -> Result<InferResult> {
        if args.len() != params.len() {
            return Err(self.arity_error("constructor".into(), params.len(), args.len(), span));
        }
        self.with_call_argument_context(|checker| {
            for (arg, parameter) in args.iter().zip(params) {
                let parameter = checker.unifier.apply(parameter);
                let parameter = if Self::contains_type_app(&parameter) {
                    checker.normalize_type(&parameter)
                } else {
                    parameter
                };
                checker.check_expr(arg, &parameter)?;
                checker.transfer_constructor_handle(arg, &parameter)?;
            }
            Ok(())
        })?;
        // Construction does not execute a callee, but its payloads still
        // coexist and must obey the same argument-loan and move rules.
        self.check_call_loans(args, Some(params), None)?;
        self.consume_affine_call_args(args, params)?;
        let result = self.unifier.apply(result);
        let result = if Self::contains_type_app(&result) {
            self.normalize_type(&result)
        } else {
            result
        };
        // Only the selected data constructor owns this bound. Arguments retain
        // their own properties in ordinary expression traversal.
        let target = Type::data_constructor(
            params
                .iter()
                .map(|ty| self.unifier.apply(ty))
                .collect::<List<_>>(),
            result.clone(),
        );
        self.type_registry.register_data_constructor_target(span, target, result.clone());
        self.observe_call_result_origins(span, &result, args, Some(params), None, None, None)?;
        Ok(InferResult::method(
            result,
            Some(crate::core_metadata::ReceiverKind::None),
        ))
    }
}
