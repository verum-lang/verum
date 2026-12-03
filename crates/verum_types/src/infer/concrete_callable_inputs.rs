//! A function signature erases its environment. A direct argument can retain
//! its source identity when checking an automatic marker on its owned slots.
use super::TypeChecker;
use crate::{
    Result,
    protocol::ProtocolBound,
    ty::{NeutralHead, NeutralTerm, Type, TypeVar, UniverseLevel},
};
use verum_ast::{Expr, ExprKind, ItemKind, Span, TypeDecl, TypeDeclBody};
use verum_common::{List, Map};

fn automatic_marker(declaration: &TypeDecl) -> bool {
    let TypeDeclBody::Protocol(body) = &declaration.body else {
        return false;
    };
    declaration
        .attributes
        .iter()
        .any(|attribute| attribute.name == "auto")
        && declaration.generics.is_empty()
        && declaration.value_params.is_empty()
        && declaration.resource_modifier.is_none()
        && declaration.generic_where_clause.is_none()
        && declaration.meta_where_clause.is_none()
        && !body.is_context
        && body.extends.is_empty()
        && body.generic_where_clause.is_none()
        && body.items.is_empty()
        && body.declared_default_methods.is_empty()
}

impl TypeChecker {
    fn is_source_automatic_marker(&self, requirement: &ProtocolBound) -> bool {
        if requirement.is_negative
            || !requirement.args.is_empty()
            || !requirement.associated_types.is_empty()
        {
            return false;
        }
        let name = self.path_to_string(&requirement.protocol);
        if let Some((owner, member)) = name.rsplit_once('.') {
            return self.with_declaring_source_items(owner, |items| {
                self.source_type_item_index(items, member, true).is_some_and(|index| {
                    matches!(&items[index].kind, ItemKind::Type(declaration) if automatic_marker(declaration))
                })
            }).unwrap_or(false);
        }
        self.declaring_source_type_declaration(&name)
            .is_some_and(|(declaration, _)| automatic_marker(&declaration))
    }

    /// Only a fresh input binder can denote this source value. An explicit
    /// function type or another argument's substitution keeps its own identity.
    pub(in crate::infer) fn check_concrete_callable_input(
        &mut self,
        variable: TypeVar,
        argument: &Expr,
        contract: &Type,
        bounds: &[ProtocolBound],
    ) -> Result<bool> {
        if self.unifier.apply(&Type::Var(variable)) != Type::Var(variable)
            || !matches!(bounds, [bound] if self.is_source_automatic_marker(bound))
        {
            return Ok(false);
        }
        let owned_captures = match &argument.kind {
            ExprKind::Closure { move_, .. } => *move_,
            ExprKind::Path(path)
                if path
                    .as_ident()
                    .is_none_or(|name| !self.ctx.env.is_locally_bound_value(&name.name)) =>
            {
                false
            }
            _ => return Ok(false),
        };
        let actual = self.check_expr(argument, contract)?.ty;
        let captured = self
            .source_type_registration
            .callable_inputs
            .get(&argument.span)
            .and_then(Option::as_ref);
        let concrete = match captured {
            Some(captures)
                if captures.is_empty()
                    || owned_captures
                        && captures
                            .iter()
                            .all(|capture| !self.carries_stored_loan(capture)) =>
            {
                let mut operands = List::with_capacity(captures.len() + 1);
                operands.push(actual);
                operands.extend(captures.iter().cloned());
                Type::Neutral(Box::new(NeutralTerm {
                    head: NeutralHead::Callable {
                        owner: self.current_module_path.clone(),
                        site: argument.span,
                    },
                    operands,
                    sort: Type::universe(UniverseLevel::Concrete(0)),
                }))
            }
            _ => actual,
        };
        self.unifier
            .unify(&Type::Var(variable), &concrete, argument.span)?;
        Ok(true)
    }

    pub(super) fn concrete_callable_proves_bounds(
        &mut self,
        actual: &Type,
        bounds: &[ProtocolBound],
        span: Span,
    ) -> Result<bool> {
        let Type::Neutral(term) = actual else {
            return Ok(false);
        };
        if !matches!(term.head, NeutralHead::Callable { .. })
            || !matches!(bounds, [bound] if self.is_source_automatic_marker(bound))
        {
            return Ok(false);
        }
        let assumptions = self.caller_protocol_premises();
        let callables = self
            .unifier
            .rigid_callable_bounds()
            .map(|(variable, contract)| (variable, contract.clone()))
            .collect::<Map<_, _>>();
        for capture in term.operands.iter().skip(1) {
            self.prove_associated_bounds(capture, bounds, &assumptions, &callables, span)?;
        }
        Ok(true)
    }
}
