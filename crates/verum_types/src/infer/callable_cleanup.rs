//! Check the implicit work executed by a selected source body when values leave scope.
use super::*;

/// Potentially owned locals, discarded temporaries and overwritten slots
/// can invoke Drop while a function is executing. A nested closure owns its
/// own execution scope.
pub(super) enum Retirement {
    Value(Span, Option<Span>, List<Span>),
    Iterator(Span),
}

impl Retirement {
    fn value(expression: &Expr) -> Self {
        Self::Value(expression.span, method_receiver_site(expression), argument_sites(expression))
    }
}

pub(super) struct ScopeCleanup<'a> {
    cfg: &'a verum_ast::cfg::CfgEvaluator,
    sites: List<Retirement>,
}

impl<'a> ScopeCleanup<'a> {
    pub(super) fn for_body(
        cfg: &'a verum_ast::cfg::CfgEvaluator,
        body: &verum_ast::FunctionBody,
    ) -> List<Retirement> {
        let mut scope = Self {
            cfg,
            sites: List::new(),
        };
        match body {
            verum_ast::FunctionBody::Block(block) => scope.visit_block(block),
            verum_ast::FunctionBody::Expr(expression) => scope.visit_expr(expression),
        }
        scope.sites
    }

    pub(super) fn for_expression(
        cfg: &'a verum_ast::cfg::CfgEvaluator,
        expression: &Expr,
    ) -> List<Retirement> {
        let mut scope = Self {
            cfg,
            sites: List::new(),
        };
        scope.visit_expr(expression);
        scope.sites
    }
}

impl Visitor for ScopeCleanup<'_> {
    fn visit_stmt(&mut self, stmt: &verum_ast::Stmt) {
        use verum_ast::StmtKind;
        if !self.cfg.should_include(&stmt.attributes) {
            return;
        }
        let value = match &stmt.kind {
            StmtKind::Let { value, .. } => value.as_ref(),
            StmtKind::LetElse { value, .. } | StmtKind::Expr { expr: value, .. } => Some(value),
            _ => None,
        };
        if let Some(value) = value {
            self.sites.push(Retirement::value(value));
        }
        walk_stmt(self, stmt);
    }
    fn visit_expr(&mut self, expression: &Expr) {
        match &expression.kind {
            ExprKind::Closure { .. } => return,
            ExprKind::For { iter, .. } => self.sites.push(Retirement::Iterator(iter.span)),
            ExprKind::Field { expr: owner, .. }
            | ExprKind::TupleIndex { expr: owner, .. }
            | ExprKind::OptionalChain { expr: owner, .. }
            | ExprKind::Index { expr: owner, .. }
            | ExprKind::MethodCall {
                receiver: owner, ..
            }
            | ExprKind::Unary {
                op: UnOp::Ref | UnOp::RefMut,
                expr: owner,
            } => {
                let mut owner = owner.as_ref();
                while let ExprKind::Paren(inner) = &owner.kind {
                    owner = inner;
                }
                if !matches!(
                    owner.kind,
                    ExprKind::Path(_)
                        | ExprKind::TypeExpr(_)
                        | ExprKind::Field { .. }
                        | ExprKind::TupleIndex { .. }
                        | ExprKind::Index { .. }
                        | ExprKind::Unary {
                            op: UnOp::Deref,
                            ..
                        }
                ) {
                    self.sites.push(Retirement::value(owner));
                }
            }
            ExprKind::Binary { op, left, .. } if op.is_assignment() => {
                self.sites.push(Retirement::value(left))
            }
            _ => (),
        }
        walk_expr(self, expression);
    }
    fn visit_item(&mut self, _: &verum_ast::Item) {}
}

impl TypeChecker {
    pub(super) fn synchronous_cleanup(
        &mut self,
        sites: List<Retirement>,
        instance: Option<&crate::unify::Unifier>,
        mut pending: Option<&mut List<CallObligation>>,
    ) -> bool {
        if sites.len() > MAX_SOURCE_CALL_STEPS {
            return false;
        }
        sites.into_iter().all(|retirement| {
            let (site, receiver, arguments) = match &retirement {
                Retirement::Value(site, receiver, arguments) => (*site, *receiver, arguments.as_slice()),
                Retirement::Iterator(site) => (*site, None, &[][..]),
            };
            let ty = self.type_registry.lookup_expr(site).map(|ty| {
                let inferred = self.unifier.apply(ty);
                match instance { Some(matcher) => matcher.apply(&inferred), None => inferred }
            });
            if matches!(retirement, Retirement::Value(..)) && ty.as_ref().is_none_or(|ty| !ty.free_vars().is_empty())
                && let Some(pending) = pending.as_deref_mut()
                && let Some(mut call) = self.call_obligation(site, receiver, arguments, true)
            {
                if let Some(matcher) = instance { call.instance.specialize(matcher); }
                pending.push(call);
                return true;
            }
            let Some(ty) = ty else {
                tracing::debug!(target: "verum_types::callable_contract", owner = %self.current_module_path, ?site,
                    "scope retirement has no checked type");
                return false;
            };
            let checked = if matches!(retirement, Retirement::Iterator(_)) {
                pending.as_deref_mut().is_some_and(|pending| self.iteration_cleanup(&ty, site, pending))
            } else {
                self.return_value_has_trivial_cleanup(&ty)
                    || self.storage_cleanup(&ty, site, pending.as_deref_mut())
            };
            if !checked && pending.is_some() {
                tracing::debug!(target: "verum_types::callable_contract", owner = %self.current_module_path, ?site, %ty,
                    "scope retirement has no synchronous operation");
            }
            checked
        })
    }

    /// Owned iteration invokes the selected IntoIterator and Iterator methods
    /// and retires the cursor, including on an early loop exit.
    fn iteration_cleanup(
        &mut self,
        ty: &Type,
        site: Span,
        pending: &mut List<CallObligation>,
    ) -> bool {
        use verum_common::well_known_types::WellKnownProtocol as Role;
        let Ok(Some(iteration)) = self.resolve_into_iterator_with_loading(ty, site) else {
            return false;
        };
        // A yielded value may be retired by the loop binding on any iteration.
        if !self.storage_cleanup(&iteration.item, site, Some(pending)) {
            return false;
        }
        let cursor = &iteration.iter;
        for (role, name, receiver) in [
            (Role::IntoIterator, "into_iter", ty),
            (Role::Iterator, "next", cursor),
        ] {
            let Some(call) = self.implicit_protocol_call(role, name, receiver, site) else {
                return false;
            };
            pending.push(call);
        }
        self.storage_cleanup(cursor, site, Some(pending))
    }

    pub(super) fn implicit_protocol_call(
        &mut self,
        role: verum_common::well_known_types::WellKnownProtocol,
        name: &str,
        receiver: &Type,
        site: Span,
    ) -> Option<CallObligation> {
        use verum_ast::decl::{FunctionParamKind as Param, ImplItemKind};
        if !receiver.free_vars().is_empty() || self.contains_unresolved_projection(receiver) {
            return None;
        }
        self.load_source_operator_implementation(receiver, role, site)
            .ok()?;
        let protocol = Self::text_to_path(&self.source_operator_name(role)?);
        let (owner, implementation, member) = {
            let protocols = self.protocol_checker.read();
            let selected = protocols
                .find_impl_for_instantiation(receiver, &protocol, &[])?
                .0;
            protocols.method_source_for_implementation(selected, &name.into())?
        };
        let source = self.callable_source_module(&owner)?;
        let mut matches = source.module().items.iter().enumerate().filter(|(_, item)| {
            self.cfg_evaluator.should_include(&item.attributes)
                && matches!(&item.kind, ItemKind::Impl(block) if block == implementation.as_ref())
        });
        let (item, _) = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        let ImplItemKind::Function(declaration) = &implementation.items.get(member)?.kind else {
            return None;
        };
        let [parameter] = declaration.params.as_slice() else {
            return None;
        };
        let receiver = match parameter.kind {
            Param::SelfValue | Param::SelfValueMut | Param::SelfOwn | Param::SelfOwnMut => {
                receiver.clone()
            }
            Param::SelfRef => Type::reference(false, receiver.clone()),
            Param::SelfRefMut => Type::reference(true, receiver.clone()),
            _ => return None,
        };
        let instance = CallInstance {
            parameters: List::new(),
            environments: List::new(),
            result: None,
            receiver: Some(receiver),
        };
        Some(CallObligation {
            span: site,
            target: (owner, Shared::new(declaration.clone())),
            source: SourceFunction {
                source,
                item,
                member: Some(member),
            },
            instance,
            retire_result: false,
        })
    }
}
