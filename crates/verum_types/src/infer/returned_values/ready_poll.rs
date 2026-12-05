use super::{TypeChecker, declared_tuple_variant_owner, is_empty_source_variant, unparen, variant_constructor};
use crate::Type;
use crate::infer::callable_properties::{MAX_SOURCE_CALL_STEPS, has_explicit_source_semantics};
use verum_ast::{
    Expr, ExprKind, FunctionBody, FunctionDecl, FunctionParamKind, PathSegment, PatternKind,
    StmtKind, VariantPatternData,
};
use verum_common::{Map, Shared, Text};

fn name(expr: &Expr) -> Option<&Text> {
    let ExprKind::Path(path) = &unparen(expr).kind else { return None };
    Some(&path.as_ident()?.name)
}

fn on_self(expr: &Expr) -> bool {
    matches!(&unparen(expr).kind, ExprKind::Path(path) if matches!(path.segments.as_slice(), [PathSegment::SelfValue]))
}

fn parameter(param: &verum_ast::FunctionParam) -> Option<&Text> {
    let FunctionParamKind::Regular { pattern, default_value: None, .. } = &param.kind else { return None };
    let PatternKind::Ident {name, mutable: false, by_ref: false, subpattern: None} = &pattern.kind else { return None };
    Some(&name.name)
}

impl TypeChecker {
    /// The first phase has already moved its result before a pending arm
    /// observes the notification. Only an owned value may enter registration.
    pub(in crate::infer) fn poll_moves_ready_payload(&mut self, method: &FunctionDecl, subject: &Type, result: &Type) -> bool {
        self.check_ready_poll(method, subject, result).is_some()
    }

    fn check_ready_poll(&mut self, method: &FunctionDecl, subject: &Type, result: &Type) -> Option<()> {
        let [_, context] = method.params.as_slice() else { return None };
        let context = parameter(context)?;
        let FunctionBody::Block(body) = method.body.as_ref()? else { return None };
        if !body.stmts.is_empty() { return None; }
        let ExprKind::Match { expr: step, arms } = &unparen(body.expr.as_deref()?).kind else { return None };
        let ExprKind::MethodCall {receiver, args, type_args, ..} = &unparen(step).kind else { return None };
        if !on_self(receiver) || !args.is_empty() || !type_args.is_empty() || arms.len() != 2 { return None; }
        let (owner, _) = self.conversion_nominal_head(result)?;
        let mut carried = false;
        let mut pending = None;
        for arm in arms {
            if !arm.attributes.is_empty() || arm.guard.is_some() || arm.with_clause.is_some() { return None; }
            let PatternKind::Variant { path, data } = &arm.pattern.kind else { return None };
            let mut path = path.clone();
            let PathSegment::Name(case) = path.segments.pop()? else { return None };
            let count = usize::from(data.is_some());
            if declared_tuple_variant_owner(self, &self.path_to_string(&path), &case.name, count)? != owner { return None; }
            match (case.name.as_str(), data) {
                ("Ready", Some(VariantPatternData::Tuple(fields))) => {
                    let [field] = fields.as_slice() else { return None };
                    let PatternKind::Ident {name: field, mutable: false, by_ref: false, subpattern: None} = &field.kind else { return None };
                    let ExprKind::MethodCall {receiver, method: constructor, args, type_args} = &unparen(&arm.body).kind else { return None };
                    let [value] = args.as_slice() else { return None };
                    if carried || name(value)? != &field.name || !type_args.is_empty() || constructor.name != case.name
                        || variant_constructor(self, receiver, &constructor.name, 1, &Map::new())? != owner
                    { return None; }
                    carried = true;
                }
                ("Pending", None) => {
                    let ExprKind::Block(block) = &unparen(&arm.body).kind else { return None };
                    let [statement] = block.stmts.as_slice() else { return None };
                    let StmtKind::Expr {expr: register, ..} = &statement.kind else { return None };
                    if !statement.attributes.is_empty() || !is_empty_source_variant(self, block.expr.as_deref()?, result)
                        || pending.replace(register).is_some() { return None; }
                }
                _ => return None,
            }
        }
        if !carried || !self.selected_ready_receiver_payload(step, subject, result) { return None; }
        self.scoped_poll_registration(pending?, subject, context)
    }

    fn scoped_poll_registration(&mut self, register: &Expr, subject: &Type, context: &Text) -> Option<()> {
        let ExprKind::MethodCall {receiver, args, type_args, ..} = &unparen(register).kind else { return None };
        let [notification] = args.as_slice() else { return None };
        if !on_self(receiver) || !type_args.is_empty() { return None; }
        let Type::Function {params, return_type, contexts, ..} = self.type_registry.lookup_call_target(register.span)? else { return None };
        let [wake_type] = params.as_slice() else { return None };
        let wake_type = wake_type.clone();
        if **return_type != Type::Unit || contexts.as_ref().is_some_and(|c| !c.is_empty())
            || self.is_reference_type(&wake_type) || !self.owned_poll_notification(notification, context, &wake_type)
        { return None; }
        let (_, selected) = self.type_registry.callable_declaration(register.span)?;
        let [input, wake] = selected.params.as_slice() else { return None };
        if !matches!(input.kind, FunctionParamKind::SelfRefMut) || !selected.generics.is_empty()
            || !has_explicit_source_semantics(selected) { return None; }
        let wake = parameter(wake)?;
        let FunctionBody::Block(body) = selected.body.as_ref()? else { return None };
        let [handoff, restore] = body.stmts.as_slice() else { return None };
        if body.expr.is_some() { return None; }
        let (next, transfer) = super::scoped_observers::plain_local(handoff)?;
        let (empty_binding, replace) = super::scoped_observers::plain_local(restore)?;
        if next == empty_binding || next == wake { return None; }
        let ExprKind::Call {func, args, ..} = &unparen(transfer).kind else { return None };
        let [exchange, owned_wake] = args.as_slice() else { return None };
        if !matches!(unparen(func).kind, ExprKind::Path(_)) || name(owned_wake)? != wake { return None; }
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        let checker = self.checked_projection_owner(register.span, &graph, &mut remaining, false)?;
        let (removed, empty) = super::ready_payload::exchanged_field(&checker, exchange)?;
        let (restored, incoming) = super::ready_payload::exchanged_field(&checker, replace)?;
        if removed != restored || name(incoming)? != next { return None; }
        let fields = self.resolve_to_record_type(subject)?;
        if fields.len() != 1 || !fields.contains_key(removed) { return None; }
        let Type::Function {params, return_type, contexts, ..} = checker.type_registry.explicit_input_target(transfer.span)? else { return None };
        let [state, notification] = params.as_slice() else { return None };
        if checker.is_reference_type(state) || !checker.types_equivalent(state, return_type)
            || !checker.types_equivalent(notification, &wake_type)
            || !is_empty_source_variant(&checker, empty, state)
            || contexts.as_ref().is_some_and(|c| !c.is_empty())
            || !checker.selected_free_body_is_checked(transfer.span, &graph, &mut remaining) { return None; }
        Some(())
    }

    fn owned_poll_notification(&mut self, value: &Expr, context: &Text, ty: &Type) -> bool {
        // A direct scalar read passes no address into either frame. A user
        // conversion or an implicitly invoked Deref can select another place.
        if matches!(&unparen(value).kind, ExprKind::Field {expr, ..} if name(expr) == Some(context)
            && !self.deref_adjustments.contains_key(&value.span)
            && (matches!(ty, Type::Int | Type::Bool | Type::Char | Type::Float) || self.has_registered_scalar_storage(ty)))
        { return true; }
        let ExprKind::MethodCall { receiver: handle, args, type_args, .. } = &unparen(value).kind else { return false };
        let ExprKind::MethodCall { receiver: clock, args: inputs, type_args: generics, .. } = &unparen(handle).kind else { return false };
        if !args.is_empty() || !inputs.is_empty() || !type_args.is_empty() || !generics.is_empty()
            || name(clock) != Some(context) { return false; }
        let Some(Type::Reference { mutable: false, inner }) = self.type_registry.declared_receiver(handle.span) else { return false };
        let Some(Type::Function {params, return_type, contexts, ..}) = self.type_registry.lookup_call_target(handle.span) else { return false };
        if !params.is_empty() || contexts.as_ref().is_some_and(|c| !c.is_empty())
            || !matches!(&**return_type, Type::Reference {mutable: false, inner} if self.types_equivalent(inner, ty))
            || super::scoped_observers::stored_field(self, handle.span, return_type, inner).is_none()
        { return false; }
        self.retains_owned_waker(value.span, ty)
    }
}
