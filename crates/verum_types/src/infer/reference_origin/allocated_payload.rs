//! Prove the payload bound of an allocation initialized before publication.
//! Caller observations supply all loans, including those in closure captures.
//! A pointer's nominal type alone does not establish what was written to it.
use super::{TypeChecker, unparen};
use crate::infer::callable_properties::{
    MAX_SOURCE_CALL_STEPS, has_explicit_source_semantics, intrinsic_operation_name,
};
use crate::ty::{RecordReceiver, Type};
use verum_ast::{Expr, ExprKind, FunctionBody, FunctionParamKind, Pattern, PatternKind, Span, StmtKind, VariantPatternData};
use verum_ast::expr::TypeProperty;
use verum_common::{List, Map, Set, Shared, Text};
use verum_common::well_known_types::WellKnownType;
use verum_vbc::intrinsics::{lookup_intrinsic, registry::{CodegenStrategy, InlineSequenceId}};

fn binding(pattern: &Pattern) -> Option<&Text> {
    let PatternKind::Ident { name, mutable: false, by_ref: false, subpattern: None } = &pattern.kind else { return None };
    Some(&name.name)
}

fn variable(value: &Expr) -> Option<&Text> {
    let ExprKind::Path(path) = &unparen(value).kind else { return None };
    Some(&path.as_ident()?.name)
}

fn field_input(field: &verum_ast::expr::FieldInit) -> Option<&Text> {
    match &field.value {
        Some(value) => variable(value),
        None => Some(&field.name.name),
    }
}

/// A raw store uses the typed pointer published in the handle. Shared slot
/// initialization uses the same allocation base cast to the payload type.
enum StoreAddress<'a> {
    Published(&'a Text),
    SharedBase(&'a Text),
}

// A diverging branch cannot construct another result. Check its operands as
// well: evaluating a nested return or residual could bypass the store.
fn terminal_argument(expression: &Expr) -> bool {
    match &unparen(expression).kind {
        ExprKind::Literal(_) | ExprKind::Path(_) => true,
        ExprKind::InterpolatedString { exprs, .. } => exprs.len() <= MAX_SOURCE_CALL_STEPS && exprs.iter().all(|inner| {
            matches!(&unparen(inner).kind, ExprKind::MethodCall { receiver, args, .. }
                if args.is_empty() && variable(receiver).is_some())
        }),
        _ => false,
    }
}

impl TypeChecker {
    /// Recover the allocated address through the success arm of the selected
    /// registry operation. Every continuing arm must return its untouched tuple.
    fn checked_allocation(&self, value: &Expr, dimensions: &Map<Text, TypeProperty>) -> Option<()> {
        let ExprKind::Match { expr, arms } = &unparen(value).kind else { return None };
        let ExprKind::Call { func, args, .. } = &unparen(expr).kind else { return None };
        let (_, allocator) = self.type_registry.callable_declaration(expr.span)?;
        let name = crate::core_pipeline::extract_intrinsic_name(allocator)?;
        if allocator.body.is_some() || !allocator.contexts.is_empty() || !matches!(unparen(func).kind, ExprKind::Path(_))
            || !matches!(lookup_intrinsic(&name)?.intrinsic.strategy,
                CodegenStrategy::InlineSequence(InlineSequenceId::CbgrAlloc | InlineSequenceId::CbgrAllocZeroed))
            || args.len() != 2
            || dimensions.get(variable(&args[0])?) != Some(&TypeProperty::Size)
            || dimensions.get(variable(&args[1])?) != Some(&TypeProperty::Alignment)
            || arms.len() != 2
        {
            return None;
        }
        let mut success = false;
        for arm in arms {
            if arm.guard.is_some() || arm.with_clause.is_some() || !arm.attributes.is_empty() { return None; }
            let PatternKind::Variant { data: Some(VariantPatternData::Tuple(parts)), .. } = &arm.pattern.kind
                else { return None };
            let [part] = parts.as_slice() else { return None };
            let name = binding(part)?;
            if variable(&arm.body) == Some(name) && !success {
                success = true;
            } else {
                let ExprKind::Call { func, args, .. } = &unparen(&arm.body).kind else { return None };
                if !matches!(unparen(func).kind, ExprKind::Path(_))
                    || args.len() > MAX_SOURCE_CALL_STEPS || !args.iter().all(terminal_argument)
                    || !self.is_never_type(self.type_registry.lookup_expr(arm.body.span)?)
                {
                    return None;
                }
            }
        }
        success.then_some(())
    }

    /// The caller and the implementation must agree on one owned argument,
    /// its exact storage element and the declaration of the resulting handle.
    pub(super) fn initialized_allocation_origins(
        &self, site: Span, result: &Type, args: &[Expr],
    ) -> Option<List<RecordReceiver>> {
        let [arg] = args else { return None };
        if self.source_type_registration.checking_callable_evidence
            || self.deref_adjustments.contains_key(&arg.span)
            || !self.observed_known_owned_payload(arg)
        {
            return None;
        }
        let result = self.unifier.apply(result);
        let (name, [element]) = self.conversion_nominal_head(&result)? else { return None };
        let (owner, constructor) = self.type_registry.callable_declaration(site)?;
        let Type::Function { params, contexts, .. } = self.type_registry.explicit_input_target(site)? else { return None };
        let [input] = params.as_slice() else { return None };
        let [parameter] = constructor.params.as_slice() else { return None };
        let carrier = self.declared_runtime_storage_carrier(&name)?;
        if !carrier.is_smart_pointer()
            || name.rsplit_once('.')?.0 != owner.as_str()
            || !has_explicit_source_semantics(constructor) || !parameter.attributes.is_empty()
            || contexts.as_ref().is_some_and(|scope| !scope.is_empty())
            || !self.types_equivalent(element, &self.unifier.apply(input))
            || !self.types_equivalent(element, &self.observed_operand_type(arg)?)
        {
            return None;
        }
        let FunctionParamKind::Regular { pattern, default_value: None, .. } = &parameter.kind else { return None };
        let formal = binding(pattern)?;
        let FunctionBody::Block(block) = constructor.body.as_ref()? else { return None };
        let (last, prefix) = block.stmts.split_last()?;
        let StmtKind::Expr { expr, .. } = &last.kind else { return None };
        let ExprKind::Unsafe(write) = &unparen(expr).kind else { return None };
        let ([statement], None) = (write.stmts.as_slice(), write.expr.as_ref()) else { return None };
        let StmtKind::Expr { expr: store, .. } = &statement.kind else { return None };
        let ExprKind::Record { fields, base: None, .. } = &unparen(block.expr.as_deref()?).kind else { return None };
        if !last.attributes.is_empty() || !statement.attributes.is_empty() { return None; }
        let mut budget = MAX_SOURCE_CALL_STEPS.checked_sub(prefix.len())?.checked_sub(fields.len())?;
        let graph = Shared::new(parking_lot::RwLock::new(self.module_registry.read().clone()));
        let checked = self.checked_projection_owner(site, &graph, &mut budget, false)?;
        let adjusted = |value: &Expr| checked.deref_adjustments.contains_key(&value.span);
        let (destination, stored) = match &store.kind {
            ExprKind::Call { func, args, .. } if matches!(func.kind, ExprKind::Path(_)) && args.len() == 2 => {
                let (operation, order) = checked.direct_slot_operation(store.span, 2)?;
                let [pointer, payload] = order.as_slice() else { return None };
                if !operation.is_raw_pointer_store() || args.iter().any(adjusted) { return None; }
                (StoreAddress::Published(variable(args.get(*pointer)?)?), variable(args.get(*payload)?)?)
            }
            ExprKind::MetaFunction { name, args, parenthesized: true } if carrier == WellKnownType::Shared => {
                let [_, slot, payload] = args.as_slice() else { return None };
                let op = intrinsic_operation_name(name.as_str(), args)?;
                let ExprKind::Cast { expr: base, .. } = &unparen(slot).kind else { return None };
                if !matches!(lookup_intrinsic(&op)?.intrinsic.strategy,
                    CodegenStrategy::InlineSequence(InlineSequenceId::SharedSlotInit))
                    || adjusted(slot) || adjusted(base) || adjusted(payload) || variable(payload)? != formal
                {
                    return None;
                }
                (StoreAddress::SharedBase(variable(base)?), formal)
            }
            _ => return None,
        };
        let mut names = Set::new();
        names.insert(formal.clone());
        let mut dimensions = Map::new();
        let mut metadata = Set::new();
        let mut address = None;
        let mut typed = None;
        let mut enclosed = stored == formal;
        for statement in prefix {
            if !statement.attributes.is_empty() { return None; }
            let StmtKind::Let { pattern, ty: None, value: Some(value) } = &statement.kind else { return None };
            if let PatternKind::Tuple(parts) = &pattern.kind {
                let [raw, generation, epoch] = parts.as_slice() else { return None };
                if address.is_some() { return None; }
                checked.checked_allocation(value, &dimensions)?;
                for part in parts {
                    if !names.insert(binding(part)?.clone()) { return None; }
                }
                address = Some(binding(raw)?);
                metadata.insert(binding(generation)?.clone());
                metadata.insert(binding(epoch)?.clone());
                continue;
            }
            let id = binding(pattern)?;
            if !names.insert(id.clone()) { return None; }
            match &unparen(value).kind {
                ExprKind::Record { fields, base: None, .. } if id == stored => {
                    budget = budget.checked_sub(fields.len())?;
                    for field in fields {
                        if !field.attributes.is_empty() { return None; }
                        if field_input(field) == Some(formal) && !enclosed {
                            enclosed = true;
                        } else if !field.value.as_ref().is_some_and(|value| matches!(value.kind,
                            ExprKind::Literal(verum_ast::Literal { kind: verum_ast::LiteralKind::Int(_), .. }))) {
                            return None;
                        }
                    }
                }
                ExprKind::TypeProperty { property: property @ (TypeProperty::Size | TypeProperty::Alignment), .. } => {
                    dimensions.insert(id.clone(), *property);
                }
                ExprKind::Cast { expr, .. } if typed.is_none() && variable(expr)? == address? => {
                    match destination {
                        StoreAddress::Published(pointer) if pointer == id => {}
                        StoreAddress::SharedBase(base) if base == address? => {}
                        _ => return None,
                    }
                    typed = Some(id);
                }
                _ => return None,
            }
        }
        if !enclosed { return None; }
        let pointer = typed?;
        let mut published = false;
        for field in fields {
            if !field.attributes.is_empty() { return None; }
            let value = field_input(field)?;
            if value == pointer && !published {
                published = true;
            } else if !metadata.remove(value) {
                return None;
            }
        }
        if !published || !metadata.is_empty() { return None; }
        self.observed_operand_origins(arg)
    }
}
