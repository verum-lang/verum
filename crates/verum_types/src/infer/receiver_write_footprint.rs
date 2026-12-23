//! Identify the stored reference slots a selected method can overwrite.
//! A reborrow of a referent leaves its slot intact. A call receiving the
//! whole exclusive receiver must supply its own checked write footprint.
#[path = "receiver_write_footprint/reborrow.rs"]
mod reborrow;
#[path = "receiver_write_footprint/independent.rs"]
mod independent;
#[path = "receiver_write_footprint/slot_borrow.rs"]
mod slot_borrow;
#[path = "receiver_write_footprint/sum_reborrow.rs"]
mod sum_reborrow;

use super::*;
use verum_ast::expr::{ArrayExpr, ConditionKind, UnOp};
use verum_ast::pattern::VariantPatternData;
use verum_ast::{Block, FunctionBody, PathSegment, StmtKind, TypeDeclBody, TypeKind};

/// Write-footprint classification of a value's selected destructors (T4327).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::infer) enum DropWriteFootprint {
    /// Proved that retiring this value and all owned components cannot write
    /// any stored loan through any carried writable borrow.
    NoLoanWrites,
    /// Retiring this value may execute a destructor that stores a loan through
    /// a carried writable borrow (or cleanup/Drop bodies could not be proved
    /// loan-write-free).
    MayWriteLoans,
}

fn is_receiver(value: &Expr) -> bool {
    matches!(&value.kind, ExprKind::Path(path) if matches!(path.segments.as_slice(), [PathSegment::SelfValue]))
}

fn rooted_in_receiver(mut value: &Expr) -> bool {
    loop {
        match &value.kind {
            ExprKind::Field { expr, .. }
            | ExprKind::TupleIndex { expr, .. }
            | ExprKind::Index { expr, .. }
            | ExprKind::Paren(expr) => value = expr,
            _ => return is_receiver(value),
        }
    }
}

enum BodyNode<'a> {
    Expression(&'a Expr),
    Block(&'a Block),
    Pattern(&'a Pattern),
}

// These expressions only group other operations. Both write proofs must
// visit every branch and its bindings within the same source budget.
fn queue_body_structure<'a>(value: &'a Expr, pending: &mut List<BodyNode<'a>>, remaining: usize) -> Option<bool> {
    use BodyNode::{Block as Body, Expression as Value, Pattern as Binding};
    match &value.kind {
        ExprKind::Array(ArrayExpr::Repeat { value, count }) => {
            pending.extend([Value(value), Value(count)])
        }
        ExprKind::Tuple(parts) | ExprKind::Array(ArrayExpr::List(parts))
            if parts.len() <= remaining =>
        {
            pending.extend(parts.iter().map(Value))
        }
        ExprKind::Range { start, end, .. } => {
            pending.extend(start.as_deref().map(Value));
            pending.extend(end.as_deref().map(Value));
        }
        ExprKind::Block(block) => pending.push(Body(block)),
        ExprKind::If {
            condition,
            then_branch,
            else_branch,
        } if condition.conditions.len() <= remaining => {
            for condition in &condition.conditions {
                let ConditionKind::Expr(test) = condition else {
                    return None;
                };
                pending.push(Value(test));
            }
            pending.push(Body(then_branch));
            pending.extend(else_branch.as_deref().map(Value));
        }
        ExprKind::Match { expr, arms } if arms.len() <= remaining => {
            pending.push(Value(expr));
            for arm in arms {
                if !arm.attributes.is_empty() || arm.with_clause.is_some() {
                    return None;
                }
                pending.extend([Binding(&arm.pattern), Value(&arm.body)]);
                pending.extend(arm.guard.as_deref().map(Value));
            }
        }
        ExprKind::Loop {
            body, invariants, ..
        } if invariants.is_empty() => pending.push(Body(body)),
        ExprKind::While {
            condition,
            body,
            invariants,
            decreases,
            ..
        } if invariants.is_empty() && decreases.is_empty() => {
            pending.extend([Value(condition), Body(body)])
        }
        ExprKind::For {
            iter,
            body,
            pattern,
            invariants,
            decreases,
            ..
        } if invariants.is_empty()
            && decreases.is_empty()
            && !rooted_in_receiver(iter) =>
        {
            pending.extend([Value(iter), Body(body), Binding(pattern)])
        }
        _ => return Some(false),
    }
    Some(true)
}

fn queue_body_pattern<'a>(pattern: &'a Pattern, forbidden: Option<&Text>, pending: &mut List<BodyNode<'a>>, remaining: usize) -> Option<()> {
    use BodyNode::Pattern as Binding;
    match &pattern.kind {
        PatternKind::Ident { name, .. }
            if forbidden.is_some_and(|input| input == &name.name) =>
        {
            return None;
        }
        PatternKind::Wildcard
        | PatternKind::Literal(_)
        | PatternKind::Ident {
            by_ref: false,
            subpattern: None,
            ..
        } => (),
        PatternKind::Tuple(parts)
        | PatternKind::Variant {
            data: Some(VariantPatternData::Tuple(parts)),
            ..
        } if parts.len() <= remaining => pending.extend(parts.iter().map(Binding)),
        PatternKind::Variant { data: None, .. } => (),
        _ => return None,
    }
    Some(())
}

#[derive(Default)]
pub(in crate::infer) struct ReceiverProofs {
    prepared: Option<PreparedReceiver>,
    pub(in crate::infer) projection: Option<CheckedProjection>,
}

impl std::fmt::Debug for ReceiverProofs {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ReceiverProofs")
            .field("prepared", &self.prepared.is_some())
            .finish()
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ReceiverOperation {
    Ordinary,
    TransferElement,
    ReborrowClosedStorage,
    BorrowSlot,
    ReadGuard,
    PreserveSumPayload,
    ReborrowSumPayload,
}

struct PreparedReceiver {
    source: CallableSource,
    checker: Heap<TypeChecker>,
    last_checked: Option<SourceFunction>,
    checked_transforms: Map<usize, SourceFunction>,
    reusable: bool,
}

// An implementation can be checked in a module that cannot name the
// caller's model of a generic parameter. Only the original receiver's
// exact field can use storage evidence from the call site.
struct CallerReceiver<'a> {
    checker: &'a mut TypeChecker,
    receiver: &'a Type,
    span: Span,
}

impl CallerReceiver<'_> {
    fn closed_field(&mut self, receiver: &Type, name: &Text, expected: &Type) -> bool {
        if !self.checker.types_equivalent(receiver, self.receiver)
            || !self.checker.protocol_dispatch_type_is_known(receiver)
        {
            return false;
        }
        let Some(actual) = self.checker.lookup_field_type(self.receiver, name) else {
            return false;
        };
        self.checker.types_equivalent(&actual, expected)
            && self.checker.closed_write_storage(&actual, self.span)
    }
}

pub(in crate::infer) enum ReceiverLoanWrites {
    Fields(List<Text>),
    ArgumentFields(List<ReceiverFieldInput>),
    StoreElement,
}

pub(in crate::infer) struct ReceiverFieldInput {
    pub field: Text,
    pub input: usize,
    /// The selected single-payload data constructor's operand and result.
    pub construction: Option<(Type, Type)>,
}

impl TypeChecker {
    /// A setter can store a shared input directly or inside a checked data
    /// constructor. Disposing of the previous field must not run user code.
    /// Keep writes in source order so repeated writes to one slot are bounded.
    fn direct_field_inputs(
        &mut self,
        receiver: &Type,
        declaration: &FunctionDecl,
        remaining: usize,
    ) -> Option<List<ReceiverFieldInput>> {
        let FunctionBody::Block(body) = declaration.body.as_ref()? else {
            return None;
        };
        let (target, inputs) = declaration.params.split_first()?;
        if !matches!(target.kind, verum_ast::FunctionParamKind::SelfRefMut)
            || !target.attributes.is_empty()
            || inputs.is_empty()
            || body.expr.is_some()
            || body.stmts.is_empty()
        {
            return None;
        }
        if inputs.len().checked_add(body.stmts.len())? > remaining {
            return None;
        }
        let mut positions = Map::new();
        for (index, input) in inputs.iter().enumerate() {
            let verum_ast::FunctionParamKind::Regular {
                pattern,
                ty,
                default_value: None,
            } = &input.kind
            else {
                return None;
            };
            let PatternKind::Ident {
                name,
                mutable: false,
                by_ref: false,
                subpattern: None,
            } = &pattern.kind
            else {
                return None;
            };
            if !input.attributes.is_empty()
                || !matches!(ty.kind, TypeKind::Reference { mutable: false, .. })
                || positions.insert(name.name.clone(), index).is_some()
            {
                return None;
            }
        }
        let fields = self.resolve_to_record_type(receiver)?;
        let mut transfers = List::new();
        for statement in &body.stmts {
            let StmtKind::Expr { expr, .. } = &statement.kind else {
                return None;
            };
            let ExprKind::Binary {
                op: verum_ast::BinOp::Assign,
                left,
                right,
            } = &expr.kind
            else {
                return None;
            };
            let ExprKind::Field {
                expr: target,
                field,
            } = &left.kind
            else {
                return None;
            };
            if !statement.attributes.is_empty()
                || !is_receiver(target)
                || self.deref_adjustments.contains_key(&target.span)
                || self.deref_adjustments.contains_key(&left.span)
            {
                return None;
            }
            let storage = fields.get(&field.name)?;
            let (argument, construction) = match &right.kind {
                ExprKind::Path(_) if matches!(storage, Type::Reference { mutable: false, .. }) => {
                    (right.as_ref(), None)
                }
                ExprKind::Call { func, args, .. }
                | ExprKind::MethodCall {
                    receiver: func,
                    args,
                    ..
                } if matches!(func.kind, ExprKind::Path(_)) => {
                    if !self.footprint_cleanup(storage, left.span) {
                        return None;
                    }
                    let result = self.type_registry.constructed_value(right.span)?;
                    let Type::Function { params, .. } =
                        self.type_registry.lookup_call_target(right.span)?
                    else {
                        return None;
                    };
                    let ([argument], [payload]) = (args.as_slice(), params.as_slice()) else {
                        return None;
                    };
                    if !self.types_equivalent(storage, result)
                        || !self.types_equivalent(
                            self.type_registry.lookup_expr(argument.span)?,
                            payload,
                        )
                        || self.deref_adjustments.contains_key(&argument.span)
                    {
                        return None;
                    }
                    (argument, Some((payload.clone(), result.clone())))
                }
                _ => return None,
            };
            let ExprKind::Path(path) = &argument.kind else {
                return None;
            };
            let index = *positions.get(&path.as_ident()?.name)?;
            transfers.push(ReceiverFieldInput {
                field: field.name.clone(),
                input: index,
                construction,
            });
        }
        Some(transfers)
    }
}

impl TypeChecker {
    pub(in crate::infer) fn unary_input_writes_are_bounded(
        &mut self,
        receiver: &Type,
        function: &FunctionDecl,
    ) -> bool {
        use verum_ast::source_signature::unary_mutator;
        if !unary_mutator(function) || !super::has_explicit_source_semantics(function) {
            return false;
        }
        let Some((owner, _)) = self.conversion_nominal_head(receiver) else {
            return false;
        };
        // A registered storage operation may execute without a Verum body.
        if self.declared_runtime_storage_carrier(&owner).is_some() {
            return false;
        }
        if self
            .direct_field_inputs(receiver, function, MAX_SOURCE_CALL_STEPS)
            .is_some()
        {
            return true;
        }
        let [_, input] = function.params.as_slice() else {
            return false;
        };
        let verum_ast::FunctionParamKind::Regular { pattern, ty, .. } = &input.kind else {
            return false;
        };
        let PatternKind::Ident {
            name,
            by_ref: false,
            subpattern: None,
            ..
        } = &pattern.kind
        else {
            return false;
        };
        let Ok(input_type) = self.declared_type(ty) else {
            return false;
        };
        if !self.footprint_cleanup(&input_type, input.span) {
            return false;
        }
        let Some(FunctionBody::Block(body)) = &function.body else {
            return false;
        };
        if body.expr.is_none() && body.stmts.is_empty() {
            return true;
        }
        // Every operation is an assignment to an inline scalar and reads either
        // the source parameter or a literal. The ordinary expression checker
        // distinguishes primitive compound assignments from protocol operators.
        if !self.forwarding_scalar(&input_type) || body.stmts.len() >= MAX_SOURCE_CALL_STEPS {
            return false;
        }
        let statements = body
            .stmts
            .iter()
            .map(|statement| match &statement.kind {
                StmtKind::Expr { expr, .. } if statement.attributes.is_empty() => Some(expr),
                _ => None,
            })
            .chain(body.expr.iter().map(|value| Some(value.as_ref())));
        for expression in statements {
            let Some(expression) = expression else {
                return false;
            };
            let ExprKind::Binary { op, left, right } = &expression.kind else {
                return false;
            };
            let ExprKind::Field { expr: base, field } = &left.kind else {
                return false;
            };
            if !op.is_assignment()
                || !is_receiver(base)
                || self.deref_adjustments.contains_key(&base.span)
                || self.deref_adjustments.contains_key(&left.span)
                || self.deref_adjustments.contains_key(&right.span)
            {
                return false;
            }
            if !matches!(op, verum_ast::BinOp::Assign)
                && self
                    .source_type_registration
                    .scalar_binary_operands
                    .get(&expression.span)
                    != Some(&true)
            {
                return false;
            }
            let Some(storage) = self.lookup_field_type(receiver, &field.name) else {
                return false;
            };
            let Some(value) = self.type_registry.lookup_expr(right.span) else {
                return false;
            };
            if !self.forwarding_scalar(&storage) || !self.types_equivalent(&storage, value) {
                return false;
            }
            match &right.kind {
                ExprKind::Path(path)
                    if path.as_ident().is_some_and(|id| id.name == name.name)
                        && self.types_equivalent(value, &input_type) =>
                {
                    ()
                }
                ExprKind::Literal(_) => (),
                _ => return false,
            }
        }
        true
    }

    pub(in crate::infer) fn borrows_owned_receiver_storage(&mut self, span: Span) -> bool {
        if self.returns_unmodified_receiver_field(span) {
            return true;
        }
        self.borrows_validated_storage_slot(span)
    }

    pub(in crate::infer) fn borrows_validated_storage_slot(&mut self, span: Span) -> bool {
        self.type_registry.callable_declaration(span)
            .is_some_and(|(_, declaration)| slot_borrow::projection(declaration).is_some())
            && matches!(self.selected_receiver_loan_writes(span),
                Some(ReceiverLoanWrites::Fields(writes)) if writes.is_empty())
    }

    /// A closed result needs no returned-value origin. Its selected mutable
    /// member must still leave the receiver's stored loans within their bounds.
    pub(in crate::infer) fn borrowed_member_preserves_slots(
        &mut self,
        receiver: &Type,
        protocol: &Text,
        name: &Text,
        span: Span,
        graph: &Shared<parking_lot::RwLock<verum_modules::ModuleRegistry>>,
        remaining: &mut usize,
    ) -> Option<()> {
        let (owner, implementation, index) = {
            let protocols = self.protocol_checker.read();
            let (selected, _) = protocols.find_impl_for_instantiation(
                receiver,
                &Self::text_to_path(protocol),
                &[],
            )?;
            protocols.method_source_for_implementation(selected, name)?
        };
        let source = self.callable_source_module(&owner)?;
        *remaining = remaining.checked_sub(
            source
                .module()
                .items
                .len()
                .checked_add(implementation.items.len())?,
        )?;
        let verum_ast::decl::ImplItemKind::Function(function) =
            &implementation.items.get(index)?.kind
        else {
            return None;
        };
        if !has_explicit_source_semantics(function)
            || !function.generics.is_empty()
            || !matches!(function.params.as_slice(), [p] if matches!(p.kind, FunctionParamKind::SelfRefMut))
        {
            return None;
        }
        let mut checker = self.prepare_callable_evidence(&owner, source.module(), graph)?;
        let observation = Shared::new(crate::context::ReceiverPayloadWrites::default());
        checker.source_type_registration.receiver_payload_writes =
            Some((function.params[0].span, observation.clone()));
        checker
            .check_selected_impl_member(&implementation, function)
            .ok()?;
        if !checker.take_deferred_errors().is_empty()
            || !checker.diagnostic_sources().is_empty()
            || checker.diagnostics().iter().any(|e| e.is_error())
            || !observation.preserves_bounds()
        {
            return None;
        }
        let mut writes = List::new();
        let mut transforms = List::new();
        let mut caller = CallerReceiver {
            checker: self,
            receiver,
            span,
        };
        let nested = checker.receiver_body_footprint(
            receiver,
            function,
            remaining,
            &mut writes,
            None,
            &mut transforms,
            &mut caller,
        )?;
        (writes.is_empty() && nested.is_empty() && transforms.is_empty()).then_some(())
    }

    pub(in crate::infer) fn selected_receiver_loan_writes(
        &mut self,
        span: Span,
    ) -> Option<ReceiverLoanWrites> {
        // The synchrony worklist owns its nested calls. Opening another
        // module checker here would re-enter declaration preparation from
        // inside an already nested body. Without an independent receiver
        // proof the ordinary call rule must retain all possible writes.
        // Consuming-result discovery has its own receiver worklist.
        if self.source_type_registration.nested_callable_calls.is_some()
            || (self.source_type_registration.checking_callable_evidence
                && self.source_type_registration.consume_discovery.is_none())
        {
            return None;
        }
        let Type::Reference {
            mutable: true,
            inner,
        } = self.type_registry.declared_receiver(span)?.clone()
        else {
            return None;
        };
        // Taking a field's address leaves its stored loans intact. The call's
        // result still borrows its receiver, including an indexed receiver.
        if self.preserves_borrowed_receiver_slots(span) {
            return Some(ReceiverLoanWrites::Fields(List::new()));
        }
        let (record, arguments) = self.conversion_nominal_head(&inner)?;
        let sum = match &self.source_type_registration.completed_declaration(&record)?.body {
            TypeDeclBody::Record(_) => false,
            TypeDeclBody::Variant(_) => true,
            _ => return None,
        };
        let carrier = self.declared_runtime_storage_carrier(&record);
        let element_parameter = carrier.is_some()
            && matches!((arguments, self.type_registry.lookup_call_target(span)),
                ([element], Some(Type::Function { params, return_type, .. }))
                    if matches!(params.as_slice(), [input] if self.types_equivalent(element, input))
                        && self.unifier.apply(return_type) == Type::Unit);
        let borrowed_slot = self.type_registry.callable_declaration(span)
            .is_some_and(|(_, declaration)| slot_borrow::projection(declaration).is_some());
        if !sum && carrier.is_none() && !borrowed_slot {
            let fields = self.resolve_to_record_type(&inner)?;
            if !fields.values().any(|field| match field {
                Type::Reference { mutable: true, inner } => matches!(inner.as_ref(), Type::DynProtocol { .. })
                    || !self.may_supply_call_borrow(inner),
                // A managed container can hold aliases while the selected
                // method only changes a disjoint field. Its declared storage
                // qualifies the receiver for the body proof below.
                ty => self.carries_stored_loan(ty)
                    && (!self.may_store_writable_reference(ty) || self.monomorphic_record_field(ty)
                        || self.conversion_nominal_head(ty).is_some_and(|(owner, _)|
                            self.declared_runtime_storage_carrier(&owner).is_some())),
            }) {
                return None;
            }
        }
        let (owner, source, operation) =
            self.receiver_forwarding_target(span, &inner, element_parameter)?;
        if sum && !matches!(operation, ReceiverOperation::PreserveSumPayload | ReceiverOperation::ReborrowSumPayload) { return None; }
        let previous = self
            .source_type_registration
            .receiver_proofs
            .as_mut()
            .and_then(|scope| scope.prepared.take());
        let snapshot = self.module_registry.read().clone();
        let mut prepared = match previous {
            Some(entry) if std::ptr::eq(entry.source.module(), source.source.module())
                && entry.checker.module_registry.read().shares_read_context(&snapshot) => entry,
            _ => {
                let graph = Shared::new(parking_lot::RwLock::new(snapshot.clone()));
                let checker = self.prepare_callable_evidence(&owner, source.source.module(), &graph)?;
                PreparedReceiver {
                    source: source.source.clone(),
                    checker,
                    last_checked: None,
                    checked_transforms: Map::new(),
                    reusable: true,
                }
            }
        };
        let mut caller = CallerReceiver { checker: self, receiver: &inner, span };
        let result = prepared.prove(&owner, &inner, source, element_parameter, operation, &mut caller);
        let current = self.module_registry.read().clone();
        if !snapshot.shares_read_context(&current) {
            return None;
        }
        if prepared.reusable && let Some(scope) = &mut self.source_type_registration.receiver_proofs {
            scope.prepared = Some(prepared);
        }
        result
    }
}

impl PreparedReceiver {
    fn prove(
        &mut self,
        owner: &Text,
        receiver: &Type,
        source: SourceFunction,
        element_parameter: bool,
        operation: ReceiverOperation,
        caller: &mut CallerReceiver<'_>,
    ) -> Option<ReceiverLoanWrites> {
        let mut remaining =
            MAX_SOURCE_CALL_STEPS.checked_sub(source.source.module().items.len())?;
        enum Visit {
            Enter {
                source: SourceFunction,
                operation: ReceiverOperation,
                owner: Text,
                receiver: Type,
                inside_field: bool,
            },
            Leave { source: SourceFunction, inside_field: bool, operation: ReceiverOperation },
        }
        let root = source.identity();
        let mut pending = List::from_single(Visit::Enter {
            source,
            operation,
            owner: owner.clone(),
            receiver: receiver.clone(),
            inside_field: false,
        });
        let mut active = Set::new();
        let mut proved = Map::new();
        let mut writes = List::new();
        let mut stores_element = false;
        let mut transforms = Map::new();
        let mut imported: Option<(Text, Heap<TypeChecker>)> = None;
        while let Some(visit) = pending.pop() {
            remaining = remaining.checked_sub(1)?;
            let (selected, operation, selected_owner, receiver, inside_field) = match visit {
                Visit::Enter { source, operation, owner, receiver, inside_field } => {
                    (source, operation, owner, receiver, inside_field)
                }
                Visit::Leave { source, inside_field, operation } => {
                    active.remove(&source.identity());
                    proved.insert((source.identity(), inside_field, operation), source);
                    continue;
                }
            };
            if proved.contains_key(&(selected.identity(), inside_field, operation)) {
                continue;
            }
            if !active.insert(selected.identity()) {
                return None;
            }
            // Resolve every member in the module that supplied its declaration.
            // The caller's aliases and private names have no authority there.
            let root_module = &selected_owner == owner;
            let checker = if root_module {
                &mut *self.checker
            } else {
                if imported.as_ref().is_none_or(|(owner, _)| owner != &selected_owner) {
                    remaining = remaining.checked_sub(selected.source.module().items.len())?;
                    let checker = self.checker.prepare_callable_evidence(
                        &selected_owner, selected.source.module(), &self.checker.module_registry,
                    )?;
                    imported = Some((selected_owner.clone(), checker));
                }
                imported.as_mut()?.1.as_mut()
            };
            // Only the last checked body still owns every expression receipt
            // in this registry. Generated declarations can share source spans.
            let already_checked = operation != ReceiverOperation::PreserveSumPayload && root_module
                && self.last_checked.as_ref().map(SourceFunction::identity) == Some(selected.identity());
            if !already_checked {
                let item = &selected.source.module().items[selected.item];
                let ItemKind::Impl(implementation) = &item.kind else { return None; };
                remaining = remaining.checked_sub(implementation.items.len())?;
                // A new check binds fresh type variables even for a previously
                // visited method. This private checker needs only this body's
                // expression facts. Keep conflicting sites within that body
                // ambiguous, without combining them with earlier invocations.
                if root_module {
                    self.last_checked = None;
                }
                checker.type_registry.clear();
                checker.deref_adjustments.clear();
                checker.source_type_registration.payload_preserving_assignments.clear();
                // Keep the selected implementation's associated types and
                // witnesses in scope, isolating this method's expression facts.
                let observed = (operation == ReceiverOperation::PreserveSumPayload)
                    .then(|| Shared::new(crate::context::ReceiverPayloadWrites::default()));
                if let Some(writes) = &observed {
                    checker.source_type_registration.receiver_payload_writes =
                        Some((selected.declaration().params.first()?.span, writes.clone()));
                }
                let checked = checker.check_selected_impl_member(implementation, selected.declaration());
                checker.source_type_registration.receiver_payload_writes = None;
                if checked.is_err()
                    || !checker.take_deferred_errors().is_empty()
                    || !checker.diagnostic_sources().is_empty()
                    || checker.diagnostics().iter().any(|d| d.is_error())
                {
                    // A failed body may have left partial inference state.
                    self.reusable = false;
                    return None;
                }
                if observed.is_some_and(|writes| !writes.preserves_bounds()) { return None; }
                if root_module {
                    self.last_checked = Some(selected.clone());
                }
            }
            if selected.identity() == root && operation == ReceiverOperation::Ordinary
                && let Some(transfers) = checker.direct_field_inputs(&receiver, selected.declaration(), remaining)
            {
                return Some(ReceiverLoanWrites::ArgumentFields(transfers));
            }
            let store = if selected.identity() == root && element_parameter {
                let store =
                    checker.unconditional_element_store(selected.declaration(), &mut remaining);
                if operation == ReceiverOperation::TransferElement && store.is_none() {
                    return None;
                }
                stores_element = store.is_some();
                store
            } else {
                None
            };
            if operation == ReceiverOperation::PreserveSumPayload {
                pending.push(Visit::Leave { source: selected, inside_field, operation });
                continue;
            }
            if operation == ReceiverOperation::ReborrowSumPayload {
                checker.check_sum_reborrow(&receiver, selected.declaration(), &mut remaining)?;
                pending.push(Visit::Leave { source: selected, inside_field, operation });
                continue;
            }
            if operation == ReceiverOperation::BorrowSlot {
                let guards = checker.slot_borrow_guards(selected.declaration(), &mut remaining)?;
                pending.push(Visit::Leave { source: selected, inside_field, operation });
                for (site, guard_receiver) in guards {
                    let (guard_owner, guard, _) = checker.receiver_forwarding_target(site, &guard_receiver, false)?;
                    if guard_owner != selected_owner { return None; }
                    pending.push(Visit::Enter { source: guard, owner: guard_owner, receiver: guard_receiver,
                        inside_field, operation: ReceiverOperation::ReadGuard });
                }
                continue;
            }
            if operation == ReceiverOperation::ReadGuard {
                checker.slot_guard_reads_only(selected.declaration(), &mut remaining)?;
                pending.push(Visit::Leave { source: selected, inside_field, operation });
                continue;
            }
            if operation == ReceiverOperation::ReborrowClosedStorage {
                checker.isolated_reborrow_body(selected.declaration(), None, &mut remaining)?;
                pending.push(Visit::Leave { source: selected, inside_field, operation });
                continue;
            }
            if let Some(referent) = checker.dynamic_field_reborrow(&receiver, selected.declaration()) {
                checker.isolated_reborrow_body(selected.declaration(), Some(&referent), &mut remaining)?;
                pending.push(Visit::Leave { source: selected, inside_field, operation });
                continue;
            }
            let mut transform_sites = List::new();
            let mut field_writes = List::new();
            let calls = checker.receiver_body_footprint(
                &receiver,
                selected.declaration(),
                &mut remaining,
                if inside_field { &mut field_writes } else { &mut writes },
                store.as_ref(),
                &mut transform_sites,
                caller,
            )?;
            // A nested slot that can be rebound would need its full projection
            // in the caller's write set. Preserve the existing conservative
            // result until every selected field member preserves all its loans.
            if !field_writes.is_empty() {
                return None;
            }
            for site in transform_sites {
                remaining = remaining.checked_sub(1)?;
                let (owner, function) = checker.type_registry.callable_declaration(site)?;
                let module = checker.callable_source_module(owner)?;
                remaining = remaining.checked_sub(module.module().items.len())?;
                let source = checker.selected_callable_source(site, owner, function)?;
                if source.member.is_some() { return None; }
                if !self.checked_transforms.contains_key(&source.identity()) {
                    transforms.insert(source.identity(), (owner.clone(), source));
                }
            }
            pending.push(Visit::Leave { source: selected, inside_field, operation });
            for (call, receiver, on_field) in calls {
                let (nested_owner, nested, operation) =
                    checker.receiver_forwarding_target(call, &receiver, false)?;
                if !on_field && nested_owner != selected_owner {
                    return None;
                }
                pending.push(Visit::Enter {
                    source: nested,
                    operation,
                    owner: nested_owner,
                    receiver,
                    inside_field: inside_field || on_field,
                });
            }
        }
        // A registered signature fixes the by-value calling convention. Check
        // the selected function body too: a declaration-only import must not
        // certify a function that returns a reference to its own local storage.
        for (identity, (owner, source)) in transforms {
            let module = source.source.module();
            remaining = remaining.checked_sub(module.items.len())?;
            let item = module.items.get(source.item)?;
            let mut callee = self.checker.prepare_callable_evidence(&owner, module, &self.checker.module_registry)?;
            if callee.check_item(item).is_err() || !callee.take_deferred_errors().is_empty()
                || !callee.diagnostic_sources().is_empty() || callee.diagnostics().iter().any(|d| d.is_error())
            { return None; }
            self.checked_transforms.insert(identity, source);
        }
        if stores_element {
            writes
                .is_empty()
                .then_some(ReceiverLoanWrites::StoreElement)
        } else {
            Some(ReceiverLoanWrites::Fields(writes))
        }
    }
}

impl TypeChecker {
    fn receiver_forwarding_target(
        &mut self,
        span: Span,
        receiver: &Type,
        element_parameter: bool,
    ) -> Option<(Text, SourceFunction, ReceiverOperation)> {
        let Type::Reference { inner, .. } = self.type_registry.declared_receiver(span)? else {
            return None;
        };
        if !self
            .protocol_checker
            .read()
            .types_structurally_equal(inner, receiver)
        {
            return None;
        }
        let Type::Function {
            params,
            return_type,
            ..
        } = self.type_registry.lookup_call_target(span)?.clone()
        else {
            return None;
        };
        let (owner, declaration) = self.type_registry.callable_declaration(span)?;
        if has_implicit_call_computation(declaration)
            || declaration.throws_clause.is_some()
            || declaration.is_unsafe
            || declaration.is_variadic
        {
            return None;
        }
        let owner = owner.clone();
        let selected = self.selected_callable_source(span, &owner, declaration)?;
        if params.is_empty() && self.sum_reborrow_candidate(receiver, &return_type, selected.declaration()) {
            return Some((owner, selected, ReceiverOperation::ReborrowSumPayload));
        }
        if params.is_empty() && matches!(return_type.as_ref(), Type::Reference { mutable: true, inner }
            if !self.may_supply_call_borrow(inner))
            && matches!(selected.declaration().params.as_slice(), [p] if matches!(p.kind, verum_ast::FunctionParamKind::SelfRefMut))
            && super::has_explicit_source_semantics(selected.declaration())
            && self.conversion_nominal_head(receiver).is_some_and(|(key, _)|
                self.source_type_registration.completed_declaration(&key)
                    .is_some_and(|decl| matches!(decl.body, TypeDeclBody::Variant(_))))
            && !self.may_expose_external_exclusive(receiver)
        {
            return Some((owner, selected, ReceiverOperation::PreserveSumPayload));
        }
        if params.is_empty() && matches!(return_type.as_ref(), Type::Reference { mutable: true, .. })
            && slot_borrow::projection(selected.declaration()).is_some() {
            return Some((owner, selected, ReceiverOperation::BorrowSlot));
        }
        if self.closed_storage_reborrow(receiver, selected.declaration(), &params, &return_type, span) {
            return Some((owner, selected, ReceiverOperation::ReborrowClosedStorage));
        }
        if !selected.declaration().generics.is_empty() {
            return None;
        }
        if self.dynamic_field_reborrow(receiver, selected.declaration()).is_some() {
            return Some((owner, selected, ReceiverOperation::Ordinary));
        }
        let borrowed_backing =
            params.is_empty() && self.returns_shared_receiver_backing(receiver, span);
        if (self.may_return_input_loan(&return_type) && !borrowed_backing)
            || !self.footprint_cleanup(&return_type, span)
        {
            return None;
        }
        let mut operation = ReceiverOperation::Ordinary;
        for parameter in &params {
            // A mutable output slice may lend its storage to the receiver.
            // The body walk below records such assignments. Its scalar
            // elements cannot themselves retain another reference.
            if let Type::Reference { mutable: true, inner } = parameter
                && let Type::Slice { element } = inner.as_ref()
                && self.forwarding_scalar(element)
            {
                continue;
            }
            let value = match parameter {
                Type::Reference {
                    inner,
                    mutable: false,
                } => inner.as_ref(),
                value => value,
            };
            if self.may_supply_call_borrow(value) || !self.footprint_cleanup(value, span) {
                if !element_parameter {
                    return None;
                }
                operation = ReceiverOperation::TransferElement;
            }
        }
        Some((owner, selected, operation))
    }

    /// Classify whether dropping a value of `ty` (or any owned component) can
    /// write a stored loan through a carried writable borrow. Bounded iterative
    /// traversal; fails closed on opaque, generic, unsafe, or call-bearing Drop
    /// bodies (T4327).
    pub(in crate::infer) fn drop_may_write_loans(&mut self, ty: &Type, span: Span) -> bool {
        self.drop_write_footprint(ty, span) == DropWriteFootprint::MayWriteLoans
    }

    pub(in crate::infer) fn drop_write_footprint(
        &mut self,
        ty: &Type,
        span: Span,
    ) -> DropWriteFootprint {
        let root = self.unifier.apply(ty);
        if !self.may_store_writable_reference(&root) {
            return DropWriteFootprint::NoLoanWrites;
        }
        if self.return_value_has_trivial_cleanup(&root) || self.has_builtin_cleanup(&root) {
            return DropWriteFootprint::NoLoanWrites;
        }
        // Bound both total traversal steps and repeated polymorphic expansions
        // of the same nominal owner (e.g. `Expanding<(T, T)>`) so polymorphic
        // recursion fails closed in O(1) without exponential type blowup.
        const MAX_DROP_FOOTPRINT_STEPS: usize = 256;
        const MAX_DROP_OWNER_EXPANSIONS: usize = 8;
        const MAX_DROP_TYPE_NODES: usize = 256;
        let exceeds_type_budget = |ty: &Type| -> bool {
            let mut work = List::from_single(ty);
            let mut count = 0usize;
            while let Some(cur) = work.pop() {
                count += 1;
                if count > MAX_DROP_TYPE_NODES {
                    return true;
                }
                match cur {
                    Type::Tuple(elems) => work.extend(elems.iter()),
                    Type::Array { element, .. }
                    | Type::Slice { element }
                    | Type::Tensor { element, .. }
                    | Type::Reference { inner: element, .. }
                    | Type::CheckedReference { inner: element, .. }
                    | Type::UnsafeReference { inner: element, .. }
                    | Type::Pointer { inner: element, .. }
                    | Type::VolatilePointer { inner: element, .. }
                    | Type::Ownership { inner: element, .. }
                    | Type::Refined { base: element, .. }
                    | Type::CapabilityRestricted { base: element, .. }
                    | Type::Quantified { inner: element, .. }
                    | Type::Exists { body: element, .. }
                    | Type::Forall { body: element, .. } => work.push(element.as_ref()),
                    Type::Record(fields) | Type::Variant(fields) => work.extend(fields.values()),
                    Type::Named { args, .. } | Type::Generic { args, .. } => work.extend(args.iter()),
                    Type::Function { params, return_type, .. } => {
                        work.extend(params.iter());
                        work.push(return_type.as_ref());
                    }
                    _ => {}
                }
            }
            false
        };
        if exceeds_type_budget(&root) {
            return DropWriteFootprint::MayWriteLoans;
        }
        let mut pending = List::from_single(root);
        let mut visited: Set<Text> = Set::new();
        let mut owner_expansions: verum_common::Map<Text, usize> = verum_common::Map::new();
        let mut remaining = MAX_DROP_FOOTPRINT_STEPS;
        while let Some(raw) = pending.pop() {
            let Some(next) = remaining.checked_sub(1) else {
                return DropWriteFootprint::MayWriteLoans;
            };
            remaining = next;
            if exceeds_type_budget(&raw) {
                return DropWriteFootprint::MayWriteLoans;
            }
            let node = self.unifier.apply(&raw);
            if exceeds_type_budget(&node) {
                return DropWriteFootprint::MayWriteLoans;
            }
            if !self.may_store_writable_reference(&node)
                || self.return_value_has_trivial_cleanup(&node)
                || self.has_builtin_cleanup(&node)
            {
                continue;
            }
            if super::associated_family_applications::checked_projection_parts(&node).is_some() {
                if let Ok(selected) = self.resolve_checked_family_application(&node, span)
                    && selected != node
                {
                    pending.push(selected);
                }
                continue;
            }
            match &node {
                Type::Unit
                | Type::Bool
                | Type::Int
                | Type::Float
                | Type::Char
                | Type::Text
                | Type::Never
                | Type::Var(_)
                | Type::Reference { .. }
                | Type::CheckedReference { .. }
                | Type::UnsafeReference { .. }
                | Type::Pointer { .. }
                | Type::VolatilePointer { .. }
                | Type::Function { .. } => continue,
                Type::Generic { name, .. } if name.starts_with("::") => continue,
                Type::DynProtocol { .. } => return DropWriteFootprint::MayWriteLoans,
                Type::Tuple(elems) => {
                    if elems.len() > remaining {
                        return DropWriteFootprint::MayWriteLoans;
                    }
                    pending.extend(elems.iter().cloned());
                }
                Type::Array { element, .. }
                | Type::Slice { element }
                | Type::Tensor { element, .. } => pending.push(element.as_ref().clone()),
                Type::Refined { base, .. }
                | Type::CapabilityRestricted { base, .. }
                | Type::Ownership { inner: base, .. }
                | Type::Quantified { inner: base, .. }
                | Type::Exists { body: base, .. }
                | Type::Forall { body: base, .. } => pending.push(base.as_ref().clone()),
                Type::Record(fields) | Type::Variant(fields) => {
                    if fields.len() > remaining {
                        return DropWriteFootprint::MayWriteLoans;
                    }
                    pending.extend(fields.values().cloned());
                }
                Type::Named { .. } | Type::Generic { .. } => {
                    let Some((name, arguments)) = self.conversion_nominal_head(&node) else {
                        return DropWriteFootprint::MayWriteLoans;
                    };
                    let owner = if name.contains(".") {
                        name.clone()
                    } else if let Some((declaration, module)) =
                        self.declaring_source_type_declaration(&name)
                    {
                        Self::source_type_declaration_key(&module, &declaration.name.name)
                    } else {
                        name.clone()
                    };
                    let key = if arguments.is_empty() {
                        owner.clone()
                    } else {
                        node.to_text()
                    };
                    if !visited.insert(key) {
                        continue;
                    }
                    let count = owner_expansions.entry(owner.clone()).or_insert(0);
                    *count += 1;
                    if *count > MAX_DROP_OWNER_EXPANSIONS {
                        return DropWriteFootprint::MayWriteLoans;
                    }
                    // Built-in runtime storage containers (List, Map, Set, Deque,
                    // Heap, Shared, Weak, ...) only release their own backing
                    // allocation and drop each owned element independently. They
                    // never cross-write sibling loans through another field.
                    if let Some(storage) = self.declared_runtime_storage_carrier(&owner) {
                        if storage != verum_common::well_known_types::WellKnownType::Weak {
                            if arguments.len() > remaining {
                                return DropWriteFootprint::MayWriteLoans;
                            }
                            pending.extend(arguments.iter().cloned());
                        }
                        continue;
                    }
                    if self
                        .source_type_registration
                        .completed_declaration(&owner)
                        .is_some_and(|decl| matches!(decl.body, TypeDeclBody::Alias(_)))
                        && let Some(target) = self.expand_type_alias(&node)
                        && target != node
                    {
                        pending.push(target);
                        continue;
                    }
                    if !self.write_value_has_no_selected_drop(&node, span) {
                        let Some(drop) = self.implicit_protocol_call(
                            verum_common::well_known_types::WellKnownProtocol::Drop,
                            "drop",
                            &node,
                            span,
                        ) else {
                            return DropWriteFootprint::MayWriteLoans;
                        };
                        let (declaration, receiver_ty) = drop.drop_target();
                        let Some(receiver_ty) = receiver_ty else {
                            return DropWriteFootprint::MayWriteLoans;
                        };
                        let receiver_inner = self.unwrap_reference_type(receiver_ty).clone();
                        if !self.drop_body_is_loan_write_free(
                            &receiver_inner,
                            declaration,
                            &mut remaining,
                        ) {
                            return DropWriteFootprint::MayWriteLoans;
                        }
                    }
                    if let Some(Type::Record(fields)) = self.expand_generic_to_record(&node) {
                        if fields.len() > remaining {
                            return DropWriteFootprint::MayWriteLoans;
                        }
                        pending.extend(fields.into_values());
                    } else if let Ok(Type::Variant(cases)) = self.expand_generic_to_variant(&node) {
                        if cases.len() > remaining {
                            return DropWriteFootprint::MayWriteLoans;
                        }
                        pending.extend(cases.into_values());
                    } else if let Some(Type::Tuple(fields)) =
                        self.ctx.lookup_type(&format!("__tuple_fields_{name}")).cloned()
                    {
                        if fields.len() > remaining {
                            return DropWriteFootprint::MayWriteLoans;
                        }
                        pending.extend(
                            fields
                                .iter()
                                .map(|field| self.substitute_with_params(&name, field, arguments)),
                        );
                    } else if let Some(inner) = self
                        .ctx
                        .lookup_type(&format!("__newtype_inner_{name}"))
                        .cloned()
                    {
                        pending.push(self.substitute_with_params(&name, &inner, arguments));
                    } else {
                        if arguments.len() > remaining {
                            return DropWriteFootprint::MayWriteLoans;
                        }
                        pending.extend(arguments.iter().cloned());
                    }
                }
                _ => continue,
            }
            if pending.len() > remaining {
                return DropWriteFootprint::MayWriteLoans;
            }
        }
        DropWriteFootprint::NoLoanWrites
    }

    /// Resolve a field/deref/tuple-index projection chain rooted in `self`
    /// iteratively without relying on prior expression type-checking of the
    /// Drop body (works regardless of declaration order).
    fn resolve_self_place_type(&self, root_ty: &Type, expr: &Expr) -> Option<Type> {
        enum Step<'a> {
            Field(&'a Text),
            TupleIndex(usize),
            Deref,
        }
        let mut steps: Vec<Step<'_>> = Vec::new();
        let mut current = expr;
        let mut budget = 64usize;
        loop {
            budget = budget.checked_sub(1)?;
            match &current.kind {
                ExprKind::Paren(inner) => current = inner,
                ExprKind::Field { expr: base, field } => {
                    steps.push(Step::Field(&field.name));
                    current = base;
                }
                ExprKind::TupleIndex { expr: base, index } => {
                    steps.push(Step::TupleIndex(*index as usize));
                    current = base;
                }
                ExprKind::Unary {
                    op: UnOp::Deref,
                    expr: base,
                } => {
                    steps.push(Step::Deref);
                    current = base;
                }
                ExprKind::Path(path)
                    if matches!(path.segments.as_slice(), [PathSegment::SelfValue]) =>
                {
                    break;
                }
                _ => return None,
            }
        }
        let mut ty = self.unifier.apply(root_ty);
        for step in steps.into_iter().rev() {
            match step {
                Step::Deref => match ty {
                    Type::Reference { inner, .. } | Type::CheckedReference { inner, .. } => {
                        ty = self.unifier.apply(&inner);
                    }
                    _ => return None,
                },
                Step::Field(name) => {
                    let base = match ty {
                        Type::Reference { inner, .. } | Type::CheckedReference { inner, .. } => {
                            self.unifier.apply(&inner)
                        }
                        other => other,
                    };
                    let field_ty = self.lookup_field_type(&base, name)?;
                    ty = self.unifier.apply(&field_ty);
                }
                Step::TupleIndex(idx) => {
                    let base = match ty {
                        Type::Reference { inner, .. } | Type::CheckedReference { inner, .. } => {
                            self.unifier.apply(&inner)
                        }
                        other => other,
                    };
                    match base {
                        Type::Tuple(elems) => {
                            ty = self.unifier.apply(elems.get(idx)?);
                        }
                        _ => return None,
                    }
                }
            }
        }
        if ty.contains_type(|t| matches!(t, Type::Var(_) | Type::Unknown | Type::Placeholder { .. }))
        {
            return None;
        }
        Some(ty)
    }

    /// Bounded iterative proof that a selected `Drop.drop(&mut self)` body
    /// performs no writes of stored loans through any borrowed target.
    fn drop_body_is_loan_write_free(
        &self,
        receiver_ty: &Type,
        declaration: &FunctionDecl,
        remaining: &mut usize,
    ) -> bool {
        use BodyNode::{Block as Body, Expression as Value, Pattern as Binding};
        if declaration.is_unsafe {
            return false;
        }
        let Some(body) = declaration.body.as_ref() else {
            return false;
        };
        let mut pending = List::from_single(match body {
            FunctionBody::Block(block) => Body(block),
            FunctionBody::Expr(expr) => Value(expr),
        });
        while let Some(node) = pending.pop() {
            let Some(next) = remaining.checked_sub(1) else {
                return false;
            };
            *remaining = next;
            match node {
                Body(block) => {
                    if block.stmts.len() > *remaining {
                        return false;
                    }
                    for stmt in &block.stmts {
                        if !stmt.attributes.is_empty() {
                            return false;
                        }
                        match &stmt.kind {
                            StmtKind::Empty => (),
                            StmtKind::Expr { expr, .. } => pending.push(Value(expr)),
                            StmtKind::Let {
                                pattern,
                                value: Some(val),
                                ..
                            } => {
                                let wildcard = matches!(pattern.kind, PatternKind::Wildcard);
                                if !wildcard {
                                    let non_writable = self
                                        .resolve_self_place_type(receiver_ty, val)
                                        .map(|t| !self.may_store_writable_reference(&t))
                                        .or_else(|| {
                                            self.type_registry
                                                .lookup_expr(val.span)
                                                .map(|t| !self.may_store_writable_reference(t))
                                        })
                                        .unwrap_or_else(|| !rooted_in_receiver(val));
                                    if !non_writable {
                                        return false;
                                    }
                                }
                                pending.extend([Binding(pattern), Value(val)]);
                            }
                            _ => return false,
                        }
                    }
                    pending.extend(block.expr.as_deref().map(Value));
                }
                Binding(pattern) => {
                    if queue_body_pattern(pattern, None, &mut pending, *remaining).is_none() {
                        return false;
                    }
                }
                Value(value) => match queue_body_structure(value, &mut pending, *remaining) {
                    None => return false,
                    Some(true) => (),
                    Some(false) => match &value.kind {
                        ExprKind::Literal(_) | ExprKind::Path(_) | ExprKind::Continue { .. } => (),
                        ExprKind::Paren(inner)
                        | ExprKind::Field { expr: inner, .. }
                        | ExprKind::TupleIndex { expr: inner, .. }
                        | ExprKind::Cast { expr: inner, .. } => pending.push(Value(inner)),
                        ExprKind::Break { value, .. } | ExprKind::Return(value) => {
                            pending.extend(value.as_deref().map(Value));
                        }
                        ExprKind::Unary { op, expr } => {
                            if !matches!(
                                op,
                                UnOp::Deref | UnOp::Neg | UnOp::Not | UnOp::BitNot | UnOp::Ref
                            ) {
                                return false;
                            }
                            pending.push(Value(expr));
                        }
                        ExprKind::Binary { op, left, right } => {
                            if op.is_assignment() {
                                let Some(lhs_ty) = self.resolve_self_place_type(receiver_ty, left)
                                else {
                                    return false;
                                };
                                if self.carries_stored_loan(&lhs_ty) {
                                    return false;
                                }
                            }
                            pending.extend([Value(left), Value(right)]);
                        }
                        _ => return false,
                    },
                },
            }
            if pending.len() > *remaining {
                return false;
            }
        }
        true
    }

    /// Keep managed values whose cleanup is known, including unused owned
    /// locals. Retiring a reference handle does not drop its referent.
    pub(in crate::infer) fn footprint_cleanup(&mut self, ty: &Type, span: Span) -> bool {
        self.storage_cleanup(ty, span, None)
    }

    /// A write footprint needs destruction without user code. A callback that
    /// only excludes suspension may run destructors whose actual bodies satisfy
    /// that contract. Both proofs visit all owned components.
    /// ABI-only sums carry no record or protocol body. A simple declaration
    /// can only own one of its named type parameters or an empty payload.
    /// More complex payload types require full source authority.
    fn parameter_only_sum(&self, owner: &Text, arity: usize) -> bool {
        use crate::core_metadata::{TypeDescriptorKind, VariantPayload};
        let Some(metadata) = &self.core_metadata else { return false; };
        let Some(descriptor) = Self::metadata_type_with_declaring_key(metadata, owner) else { return false; };
        let TypeDescriptorKind::Variant { cases } = &descriptor.kind else { return false; };
        let argument = |ty: &Text| descriptor.generic_params.iter().any(|param| &param.name == ty);
        descriptor.source_declaration.is_none()
            && descriptor.resource_discipline == verum_common::ResourceDiscipline::Unrestricted
            && descriptor.generic_params.len() == arity && !cases.is_empty()
            && descriptor.generic_params.iter().enumerate().all(|(index, param)|
                param.pid.is_some_and(|pid| usize::from(pid) == index) && !param.name.is_empty())
            && cases.iter().all(|case| match &case.payload {
                None => true,
                Some(VariantPayload::Tuple(fields)) => !fields.is_empty() && fields.iter().all(argument),
                Some(VariantPayload::Record(fields)) =>
                    !fields.is_empty() && fields.iter().all(|field| argument(&field.ty)),
            })
    }

    pub(super) fn storage_cleanup(
        &mut self,
        ty: &Type,
        span: Span,
        mut calls: Option<&mut List<CallObligation>>,
    ) -> bool {
        enum Step {
            Inspect(Type),
            Complete(Text),
        }
        let mut pending = List::from_single(Step::Inspect(self.unifier.apply(ty)));
        let mut complete = Set::new();
        let mut elements = List::new();
        let mut remaining = MAX_SOURCE_CALL_STEPS;
        while let Some(step) = pending.pop() {
            let ty = match step {
                Step::Inspect(ty) => ty,
                Step::Complete(name) => {
                    complete.insert(name);
                    continue;
                }
            };
            let Some(next) = remaining.checked_sub(1) else {
                return false;
            };
            remaining = next;
            if calls.is_none() && matches!(
                ty,
                Type::Pointer { .. } | Type::VolatilePointer { .. } | Type::UnsafeReference { .. }
            ) {
                return false;
            }
            if self.return_value_has_trivial_cleanup(&ty)
                || self.has_builtin_cleanup(&ty)
            {
                continue;
            }
            if super::associated_family_applications::checked_projection_parts(&ty).is_some() {
                // A stored projection owns the concrete type selected by its implementation.
                let Ok(selected) = self.resolve_checked_family_application(&ty, span) else {
                    return false;
                };
                if selected == ty {
                    return false;
                }
                pending.push(Step::Inspect(selected));
                continue;
            }
            match &ty {
                Type::Function { property_requirement: crate::computational_properties::PropertyRequirement::OwnedSynchronous, .. }
                    if calls.is_some() && self.write_value_has_no_selected_drop(&ty, span) => continue,
                // A refinement narrows which values of the base type occur.
                // Its predicate does not introduce another runtime owner.
                Type::Refined { base, .. } => pending.push(Step::Inspect(base.as_ref().clone())),
                Type::Array { element, size: Some(_) }
                    if self.write_value_has_no_selected_drop(&ty, span) =>
                {
                    pending.push(Step::Inspect(element.as_ref().clone()));
                }
                Type::Tuple(fields) if self.write_value_has_no_selected_drop(&ty, span) => {
                    pending.extend(fields.iter().cloned().map(Step::Inspect));
                }
                Type::Record(fields) if self.write_value_has_no_selected_drop(&ty, span) => {
                    pending.extend(fields.values().cloned().map(Step::Inspect));
                }
                Type::Named { .. } | Type::Generic { .. } => {
                    let Some((name, arguments)) = self.conversion_nominal_head(&ty) else {
                        return false;
                    };
                    let owner = if name.contains(".") {
                        name.clone()
                    } else if let Some((declaration, module)) = self.declaring_source_type_declaration(&name) {
                        Self::source_type_declaration_key(&module, &declaration.name.name)
                    } else {
                        name.clone()
                    };
                    // This call site checks each monomorphic declaration's
                    // fields and Drop obligations once. An active expansion
                    // cannot serve as evidence for another occurrence.
                    if calls.is_some()
                        && arguments.is_empty()
                        && self
                            .source_type_registration
                            .completed_declaration(&owner)
                            .is_some_and(|declaration| declaration.generics.is_empty())
                    {
                        if complete.contains(&owner) {
                            continue;
                        }
                        pending.push(Step::Complete(owner.clone()));
                    }
                    if self.source_type_registration.completed_declaration(&owner)
                        .is_some_and(|declaration| matches!(declaration.body, TypeDeclBody::Alias(_)))
                        && (calls.is_some() || self.write_value_has_no_selected_drop(&ty, span))
                    {
                        let Some(target) = self.expand_type_alias(&ty) else { return false; };
                        if target == ty { return false; }
                        pending.push(Step::Inspect(target));
                        continue;
                    }
                    let storage = self.declared_runtime_storage_carrier(&owner);
                    if let Some(storage) = storage {
                        // Retiring an owned backing allocation retires each owned
                        // element. Check their actual cleanup before admitting it.
                        let owned = storage.owned_storage_parameters();
                        let builtin_spine = storage.runtime_copy_storage().is_some() && !owned.is_empty()
                            && owned == storage.retained_storage_parameters() && owned.len() == arguments.len()
                            && !self.may_return_input_loan(&ty);
                        // A final shared or unique allocation can retire the
                        // payload as well as run its declared handle destructor.
                        if !builtin_spine && (calls.is_none() || storage.retained_storage_parameters().is_empty()
                            || storage.retained_storage_parameters().len() != arguments.len())
                        {
                            return false;
                        }
                        // Weak<T>::drop only releases weak-count bookkeeping and
                        // frees the SharedInner shell; T was already retired when
                        // the last strong Shared<T> dropped.
                        if storage != verum_common::well_known_types::WellKnownType::Weak {
                            for argument in arguments {
                                // A backing allocation owns smaller runtime values. Both
                                // cleanup proofs check each distinct payload, including
                                // every alternative of a recursively stored sum.
                                if elements.contains(argument) { continue; }
                                let mut element = argument.clone();
                                let mut shape = List::from_single(&mut element);
                                while let Some(node) = shape.pop() {
                                    let Some(next) = remaining.checked_sub(1) else { return false; };
                                    remaining = next;
                                    node.for_each_child_mut(|child| shape.push(child));
                                }
                                drop(shape);
                                elements.push(element);
                                pending.push(Step::Inspect(argument.clone()));
                            }
                        }
                        if builtin_spine { continue; }
                        // Heap<T>::drop and Shared<T>::drop destroy their payload T
                        // (already queued into `pending` above) and release the
                        // backing allocation synchronously via cbgr_dealloc /
                        // release_shared_allocation. Concrete T is still inspected
                        // above, so Heap/Shared of AsyncDrop, dyn Protocol, and
                        // generic T remain rejected.
                        if calls.is_some()
                            && matches!(
                                storage,
                                verum_common::well_known_types::WellKnownType::Heap
                                    | verum_common::well_known_types::WellKnownType::Shared
                            )
                            && arguments.len() == 1
                        {
                            continue;
                        }
                    }
                    if !self.write_value_has_no_selected_drop(&ty, span) {
                        let Some(calls) = calls.as_deref_mut() else { return false; };
                        if calls.len() >= MAX_SOURCE_CALL_STEPS { return false; }
                        let Some(drop) = self.implicit_protocol_call(
                            verum_common::well_known_types::WellKnownProtocol::Drop, "drop", &ty, span,
                        ) else { return false; };
                        calls.push(drop);
                    }
                    // Shared<T> and Weak<T> are @opaque handles whose own fields
                    // are raw pointer + generation/epoch scalars. Their Drop impl
                    // (and for Shared<T>, the payload T) is already queued above.
                    if calls.is_some()
                        && matches!(
                            storage,
                            Some(
                                verum_common::well_known_types::WellKnownType::Shared
                                    | verum_common::well_known_types::WellKnownType::Weak
                            )
                        )
                    {
                        continue;
                    }
                    let Some(source) = self.source_type_registration.completed_declaration(&owner)
                    else {
                        if owner == name && owner.contains(".") && self.parameter_only_sum(&owner, arguments.len()) {
                            pending.extend(arguments.iter().cloned().map(Step::Inspect));
                            continue;
                        }
                        return false;
                    };
                    // Affine governs moves. Once the selected destructor and
                    // every owned component are known, an unused affine value
                    // may retire here. A linear owner still requires a consumer.
                    if source.resource_discipline() == verum_common::ResourceDiscipline::Linear {
                        return false;
                    }
                    match &source.body {
                        TypeDeclBody::Unit => (),
                        TypeDeclBody::Tuple(_) | TypeDeclBody::Newtype(_) => {
                            if let Some(Type::Tuple(fields)) =
                                self.ctx.lookup_type(&format!("__tuple_fields_{name}"))
                            {
                                pending.extend(fields.iter().map(|field| {
                                    Step::Inspect(self.substitute_with_params(&name, field, arguments))
                                }));
                            } else if let Some(inner) =
                                self.ctx.lookup_type(&format!("__newtype_inner_{name}"))
                            {
                                let inner = self.substitute_with_params(&name, inner, arguments);
                                pending.push(Step::Inspect(inner));
                            } else {
                                return false;
                            }
                        }
                        TypeDeclBody::Record(_) => {
                            let Some(Type::Record(fields)) = self.expand_generic_to_record(&ty)
                            else { return false; };
                            pending.extend(fields.into_values().map(Step::Inspect));
                        }
                        TypeDeclBody::Variant(variants) => {
                            let Ok(Type::Variant(mut cases)) = self.expand_generic_to_variant(&ty)
                            else { return false; };
                            if calls.is_some() {
                                // Named fields of a sum case belong directly to
                                // the sum whose destructor we already selected.
                                for variant in variants.iter().filter(|variant|
                                    self.cfg_evaluator.should_include(&variant.attributes)
                                        && matches!(variant.data, Some(verum_ast::decl::VariantData::Record(_)))
                                ) {
                                    let Some(Type::Record(fields)) = cases.swap_remove(&variant.name.name)
                                    else { return false; };
                                    pending.extend(fields.into_values().map(Step::Inspect));
                                }
                            }
                            pending.extend(cases.into_values().map(Step::Inspect));
                        }
                        _ => return false,
                    }
                }
                _ => return false,
            }
            if pending.len() > remaining {
                return false;
            }
        }
        true
    }

    /// A value can bypass cleanup only when the checked body transfers that
    /// exact parameter, unconditionally, into the declared receiver storage.
    fn unconditional_element_store(
        &self,
        declaration: &FunctionDecl,
        remaining: &mut usize,
    ) -> Option<(Span, Text)> {
        let FunctionBody::Block(body) = declaration.body.as_ref()? else {
            return None;
        };
        let [receiver, argument] = declaration.params.as_slice() else {
            return None;
        };
        let verum_ast::FunctionParamKind::Regular {
            pattern,
            default_value: None,
            ..
        } = &argument.kind
        else {
            return None;
        };
        let PatternKind::Ident {
            name,
            mutable: false,
            by_ref: false,
            subpattern: None,
            ..
        } = &pattern.kind
        else {
            return None;
        };
        if !matches!(receiver.kind, verum_ast::FunctionParamKind::SelfRefMut)
            || !argument.attributes.is_empty()
            || !receiver.attributes.is_empty()
        {
            return None;
        }
        if body.stmts.len() > *remaining {
            return None;
        }
        let mut found = None;
        let statements = body.stmts.iter().filter_map(|s| match &s.kind {
            StmtKind::Expr { expr, .. } => Some(expr),
            _ => None,
        });
        for mut expression in statements.chain(body.expr.as_deref()) {
            loop {
                *remaining = remaining.checked_sub(1)?;
                expression = match &expression.kind {
                    ExprKind::Paren(value) => value,
                    ExprKind::Block(block) | ExprKind::Unsafe(block) => {
                        match (block.stmts.as_slice(), block.expr.as_deref()) {
                            ([], Some(tail)) => tail,
                            ([stmt], None) if stmt.attributes.is_empty() => match &stmt.kind {
                                StmtKind::Expr { expr, .. } => expr,
                                _ => break,
                            },
                            _ => break,
                        }
                    }
                    _ => break,
                };
            }
            let ExprKind::Call { args, .. } = &expression.kind else {
                continue;
            };
            let Some(Type::Function { params, .. }) =
                self.type_registry.lookup_call_target(expression.span)
            else {
                continue;
            };
            let Some([owner, payload]) = self.direct_owned_slot_write(expression.span, params)
            else {
                continue;
            };
            if !is_receiver(args.get(owner)?)
                || super::callable_properties::forwarded_parameter_index(
                    declaration,
                    args.get(payload)?,
                ) != Some(1)
                || found.is_some()
            {
                return None;
            }
            found = Some((expression.span, name.name.clone()));
        }
        found
    }

    /// Shared indexing of an already borrowed array or slice takes an
    /// address in its backing allocation. The borrow cannot give a caller
    /// the address of the descriptor stored in the receiver.
    fn shared_index_uses_external_storage(&self, receiver: &Type, place: &Expr) -> bool {
        let ExprKind::Index { expr: field, .. } = &place.kind else {
            return false;
        };
        let ExprKind::Field { expr: owner, field } = &field.kind else {
            return false;
        };
        is_receiver(owner) && matches!(
            self.lookup_field_type(receiver, &field.name),
            Some(Type::Reference { mutable: false, inner } | Type::CheckedReference { mutable: false, inner })
                if matches!(inner.as_ref(), Type::Array { .. } | Type::Slice { .. })
        )
    }

    /// An inline scalar projection reads the slot in place. Evaluating its
    /// index can still call user code and must remain in the write walk.
    fn indexed_scalar_key<'a>(&self, receiver: &Type, place: &'a Expr) -> Option<&'a Expr> {
        let ExprKind::Field { expr: indexed, field } = &place.kind else { return None };
        let ExprKind::Index { expr: list, index } = &indexed.kind else { return None };
        let ExprKind::Field { expr: owner, field: list_field } = &list.kind else { return None };
        if !is_receiver(owner)
            || matches!(index.kind, ExprKind::Range { .. })
            || [owner.span, list.span, indexed.span, place.span].iter()
                .any(|span| self.deref_adjustments.contains_key(span))
        {
            return None;
        }
        let storage = self.lookup_field_type(receiver, &list_field.name)?;
        // The selected List projection checks its scalar key against Int,
        // including a key narrowed by a branch or loop condition.
        let item = self.declared_list_element(&storage)?;
        let item = self.place_reference_head(&item, indexed.span).ok()?;
        if item.reference_parts().is_some() { return None; }
        let scalar = self.lookup_field_type(&item, &field.name)?;
        self.forwarding_scalar(&scalar).then_some(index)
    }

    fn receiver_body_footprint(
        &mut self,
        receiver_ty: &Type,
        declaration: &FunctionDecl,
        remaining: &mut usize,
        writes: &mut List<Text>,
        element_store: Option<&(Span, Text)>,
        transforms: &mut List<Span>,
        caller: &mut CallerReceiver<'_>,
    ) -> Option<List<(Span, Type, bool)>> {
        use BodyNode::{Block as Body, Expression as Value, Pattern as Binding};
        let mut calls = List::new();
        let mut pending = List::from_single(match declaration.body.as_ref()? {
            FunctionBody::Block(block) => Body(block),
            FunctionBody::Expr(expr) => Value(expr),
        });
        while let Some(node) = pending.pop() {
            *remaining = remaining.checked_sub(1)?;
            match node {
                Body(block) => {
                    if block.stmts.len() > *remaining {
                        return None;
                    }
                    for stmt in &block.stmts {
                        if !stmt.attributes.is_empty() {
                            return None;
                        }
                        match &stmt.kind {
                            StmtKind::Let {
                                pattern,
                                value: Some(value),
                                ..
                            } => {
                                let ty = self.type_registry.lookup_expr(value.span)?.clone();
                                if !self.footprint_cleanup(&ty, value.span) {
                                    return None;
                                }
                                pending.extend([Binding(pattern), Value(value)]);
                            }
                            StmtKind::Expr { expr, .. } => pending.push(Value(expr)),
                            StmtKind::Empty => (),
                            _ => return None,
                        }
                    }
                    pending.extend(block.expr.as_deref().map(Value));
                }
                Binding(pattern) => queue_body_pattern(pattern, element_store.map(|(_, input)| input), &mut pending, *remaining)?,
                Value(value) if queue_body_structure(value, &mut pending, *remaining)? => (),
                Value(value) => match &value.kind {
                    ExprKind::Return(_) | ExprKind::Try(_) if element_store.is_some() => {
                        return None;
                    }
                    ExprKind::Path(path)
                        if element_store.is_some_and(|(_, input)| {
                            path.as_ident().is_some_and(|name| input == &name.name)
                        }) =>
                    {
                        return None;
                    }
                    ExprKind::Path(path)
                        if !path
                            .segments
                            .iter()
                            .any(|part| matches!(part, PathSegment::SelfValue)) =>
                    {
                        ()
                    }
                    ExprKind::Literal(literal)
                        if matches!(
                            literal.kind,
                            verum_ast::LiteralKind::Int(_)
                                | verum_ast::LiteralKind::Float(_)
                                | verum_ast::LiteralKind::Bool(_)
                                | verum_ast::LiteralKind::Char(_)
                                | verum_ast::LiteralKind::ByteChar(_)
                                | verum_ast::LiteralKind::Text(_)
                        ) =>
                    {
                        ()
                    }
                    ExprKind::Continue { .. } => (),
                    ExprKind::InterpolatedString { handler, exprs, .. }
                        if handler.as_str() == "f" && exprs.len() <= *remaining =>
                    {
                        // Formatting a language scalar cannot forward an
                        // address into the receiver. Check every expression
                        // that computed those scalars independently.
                        for part in exprs {
                            if !self.forwarding_scalar(self.type_registry.lookup_expr(part.span)?) {
                                return None;
                            }
                            pending.push(Value(part));
                        }
                    }
                    ExprKind::Field { expr, field } if is_receiver(expr) => {
                        let ty = self.lookup_field_type(receiver_ty, &field.name)?;
                        if !self.footprint_field_read(&ty, value.span)
                            && !caller.closed_field(receiver_ty, &field.name, &ty)
                        {
                            return None;
                        }
                    }
                    ExprKind::Field { expr, .. } | ExprKind::Paren(expr) => {
                        pending.push(Value(self.indexed_scalar_key(receiver_ty, value).unwrap_or(expr)))
                    }
                    ExprKind::Cast { expr, ty } => {
                        let target = self.declared_type(ty).ok()?;
                        if !self.forwarding_scalar(&target) {
                            return None;
                        }
                        pending.push(Value(expr));
                    }
                    ExprKind::Unary { op, expr } => {
                        if !matches!(
                            op,
                            UnOp::Neg | UnOp::Not | UnOp::BitNot | UnOp::Ref | UnOp::RefMut
                        ) || (matches!(op, UnOp::Ref | UnOp::RefMut)
                            && rooted_in_receiver(expr)
                            && !(*op == UnOp::Ref
                                && self.shared_index_uses_external_storage(receiver_ty, expr)))
                        {
                            return None;
                        }
                        pending.push(Value(expr));
                    }
                    ExprKind::Binary { op, left, right } => {
                        if op.is_assignment() && rooted_in_receiver(left)
                            && self.indexed_scalar_key(receiver_ty, left).is_none()
                        {
                            let ExprKind::Field { expr, field } = &left.kind else { return None; };
                            if !is_receiver(expr) { return None; }
                            let assigned = self.lookup_field_type(receiver_ty, &field.name)?;
                            if self.carries_stored_loan(&assigned) {
                                if let Some(Some(sites)) = self.source_type_registration
                                    .payload_preserving_assignments.get(&value.span)
                                {
                                    // The assignment evaluated only a typed copy of this slot,
                                    // or a closed transformation of that copy. Its old payload
                                    // bounds every loan that can be stored by the replacement.
                                    *remaining = remaining.checked_sub(sites.len())?;
                                    transforms.extend(sites.iter().copied());
                                    continue;
                                }
                                if !matches!(op, verum_ast::BinOp::Assign)
                                    || !matches!(assigned, Type::Reference { mutable: false, .. })
                                { return None; }
                                if !writes.contains(&field.name) { writes.push(field.name.clone()); }
                            }
                        }
                        // Scalar operands cannot supply a reference to a slot of
                        // the receiver, even when the operator returns Bool.
                        if !matches!(op, verum_ast::BinOp::Assign)
                            && self
                                .source_type_registration
                                .scalar_binary_operands
                                .get(&value.span)
                                != Some(&true)
                        {
                            return None;
                        }
                        pending.extend([Value(left), Value(right)]);
                    }
                    ExprKind::Index { expr, index } => {
                        let ty = self
                            .unifier
                            .apply(self.type_registry.lookup_expr(expr.span)?);
                        if !matches!(
                            self.unwrap_reference_type(&ty),
                            Type::Array { .. } | Type::Slice { .. }
                        ) {
                            return None;
                        }
                        pending.extend([Value(expr), Value(index)]);
                    }
                    ExprKind::Unsafe(block) => pending.push(Body(block)),
                    ExprKind::Break { value, .. } | ExprKind::Return(value) => {
                        pending.extend(value.as_deref().map(Value))
                    }
                    ExprKind::Try(inner) => {
                        // A custom Try or error conversion can execute a different
                        // operation. Only propagation of the same residual is closed.
                        let returned = self.declared_type(declaration.return_type.as_ref()?).ok()?;
                        let carrier = self.type_registry.lookup_expr(inner.span)?;
                        let args = crate::protocol::TryProtocolResolution::core_sum_arguments;
                        match (args(carrier, false)?, args(&returned, false)?) {
                            ([_], [_]) => {}
                            ([_, from], [_, to]) if self.types_equivalent(from, to) => {}
                            _ => return None,
                        }
                        pending.push(Value(inner));
                    }
                    ExprKind::Record {
                        fields, base: None, ..
                    } if fields.len() <= *remaining => {
                        let ty = self.type_registry.lookup_expr(value.span)?.clone();
                        if !self.footprint_cleanup(&ty, value.span) {
                            return None;
                        }
                        for field in fields {
                            if !field.attributes.is_empty() {
                                return None;
                            }
                            pending.push(Value(field.value.as_ref()?));
                        }
                    }
                    ExprKind::Call { func, args, .. }
                    | ExprKind::MethodCall {
                        receiver: func,
                        args,
                        ..
                    } => {
                        if args.len() > *remaining {
                            return None;
                        }
                        let Type::Function { params, return_type, .. } = self.type_registry.lookup_call_target(value.span)?.clone() else { return None; };
                        if element_store.is_some_and(|(store, _)| store == &value.span) {
                            let [owner, payload] =
                                self.direct_owned_slot_write(value.span, &params)?;
                            pending.push(Value(func));
                            pending.extend(args.iter().enumerate().filter_map(|(i, arg)| {
                                (i != owner && i != payload).then_some(Value(arg))
                            }));
                            continue;
                        }
                        if matches!(value.kind, ExprKind::Call { .. })
                            && let Some((owner, _)) = self.declared_storage_layout_operand(value.span, args, &params, &return_type)
                            && is_receiver(&args[owner])
                        {
                            // Only the forwarded owner is protected by this
                            // operation. Evaluating capacity can still call code.
                            pending.push(Value(func));
                            pending.extend(args.iter().enumerate().filter_map(|(index, arg)| (index != owner).then_some(Value(arg))));
                            continue;
                        }
                        for (index, argument) in args.iter().enumerate().filter(|(_, arg)| rooted_in_receiver(arg)) {
                            // Only a copied field with the exact selected parameter
                            // type can leave the receiver here. An automatic borrow
                            // would give the callee the address of the field's slot.
                            let ExprKind::Field { expr, field } = &argument.kind else { return None; };
                            let ty = self.lookup_field_type(receiver_ty, &field.name)?;
                            if !is_receiver(expr) || self.may_store_writable_reference(&ty)
                                || !self.protocol_checker.read().types_structurally_equal(&ty, params.get(index)?)
                                || self.type_registry.callable_declaration(value.span).is_some_and(|(_, decl)| decl.is_unsafe)
                            { return None; }
                        }
                        if !self.is_declared_footprint_operation(value.span) {
                            return None;
                        }
                        if is_receiver(func) && matches!(value.kind, ExprKind::MethodCall { .. }) {
                            // The checked callee owns fresh rigid parameters.
                            // Its lexical self, before any receiver adaptation,
                            // establishes the identity of this nested call.
                            if self.deref_adjustments.contains_key(&func.span) {
                                return None;
                            }
                            let actual = self.type_registry.lookup_expr(func.span)?;
                            let actual = self.unwrap_reference_type(actual);
                            calls.push((value.span, actual.clone(), false));
                        } else if let ExprKind::Field { expr, field } = &func.kind
                            && is_receiver(expr)
                            && let Type::Reference {
                                mutable: true,
                                inner,
                            } = self.lookup_field_type(receiver_ty, &field.name)?
                        {
                            let Type::Reference { inner: actual, .. } =
                                self.type_registry.declared_receiver(value.span)?
                            else {
                                return None;
                            };
                            if !self
                                .protocol_checker
                                .read()
                                .types_structurally_equal(actual, &inner)
                                || self.may_supply_call_borrow(&inner)
                                || !self.footprint_cleanup(&inner, value.span)
                                || !self.footprint_call_returns_closed_value(value.span)
                                || self.deref_adjustments.contains_key(&func.span)
                            {
                                return None;
                            }
                        } else if !rooted_in_receiver(func) {
                            pending.push(Value(func));
                        } else {
                            let closed = self.closed_field_call(receiver_ty, func, value.span, caller);
                            if let Some(field_ty) = self.inline_field_receiver(receiver_ty, func, value.span)
                                && (!closed || !self.footprint_field_read(&field_ty, func.span))
                            {
                                calls.push((value.span, field_ty, true));
                            } else if closed {
                                pending.push(Value(func));
                            } else {
                                return None;
                            }
                        }
                        pending.extend(args.iter().map(Value));
                    }
                    _ => return None,
                },
            }
            if pending.len() > *remaining {
                return None;
            }
        }
        Some(calls)
    }

    /// Record the proof while lexical value bindings and the selected argument
    /// types are available. Borrowing the field would pass its slot address;
    /// copying it passes only the loans already held in that slot.
    pub(in crate::infer) fn record_receiver_field_assignment(
        &mut self, span: Span, left: &Expr, right: &Expr, ty: &Type,
    ) {
        if !self.source_type_registration.checking_callable_evidence || span.is_empty() {
            return;
        }
        let transforms = match &left.kind {
            ExprKind::Field { expr, field } if is_receiver(expr)
                && !self.may_store_writable_reference(ty) && self.footprint_cleanup(ty, span) =>
                self.replacement_uses_field_payload(&field.name, right, ty),
            _ => None,
        };
        self.source_type_registration.payload_preserving_assignments.entry(span)
            .and_modify(|previous| { if *previous != transforms { *previous = None; } })
            .or_insert(transforms);
    }

    fn replacement_uses_field_payload(
        &self, field: &Text, mut value: &Expr, ty: &Type,
    ) -> Option<List<Span>> {
        let mut transforms = List::new();
        for _ in 0..MAX_SOURCE_CALL_STEPS {
            if self.deref_adjustments.contains_key(&value.span) { return None; }
            match &value.kind {
                ExprKind::Paren(inner) => value = inner,
                ExprKind::Field { expr, field: source } if is_receiver(expr) => {
                    return (&source.name == field).then_some(transforms);
                }
                ExprKind::Call { func, args, .. } => {
                    let [input] = args.as_slice() else { return None; };
                    let Type::Function { params, return_type, .. } =
                        self.type_registry.explicit_input_target(value.span)? else { return None; };
                    let (_, selected) = self.type_registry.callable_declaration(value.span)?;
                    if !matches!(func.kind, ExprKind::Path(_))
                        || !has_explicit_source_semantics(selected)
                        || !matches!(params.as_slice(), [parameter] if self.types_equivalent(parameter, ty))
                        || !self.types_equivalent(return_type, ty)
                    { return None; }
                    transforms.push(value.span);
                    value = input;
                }
                _ => return crate::infer::returned_values::is_empty_source_variant(self, value, ty)
                    .then_some(transforms),
            }
        }
        None
    }

    fn footprint_call_returns_closed_value(&self, span: Span) -> bool {
        self.type_registry.lookup_call_target(span).is_some_and(|ty|
            matches!(ty, Type::Function { return_type, .. } if !self.may_supply_call_borrow(&self.unifier.apply(return_type))))
    }

    fn monomorphic_record_field(&self, ty: &Type) -> bool {
        self.conversion_nominal_head(ty).is_some_and(|(owner, args)| {
            args.is_empty() && self.source_type_registration.completed_declaration(&owner)
                .is_some_and(|decl| decl.generics.is_empty() && decl.value_params.is_empty()
                    && matches!(decl.body, TypeDeclBody::Record(_)))
        })
    }

    fn inline_field_receiver(&self, receiver: &Type, place: &Expr, span: Span) -> Option<Type> {
        let ExprKind::Field { expr, field } = &place.kind else { return None; };
        if !is_receiver(expr) || self.deref_adjustments.contains_key(&place.span) { return None; }
        let ty = self.lookup_field_type(receiver, &field.name)?;
        let Type::Reference { inner, .. } = self.type_registry.declared_receiver(span)?
            else { return None; };
        // A selected method may borrow a field whose destructor would be
        // opaque on a move. Following that method checks the actual operations
        // on its contents without retiring the enclosing field.
        (self.monomorphic_record_field(&ty)
            && self.types_equivalent(inner, &ty)).then_some(ty)
    }

    fn footprint_field_read(&mut self, ty: &Type, span: Span) -> bool {
        !(self.may_supply_call_borrow(ty) && self.may_store_writable_reference(ty))
            && self.footprint_cleanup(ty, span)
    }

    fn closed_write_storage(&mut self, ty: &Type, span: Span) -> bool {
        !self.carries_stored_loan(ty)
            && !self.may_store_writable_reference(ty)
            && self.footprint_cleanup(ty, span)
    }

    fn closed_field_call(
        &mut self, receiver: &Type, place: &Expr, span: Span, caller: &mut CallerReceiver<'_>,
    ) -> bool {
        if !self.footprint_call_returns_closed_value(span)
            || !self.type_registry.callable_declaration(span)
                .is_some_and(|(_, function)| !function.is_unsafe)
        {
            return false;
        }
        let Some(Type::Reference { mutable: true, inner }) =
            self.type_registry.declared_receiver(span)
        else {
            return true;
        };
        // A selected exclusive borrow of an owned field grants access to that
        // field alone. Follow its declared storage before preserving sibling loans.
        let ExprKind::Field { expr, field } = &place.kind else { return false; };
        if !is_receiver(expr) || self.deref_adjustments.contains_key(&place.span) {
            return false;
        }
        let Some(field_ty) = self.lookup_field_type(receiver, &field.name) else { return false; };
        if !self.types_equivalent(inner, &field_ty) {
            // The body was checked with its own generic parameters. Match its
            // lexical self to the concrete caller before checking the selected
            // field borrow. The caller's inference variables stay untouched.
            let Some(lexical) = self.type_registry.lookup_expr(expr.span) else { return false; };
            let mut matcher = crate::unify::Unifier::new();
            if !self.protocol_dispatch_type_is_known(receiver)
                || matcher.unify(self.unwrap_reference_type(lexical), receiver, span).is_err()
                || !self.types_equivalent(&matcher.apply(inner), &field_ty)
            {
                return false;
            }
        }
        self.closed_write_storage(&field_ty, span)
            || caller.closed_field(receiver, &field.name, &field_ty)
    }

    fn is_declared_footprint_operation(&mut self, span: Span) -> bool {
        let Some(Type::Function {
            params,
            return_type,
            ..
        }) = self.type_registry.lookup_call_target(span).cloned()
        else {
            return false;
        };
        if params.iter().any(|parameter| {
            parameter.contains_type(|part| {
                matches!(
                    part,
                    Type::Pointer { .. }
                        | Type::VolatilePointer { .. }
                        | Type::UnsafeReference { .. }
                        | Type::Function { .. }
                        | Type::DynProtocol { .. }
                )
            })
        }) {
            return false;
        }
        if !self.footprint_cleanup(&return_type, span) {
            return false;
        }
        if self.type_registry.declared_receiver(span).is_some_and(|ty|
            ty.contains_type(|part| matches!(part, Type::DynProtocol { .. }))) {
            // Shared dispatch may inspect the external object. With no other
            // input or loan-bearing result it cannot replace our receiver slot.
            return params.is_empty() && !self.may_supply_call_borrow(&return_type)
                && matches!(self.type_registry.declared_receiver(span),
                    Some(Type::Reference { mutable: false, inner }) if matches!(inner.as_ref(), Type::DynProtocol { .. }));
        }
        if self.type_registry.constructed_value(span).is_some()
            || self.type_registry.structural_call_target(span).is_some()
        {
            return true;
        }
        let Some((_, function)) = self.type_registry.callable_declaration(span) else {
            return false;
        };
        function.body.is_some() && !has_implicit_call_computation(function) && !function.is_variadic
    }
}
