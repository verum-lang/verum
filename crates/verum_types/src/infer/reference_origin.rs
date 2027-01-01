//! A reference result can identify a carrier only with a derivation for its
//! referent. Returning the same reference type does not prove pointer identity.
mod allocated_payload;

use super::TypeChecker;
use super::write_places::lexical_place_root;
use crate::context::{IndirectWriteBounds, RecordFieldOrigins, ReferenceOrigin};
use crate::ty::{RecordReceiver, Type};
use verum_common::{List, Shared, Text};
use verum_vbc::intrinsics::registry::StorageLayoutOp;
use verum_ast::{
    Expr, ExprKind, StmtKind, UnOp,
};

fn unparen(mut expr: &Expr) -> &Expr {
    while let ExprKind::Paren(inner) = &expr.kind {
        expr = inner;
    }
    expr
}

#[derive(Clone, Copy, PartialEq)]
enum FieldProjection {
    Value,
    Store,
}

enum ExchangeDestination {
    Place { location: RecordReceiver, complete_input: bool },
    ListElement { backing: RecordReceiver, item: Type },
}

enum InlineField<'a> {
    Named(&'a verum_ast::Ident),
    Tuple(u32, verum_ast::Span),
}

fn field_root(expr: &Expr) -> (&Expr, List<InlineField<'_>>) {
    let mut fields = List::new();
    let mut root = unparen(expr);
    loop {
        let (base, field) = match &root.kind {
            ExprKind::Field { expr, field } => (expr, InlineField::Named(field)),
            ExprKind::TupleIndex { expr, index } => (expr, InlineField::Tuple(*index, root.span)),
            _ => break,
        };
        fields.push(field);
        root = unparen(base);
    }
    (root, fields)
}

#[derive(Clone, Copy, PartialEq)]
enum AutoBorrowRoot {
    OwnedOnly,
    SharedOnly,
    IncludeExclusive,
}

enum ProjectionOrigins {
    Known(List<RecordReceiver>),
    Unknown,
    /// The field read already failed. Reading its enclosing record again
    /// cannot supply evidence for it.
    Invalidated,
}

/// Observed candidates and whether they describe the complete payload.
#[derive(Debug)]
pub(super) struct EvaluatedValueOrigins {
    origins: Option<List<RecordReceiver>>,
    complete: bool,
    fields: Option<RecordFieldOrigins>,
    /// Exact acquisitions transferred into a computed payload. A candidate
    /// origin alone is never permission to reuse an overlapping loan.
    exclusive: Option<Shared<List<crate::context::LiteralLoan>>>,
}

/// Operand loans captured before evaluation of the next operand. An opaque
/// constructor can contribute known loans without proving they are exhaustive.
#[derive(Debug)]
pub(super) struct ArithmeticOperand {
    pub(super) origins: List<RecordReceiver>,
    pub(super) complete: bool,
}

/// Loans carried on the early exit from the innermost lexical try expression.
pub(super) struct ResidualLoanTarget {
    region: usize,
    origins: List<RecordReceiver>,
}

#[derive(Debug)]
pub(super) struct ReturnedLoanInputs {
    pub signature: verum_ast::Span,
    pub names: Option<verum_common::Set<verum_common::Text>>,
    pub saw_return: bool,
}

pub(super) struct CopiedCapture {
    name: verum_common::Text,
    scheme: crate::context::TypeScheme,
    indexed_callable: Option<Type>,
    owns_observed_payload: bool,
    exclusive_target: Option<RecordReceiver>,
    origins: List<RecordReceiver>,
}

pub(super) struct ClosureReturnScope {
    pub depth: usize,
    pub mutable_origins: List<RecordReceiver>,
    pub copied_slots: verum_common::Set<u64>,
    pub exclusive_targets: verum_common::Map<u64, RecordReceiver>,
}

pub(super) struct ClosureCaptures {
    pub copied: List<CopiedCapture>,
    pub mutable_origins: List<RecordReceiver>,
}

fn reference_mutability(ty: &Type) -> Option<bool> {
    match ty {
        Type::Reference { mutable, .. }
        | Type::CheckedReference { mutable, .. }
        | Type::UnsafeReference { mutable, .. } => Some(*mutable),
        _ => None,
    }
}


impl TypeChecker {
    /// A projection through a reference writes the referent's storage. The
    /// lexical binding holding the reference can leave scope before that value.
    fn projected_store_destinations(&mut self, destination: &Expr) -> Option<List<RecordReceiver>> {
        let (owner, field) = match &unparen(destination).kind {
            ExprKind::Field { expr, field } => (Some(expr.as_ref()), Some(&field.name)),
            ExprKind::Unary { op: UnOp::Deref, expr } => (Some(expr.as_ref()), None),
            _ => (None, None),
        };
        if let Some(owner) = owner {
            if let Some(field) = field
                && let Some((mut place, ty)) = self.call_input_place(owner)
                && self.lookup_field_type(&self.record_conversion_head(&ty), field).is_some()
            {
                place.fields.push(field.clone());
                return Some(List::from_iter([place]));
            }
            let ty = self.observed_operand_type(owner)
                .or_else(|| self.type_registry.lookup_expr(owner.span).cloned());
            if let Some(ty) = ty && self.reference_mode(&ty, owner.span).ok()?.is_some() {
                let mut targets = List::new();
                self.collect_reference_candidates(owner, &mut targets);
                if let Some(field) = field {
                    for target in &mut targets { target.fields.push(field.clone()); }
                }
                if !targets.is_empty() { return Some(targets); }
                // A reference field of an incoming referent may point to
                // separate caller storage. Keep its external lifetime bound.
                let (holder, _) = self.borrow_place(owner)?;
                let incoming = self.ctx.env.reference_candidates(&holder);
                return (!incoming.is_empty() && incoming.iter()
                    .all(|target| self.ctx.env.is_incoming_referent(target.binding)))
                    .then_some(incoming);
            }
        }
        let (holder, _) = self.borrow_place(destination)?;
        let ty = self.place_reference_head(&self.ctx.env.lookup(&holder)?.ty, destination.span).ok()?;
        if matches!(ty, Type::Pointer { .. } | Type::VolatilePointer { .. }) {
            let mut targets = self.ctx.env.raw_address_origins(&holder)?;
            let place = unparen(destination);
            let (deref, field) = match &place.kind {
                ExprKind::Field { expr, field } => (unparen(expr), Some(&field.name)),
                _ => (place, None),
            };
            let ExprKind::Unary { op: UnOp::Deref, expr } = &deref.kind else { return None };
            if !matches!(&unparen(expr).kind, ExprKind::Path(path) if path.as_ident()?.name == holder) {
                return None;
            }
            if let Some(field) = field {
                for target in &mut targets { target.fields.push(field.clone()); }
            }
            return Some(targets);
        }
        if self.reference_mode(&ty, destination.span).ok()?.is_some() {
            let targets = self.ctx.env.reference_candidates(&holder);
            return (!targets.is_empty()).then_some(targets);
        }
        Some(List::from_iter([self.ctx.env.record_source(&holder, false)?]))
    }

    /// The selected DerefMut can name an inline field or entirely different storage.
    /// A local guard is a lifetime bound only when its method proves the inline path.
    fn protocol_store_destination(
        &mut self, destination: &Expr, operand: &Expr, receiver: &Type,
    ) -> Option<RecordReceiver> {
        use crate::context::ReturnedValueNode;
        use verum_common::well_known_types::WellKnownProtocol;

        let protocol = self.source_operator_name(WellKnownProtocol::DerefMut)?;
        let (owner, implementation, index) = {
            let registry = self.protocol_checker.read();
            let path = Self::text_to_path(&protocol);
            let (selected, _) = registry.find_impl_with_substitution(receiver, &path)?;
            registry.method_source_for_implementation(selected, &"deref_mut".into())?
        };
        let verum_ast::decl::ImplItemKind::Function(function) = &implementation.items[index].kind else {
            return None;
        };
        let body = self.with_source_signature_scope(&owner, |checker| {
            super::returned_values::returned_value(checker, function)
        })?;
        let ReturnedValueNode::BorrowedField { input, fields, mutable: true } = body.nodes.get(body.result)? else {
            return None;
        };
        if !body.writes.is_empty() || !matches!(body.nodes.get(*input)?, ReturnedValueNode::Receiver) {
            return None;
        }
        let target = self.borrowed_input_field_type(
            &Type::reference(true, receiver.clone()), true, fields, operand.span,
        )?;
        let (mut origin, _) = self.call_input_place(operand)?;
        origin.fields.extend(fields.iter().cloned());

        let mut suffix = List::new();
        let mut step = unparen(destination);
        while !std::ptr::eq(step, operand) {
            match &step.kind {
                ExprKind::Field { expr, field } => {
                    suffix.push(InlineField::Named(field));
                    step = unparen(expr);
                }
                ExprKind::TupleIndex { expr, index } => {
                    suffix.push(InlineField::Tuple(*index, step.span));
                    step = unparen(expr);
                }
                ExprKind::Unary { op: UnOp::Deref, expr } if std::ptr::eq(unparen(expr), operand) => break,
                _ => return None,
            }
        }
        if !suffix.is_empty() && self.reference_mode(&target, operand.span).ok()?.is_some() {
            return None;
        }
        self.project_inline_fields(target, suffix, std::slice::from_mut(&mut origin), FieldProjection::Store)?;
        Some(origin)
    }

    fn retain_projected_store(
        &mut self,
        destination: &Expr,
        incoming: &[RecordReceiver],
        complete: bool,
    ) -> crate::Result<()> {
        let targets = if let Some((operand, receiver)) = self.protocol_store_receiver(destination)? {
            self.protocol_store_destination(destination, operand, &receiver).map(List::from_single)
        } else {
            self.projected_store_destinations(destination)
        };
        let inline = if !complete {
            self.call_input_place(destination).map(|(place, _)| place)
        } else { None };
        self.retain_addressed_store(targets, inline.as_ref(), incoming, complete, destination.span)?;
        self.retain_projected_cleanup_writes(destination, incoming, complete)
    }

    /// Account for post-construction field mutation on a local whose selected
    /// destructor may write stored loans through a carried writable borrow
    /// (e.g. `guard.input = &local` or `guard.target = &mut outer_cell`, T4327).
    fn retain_projected_cleanup_writes(
        &mut self,
        destination: &Expr,
        incoming: &[RecordReceiver],
        complete: bool,
    ) -> crate::Result<()> {
        let (root_expr, fields) = field_root(destination);
        let Some(root_name) = lexical_place_root(root_expr) else {
            return Ok(());
        };
        let Some(InlineField::Named(written_ident)) = fields.last() else {
            return Ok(());
        };
        let written_field = &written_ident.name;
        let Some(root_ty) = self.ctx.env.lookup(root_name).map(|s| s.ty.clone()) else {
            return Ok(());
        };
        let root_ty = self.unifier.apply(&root_ty);
        if !self.drop_may_write_loans(&root_ty, destination.span) {
            return Ok(());
        }
        let Some(root_place) = self.ctx.env.record_source(root_name, false) else {
            return Ok(());
        };
        let Ok(declarations) = self.extract_record_fields(&root_ty) else {
            return Ok(());
        };
        let assigned_is_writable_target = declarations
            .get(written_field)
            .is_some_and(|declared| self.may_store_writable_reference(declared));

        if assigned_is_writable_target {
            // `guard.target = &mut outer_cell`: retain guard's already-stored
            // loans into the newly assigned writable target.
            let mut existing = List::new();
            for (fname, fty) in &declarations {
                if fname == written_field || !self.carries_stored_loan(fty) {
                    continue;
                }
                let slot = RecordReceiver {
                    binding: root_place.binding,
                    fields: List::from_single(fname.clone()),
                };
                if let Some(origins) = self.ctx.env.inline_field_value_origins(&slot, false) {
                    for origin in origins {
                        if !existing.contains(&origin) {
                            existing.push(origin);
                        }
                    }
                }
            }
            if !existing.is_empty() && !incoming.is_empty() {
                let targets: List<RecordReceiver> = incoming
                    .iter()
                    .filter(|origin| {
                        self.ctx
                            .env
                            .storage_binding_type(origin.binding)
                            .is_none_or(|t| self.carries_stored_loan(&t))
                    })
                    .cloned()
                    .collect();
                if !targets.is_empty() {
                    self.retain_addressed_store(
                        Some(targets),
                        None,
                        &existing,
                        complete,
                        destination.span,
                    )?;
                }
            }
            return Ok(());
        }

        // `guard.input = &local`: retain the newly stored loan into every
        // writable target already carried by `guard`.
        if incoming.is_empty() {
            return Ok(());
        }
        let mut writable_targets = List::new();
        for (fname, fty) in &declarations {
            if fname == written_field || !self.may_store_writable_reference(fty) {
                continue;
            }
            let slot = RecordReceiver {
                binding: root_place.binding,
                fields: List::from_single(fname.clone()),
            };
            if let Some(origins) = self.ctx.env.inline_field_value_origins(&slot, true) {
                for origin in origins {
                    let can_store_loan = self
                        .ctx
                        .env
                        .storage_binding_type(origin.binding)
                        .is_none_or(|t| self.carries_stored_loan(&t));
                    if can_store_loan && !writable_targets.contains(&origin) {
                        writable_targets.push(origin);
                    }
                }
            }
        }
        if !writable_targets.is_empty() {
            self.retain_addressed_store(
                Some(writable_targets),
                None,
                incoming,
                complete,
                destination.span,
            )?;
        }
        Ok(())
    }

    fn retain_addressed_store(
        &mut self, targets: Option<List<RecordReceiver>>, inline: Option<&RecordReceiver>,
        incoming: &[RecordReceiver], complete: bool, span: verum_ast::Span,
    ) -> crate::Result<()> {
        let Some(targets) = targets else {
            self.refinement_evidence.invalidate_write(&[]);
            if complete && incoming.is_empty() { return Ok(()); }
            return Err(crate::TypeError::UnknownRecordOrigin { span });
        };
        self.refinement_evidence.invalidate_write(&targets);
        for target in targets {
            self.check_input_storage_retention(incoming, &target, span)?;
            let region = self.ctx.env.storage_loan_region(target.binding)
                .ok_or(crate::TypeError::UnknownRecordOrigin { span })?;
            self.retain_origins_in_region(incoming, region, span)?;
            self.ctx.env.insert_owned_slot_origins(&target, incoming);
            if !complete {
                let fields = if inline == Some(&target) { target.fields.as_slice() } else { &[] };
                self.ctx.env.invalidate_payload_origins(&target, fields, span);
            }
        }
        Ok(())
    }

    pub(super) fn writable_raw_element(&self, ty: &Type, span: verum_ast::Span) -> Option<Type> {
        match self.place_reference_head(ty, span).ok()? {
            Type::Pointer { mutable: true, inner } | Type::VolatilePointer { mutable: true, inner } => Some(*inner),
            _ => None,
        }
    }

    /// Only a type-preserving cast from an exclusive reference or an immutable
    /// pointer already derived from it identifies the original managed slot.
    pub(super) fn raw_store_destinations(&mut self, address: &Expr, element: &Type) -> Option<List<RecordReceiver>> {
        if element.contains_type(|ty| matches!(ty, Type::Unknown | Type::Placeholder { .. })) { return None; }
        let mut address = unparen(address);
        while let ExprKind::Cast { expr, .. } = &address.kind {
            let source = unparen(expr);
            let source_ty = self.type_registry.lookup_expr(expr.span)
                .or_else(|| self.type_registry.lookup_expr(source.span))?;
            let head = self.place_reference_head(source_ty, source.span).ok()?;
            match head {
                Type::Pointer { mutable: true, inner } | Type::VolatilePointer { mutable: true, inner }
                    if self.types_equivalent(&inner, element) => { address = source; }
                Type::Reference { mutable: true, inner } | Type::CheckedReference { mutable: true, inner }
                    if self.types_equivalent(&inner, element) => {
                    let target = if let ExprKind::Unary { op: UnOp::RefMut | UnOp::RefCheckedMut, expr } = &source.kind {
                        match &unparen(expr).kind {
                            ExprKind::Path(path) => self.ctx.env.record_source(path.as_ident()?.as_str(), false)?,
                            ExprKind::Field { expr: owner, field } => {
                                let (mut place, _) = self.call_input_place(owner)?;
                                place.fields.push(field.name.clone());
                                place
                            }
                            _ => return None,
                        }
                    } else { self.reference_result_origin(source)? };
                    return Some(List::from_iter([target]));
                }
                _ => return None,
            }
        }
        let ExprKind::Path(path) = &address.kind else { return None };
        self.ctx.env.raw_address_origins(path.as_ident()?.as_str())
    }

    fn retain_raw_store(&mut self, address: &Expr, value: &Expr, element: &Type, span: verum_ast::Span) -> crate::Result<()> {
        let targets = self.observed_raw_address(address);
        if !self.carries_stored_loan(element) {
            if !self.refinement_evidence.is_empty() {
                self.refinement_evidence.invalidate_write(targets.as_deref().unwrap_or(&[]));
            }
            return Ok(());
        }
        let incoming = self.observed_operand_origins(value);
        let complete = incoming.is_some() && self.observed_known_owned_payload(value);
        self.retain_addressed_store(targets, None, incoming.as_deref().unwrap_or(&[]), complete, span)
    }

    pub(super) fn check_raw_store_intrinsic(
        &mut self, operation: &'static verum_vbc::intrinsics::registry::Intrinsic,
        args: &[Expr], expression: &Expr,
    ) -> crate::Result<Type> {
        let span = expression.span;
        let [_, address, value] = args else {
            return Err(crate::TypeError::wrong_arg_count(operation.name.into(), 2, args.len().saturating_sub(1), span));
        };
        self.require_slot_access(operation.name, span)?;
        self.with_call_place_types(expression, &args[1..], |checker| {
            let pointer = checker.synth_expr(address)?.ty;
            let element = checker.writable_raw_element(&pointer, address.span)
                .ok_or_else(|| crate::TypeError::OtherWithCodeSpanned {
                    code: "E0444".into(), msg: format!("{} requires a writable pointer", operation.name).into(), span: address.span,
                })?;
            checker.check_expr(value, &element)?;
            let parameters = [pointer, element];
            checker.check_call_loans(&args[1..], Some(&parameters), None)?;
            checker.consume_affine_call_args(&args[1..], &parameters)?;
            checker.retain_raw_store(address, value, &parameters[1], span)?;
            Ok(Type::Unit)
        })
    }

    pub(super) fn check_declared_raw_store(&mut self, span: verum_ast::Span, args: &[Expr], params: &[Type], result: &Type) -> crate::Result<bool> {
        if *result != Type::Unit || params.len() != 2 || args.len() != 2 { return Ok(false); }
        let Some((op, order)) = self.direct_slot_operation(span, 2) else { return Ok(false) };
        let [pointer, payload] = order.as_slice() else { return Ok(false) };
        if !op.is_raw_pointer_store() || args.iter().any(|arg| self.deref_adjustments.contains_key(&arg.span))
        { return Ok(false); }
        let Some(element) = self.writable_raw_element(&params[*pointer], span) else { return Ok(false) };
        if !self.types_equivalent(&element, &params[*payload]) { return Ok(false); }
        self.retain_raw_store(&args[*pointer], &args[*payload], &element, span)?;
        Ok(true)
    }

    pub(super) fn retain_iteration_origin(&mut self, origin: &RecordReceiver, span: verum_ast::Span) -> crate::Result<()> {
        let (root, slot) = self.ctx.env.record_loan_target(origin.binding)
            .ok_or(crate::TypeError::UnknownRecordOrigin { span })?;
        let field = (!origin.fields.is_empty()).then(|| origin.fields.join("."));
        if !self.borrow_tracker.retain_place_loans(&root, slot, field.as_deref(), self.borrow_tracker.scope_depth()) {
            self.retain_origin(origin, None, span)?;
        }
        Ok(())
    }

    pub(super) fn retain_assignment_origins(
        &mut self,
        destination: &Expr, value: &Expr,
        origins: &[RecordReceiver],
        carries: bool,
        complete: bool,
    ) -> crate::Result<()> {
        let ExprKind::Path(path) = &unparen(destination).kind else {
            return if carries { self.retain_projected_store(destination, origins, complete) } else { Ok(()) };
        };
        let Some(holder) = path.as_ident() else {
            return if origins.is_empty() { Ok(()) } else {
                Err(crate::TypeError::UnknownRecordOrigin { span: destination.span })
            };
        };
        // Resolve the acquisition before moving its region. A dominating
        // assignment replaces the prior payload and its identity together.
        let mut loans = List::new();
        if !origins.is_empty() {
            loans = self.embedded_exclusive_loans(value);
            let region = self.ctx.env.binding_loan_region(&holder.name)
                .ok_or(crate::TypeError::UnknownRecordOrigin { span: destination.span })?;
            self.retain_origins_in_region(origins, region, destination.span)?;
        }
        if !self.ctx.env.replace_current_binding_origins(&holder.name, origins, complete, loans) && !origins.is_empty() {
            self.ctx.env.assign_reference_origins(&holder.name, origins, complete);
        }
        Ok(())
    }

    fn check_input_storage_retention(
        &self, origins: &[RecordReceiver], destination: &RecordReceiver, span: verum_ast::Span,
    ) -> crate::Result<()> {
        if self.ctx.env.is_incoming_referent(destination.binding) {
            for origin in origins {
                if let Some(var) = self.ctx.env.dropping_loan_storage(
                    origin.binding, true, self.closure_return_depth(),
                ) {
                    return Err(crate::TypeError::DanglingReference {
                        var, ref_span: span, drop_span: None,
                    });
                }
            }
        }
        Ok(())
    }

    fn retain_origins_in_region(
        &mut self,
        origins: &[RecordReceiver],
        region: usize,
        span: verum_ast::Span,
    ) -> crate::Result<()> {
        for origin in origins {
            let (root, slot) = self.ctx.env.record_loan_target(origin.binding)
                .ok_or(crate::TypeError::UnknownRecordOrigin { span })?;
            if self.ctx.env.storage_loan_region(origin.binding).is_some_and(|source| source > region) {
                if let Some((_, output)) = self.source_type_registration.consumed_mutation_scope
                    && self.current_function_return_span == Some(output)
                    && self.closure_return_depth().is_none()
                    && let Some(receiver) = self.ctx.env.record_source("self", false)
                    && self.ctx.env.referent_value_origins(origin).is_some_and(|origins| {
                        origins.iter().any(|source| source.binding == receiver.binding)
                    })
                {
                    // This local may contain a borrow of the consuming receiver.
                    // Its scope error still stands unless a second check of the
                    // entire default can prove the selected member's obligation.
                    self.source_type_registration.consumed_receiver_reborrows.insert(span);
                }
                return Err(crate::TypeError::DanglingReference {
                    var: root, ref_span: span, drop_span: None,
                });
            }
            let field = (!origin.fields.is_empty()).then(|| origin.fields.join("."));
            if !self.borrow_tracker.retain_place_loans(&root, slot, field.as_deref(), region) {
                self.retain_origin(origin, None, span)?;
                self.borrow_tracker.retain_place_loans(&root, slot, field.as_deref(), region);
            }
        }
        Ok(())
    }

    pub(super) fn with_result_borrow_scope(
        &mut self,
        infer: impl FnOnce(&mut Self) -> crate::Result<super::InferResult>,
    ) -> crate::Result<super::InferResult> {
        self.borrow_tracker.enter_scope();
        let result = infer(self);
        self.finish_result_borrow_scope(&result);
        result
    }

    pub(super) fn finish_result_borrow_scope(&mut self, result: &crate::Result<super::InferResult>) {
        if self.borrow_tracker.has_current_loans()
            && result.as_ref().is_ok_and(|result| self.carries_stored_loan(&self.unifier.apply(&result.ty)))
        {
            self.borrow_tracker.exit_scope_retaining_loans();
        } else {
            self.borrow_tracker.exit_scope();
        }
    }

    pub(super) fn reference_mode(
        &self,
        ty: &Type,
        span: verum_ast::Span,
    ) -> crate::Result<Option<bool>> {
        match ty {
            Type::Named { .. }
            | Type::Generic { .. }
            | Type::Var(_)
            | Type::Refined { .. }
            | Type::CapabilityRestricted { .. } => {
                Ok(reference_mutability(&self.place_reference_head(ty, span)?))
            }
            _ => Ok(reference_mutability(ty)),
        }
    }

    pub(super) fn is_shared_reference_head(
        &self,
        ty: &Type,
        span: verum_ast::Span,
    ) -> crate::Result<bool> {
        match ty {
            Type::Reference { mutable, .. } => Ok(!mutable),
            Type::Named { .. }
            | Type::Generic { .. }
            | Type::Var(_)
            | Type::Refined { .. }
            | Type::CapabilityRestricted { .. } => Ok(matches!(
                self.place_reference_head(ty, span)?,
                Type::Reference { mutable: false, .. }
            )),
            _ => Ok(false),
        }
    }

    pub(super) fn aggregate_origins(&mut self, value: &Expr, ty: &Type) -> List<RecordReceiver> {
        let mut found = List::new();
        if !self.carries_stored_loan(ty) {
            return found;
        }
        let value = unparen(value);
        if matches!(value.kind, ExprKind::Tuple(_) | ExprKind::Array(_) | ExprKind::Record { .. })
            && let Some(origins) = self.evaluated_value_origins.get(&value.span).and_then(|observed| observed.origins.as_ref())
        {
            return origins.clone();
        }
        match (&value.kind, ty) {
            (ExprKind::Tuple(values), Type::Tuple(types)) if values.len() == types.len() => {
                for (value, ty) in values.iter().zip(types) {
                    for origin in self.aggregate_origins(value, ty) {
                        if !found.contains(&origin) {
                            found.push(origin);
                        }
                    }
                }
            }
            (ExprKind::Record { fields, base, .. }, _)
                if let Ok(types) = self.extract_record_fields(ty) =>
            {
                for field in fields {
                    let nested = if let (Some(field_type), Some(value)) =
                        (types.get(&field.name.name), &field.value)
                    {
                        self.aggregate_origins(value, field_type)
                    } else {
                        self.ctx.env.reference_candidates(&field.name.name)
                    };
                    for origin in nested {
                        if !found.contains(&origin) {
                            found.push(origin);
                        }
                    }
                }
                if let Some(base) = base {
                    self.collect_reference_candidates(base, &mut found);
                }
            }
            _ => self.collect_reference_candidates(value, &mut found),
        }
        found
    }

    pub(super) fn check_borrowed_move(
        &mut self,
        name: &verum_common::Text,
        ty: &Type,
        span: verum_ast::Span,
    ) -> crate::Result<()> {
        if !self.borrow_tracker.has_live_loans() { return Ok(()); }
        let binding = self.ctx.env.flow_binding(name);
        if let Some(borrow) = self.borrow_tracker.overlapping_borrow(name, binding, None, true)
            && !self.protocol_checker.read().implements_protocol(
                ty,
                verum_common::well_known_types::WellKnownProtocol::Copy.as_str(),
            )
        {
            return Err(crate::TypeError::MoveWhileBorrowed {
                var: name.clone(),
                move_span: span,
                borrow_span: borrow.span,
            });
        }
        Ok(())
    }

    /// Capture the initializer before any destructured name can shadow it.
    pub(super) fn destructured_let_origins(
        &mut self, pattern: &verum_ast::Pattern, value: &Expr, ty: &Type,
    ) -> crate::Result<List<(Text, ReferenceOrigin)>> {
        if !matches!(pattern.kind, verum_ast::PatternKind::Tuple(_) | verum_ast::PatternKind::Record { .. })
            || !self.carries_stored_loan(ty)
            || self.reference_mode(ty, value.span)?.is_some()
        {
            return Ok(List::new());
        }
        let bindings = self.collect_pattern_bindings(pattern, ty)?;
        let (_, borrowed) = self.match_pattern_use(pattern, &bindings);
        let sources = self.aggregate_origins(value, ty);
        let complete = self.complete_slot_value_origins(value);
        let moved = self.moved_pattern_origins(&bindings, &borrowed, complete, complete, &sources, pattern.span)?;
        if !moved.is_empty() {
            self.check_temporary_binding(&sources, value.span)?;
            for source in &sources { self.retain_origin(source, None, value.span)?; }
        }
        Ok(moved)
    }

    /// Copying the stored shared reference from a variant of an exclusive
    /// input keeps the old payload's lifetime, independently of its slot.
    pub(super) fn copied_variant_reference_origins(
        &mut self, subject: &Expr, pattern: &verum_ast::Pattern, bindings: &[(Text, Type)],
    ) -> crate::Result<Option<List<RecordReceiver>>> {
        use verum_ast::pattern::{PatternKind, VariantPatternData};

        let PatternKind::Variant { data: Some(VariantPatternData::Tuple(parts)), .. } =
            &pattern.kind else { return Ok(None) };
        let ([part], [(binding, ty)]) = (parts.as_slice(), bindings) else { return Ok(None) };
        if !matches!(&part.kind, PatternKind::Ident { name, by_ref: false, subpattern: None, .. }
            if &name.name == binding) || !self.is_shared_reference_head(ty, part.span)? {
            return Ok(None);
        }
        let ExprKind::Unary { op: UnOp::Deref, expr: input } = &unparen(subject).kind else {
            return Ok(None);
        };
        let Some(name) = lexical_place_root(unparen(input)) else { return Ok(None) };
        let Some(declared) = self.ctx.env.lookup(name) else { return Ok(None) };
        if !matches!(self.place_reference_head(&declared.ty, input.span)?,
            Type::Reference { mutable: true, .. }) {
            return Ok(None);
        }
        let Some((place, _)) = self.call_input_place(input) else { return Ok(None) };
        if !place.fields.is_empty() || !self.ctx.env.storage_has_payload_origins(place.binding)
            || self.ctx.env.unverified_payload_write(&place).is_some() {
            return Ok(None);
        }
        Ok(self.ctx.env.exchanged_value_origins(&place))
    }

    /// A moved component can carry the aggregate's existing loans. An explicit
    /// ref pattern borrows its storage and is handled by the place-borrow rules.
    pub(super) fn moved_pattern_origins(
        &mut self, bindings: &[(Text, Type)], borrowed: &[super::patterns::PatternBorrow],
        complete_owned: bool, complete_shared_ref: bool, sources: &[RecordReceiver], span: verum_ast::Span,
    ) -> crate::Result<List<(Text, ReferenceOrigin)>> {
        let mut moved = List::new();
        if !complete_owned && !complete_shared_ref && sources.is_empty() { return Ok(moved); }
        for (name, ty) in bindings {
            if !self.carries_stored_loan(ty) || borrowed.iter().any(|entry| &entry.name == name) {
                continue;
            }
            let origin = if complete_owned && self.reference_mode(ty, span)?.is_none() {
                ReferenceOrigin::OwnedPayload(sources.into())
            } else if complete_shared_ref && self.is_shared_reference_head(ty, span)? {
                // Moving or projecting a shared reference from a complete subject
                // keeps its lifetime bounds without claiming a writable address.
                ReferenceOrigin::BorrowBounds(sources.into())
            } else if !sources.is_empty() {
                ReferenceOrigin::Candidates(sources.into())
            } else {
                continue;
            };
            moved.push((name.clone(), origin));
        }
        Ok(moved)
    }

    /// Retaining a named managed or checked mutable reference transfers
    /// the handle, not ownership of its referent. A conversion that reads
    /// through the path is not a transfer of that binding.
    pub(super) fn move_named_handle(&mut self, value: &Expr) -> crate::Result<()> {
        let operand = unparen(value);
        if let Some(name) = lexical_place_root(operand)
            && !self.deref_adjustments.contains_key(&value.span)
            && !self.deref_adjustments.contains_key(&operand.span)
            && let Some(ty) = self.affine_tracker.affine_binding_type(name)
            && self.is_exclusive_owned_component(ty)
        {
            self.check_borrowed_move(&Text::from(name), &ty.clone(), operand.span)?;
            self.affine_tracker.use_value(name, operand.span)?;
        }
        Ok(())
    }

    fn take_moved_handle_loan(
        &mut self, name: &str, site: verum_ast::Span,
    ) -> Option<crate::context::LiteralLoan> {
        if !self.affine_tracker.transferred_at(name, site) { return None; }
        let origin = self.ctx.env.record_source(name, true)?;
        let (target, slot) = self.ctx.env.record_loan_target(origin.binding)?;
        let field = (!origin.fields.is_empty()).then(|| origin.fields.join("."));
        let id = self.borrow_tracker.take_held_exclusive_loan(name, &target, slot, field.as_deref())?;
        Some((origin, id))
    }

    /// A place and a computed temporary keep their own acquisitions. Reading
    /// this evidence does not consume either operand or authorize a move.
    fn payload_loans(&mut self, value: &Expr) -> Option<Shared<List<crate::context::LiteralLoan>>> {
        let value = unparen(value);
        if self.deref_adjustments.contains_key(&value.span) { return None; }
        match &value.kind {
            ExprKind::Path(path) => self.ctx.env.literal_loans(&path.as_ident()?.name),
            ExprKind::Call { .. } | ExprKind::MethodCall { .. } =>
                self.evaluated_value_origins.get(&value.span)?.exclusive.clone(),
            _ => None,
        }
    }

    /// Only an acquisition made by this value, or a proved transfer from
    /// its exact holder, can supply an existing loan.
    fn embedded_exclusive_loans(&mut self, value: &Expr) -> List<crate::context::LiteralLoan> {
        let mut pending = List::from_single(value);
        let mut acquired = List::new();
        while let Some(value) = pending.pop() {
            let value = unparen(value);
            match &value.kind {
                ExprKind::Tuple(parts) | ExprKind::Array(verum_ast::expr::ArrayExpr::List(parts)) => {
                    pending.extend(parts.iter());
                }
                ExprKind::Path(_) => {
                    if let Some(name) = lexical_place_root(value) {
                        if let Some(loan) = self.take_moved_handle_loan(name, value.span) {
                            acquired.push(loan);
                        } else if self.affine_tracker.transferred_at(name, value.span)
                            && let Some(loans) = self.payload_loans(value)
                        {
                            acquired.extend(loans.iter().filter(|(_, id)|
                                self.borrow_tracker.is_unheld_exclusive_loan(*id)).cloned());
                        }
                    }
                }
                ExprKind::Record { fields, .. } => {
                    for field in fields {
                        if let Some(expr) = &field.value {
                            pending.push(expr);
                        } else if let Some(loan) = self.take_moved_handle_loan(
                            &field.name.name, field.name.span,
                        ) {
                            acquired.push(loan);
                        }
                    }
                }
                ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. }
                    if self.type_registry.constructed_value(value.span).is_some() =>
                {
                    pending.extend(args.iter());
                }
                ExprKind::Call { .. } | ExprKind::MethodCall { .. } => {
                    if let Some(loans) = self.payload_loans(value) {
                        acquired.extend(loans.iter().filter(|(_, id)|
                            self.borrow_tracker.is_unheld_exclusive_loan(*id)).cloned());
                    }
                }
                ExprKind::Unary { op: UnOp::RefMut | UnOp::RefCheckedMut, expr } => {
                    // Use the same place projection as acquisition. A dynamic
                    // subscript keeps the enclosing loan at its original width.
                    let Some((root, path)) = self.borrow_place(expr) else { continue; };
                    let binding = self.ctx.env.flow_binding(&root);
                    let Some(id) = self.borrow_tracker.fresh_exclusive_loan(&root, binding, path.as_deref(), value.span) else {
                        continue;
                    };
                    let Some(mut origin) = self.ctx.env.record_source(&root, false) else { continue; };
                    if let Some(path) = path {
                        origin.fields.extend(path.split('.').map(Text::from));
                    }
                    acquired.push((origin, id));
                }
                _ => {}
            }
        }
        acquired
    }

    /// Read the subject's own saved acquisitions before a pattern can
    /// shadow it. Never infer them from the name of an overlapping place.
    pub(super) fn literal_subject_loans(
        &mut self, subject: &Expr,
    ) -> Option<verum_common::Shared<List<crate::context::LiteralLoan>>> {
        let subject = unparen(subject);
        if self.deref_adjustments.contains_key(&subject.span) { return None; }
        if let Some(loans) = self.payload_loans(subject) { return Some(loans); }
        // Match can consume a constructor temporary directly. Require the
        // same declaration and live acquisition evidence as a let binding.
        self.type_registry.constructed_value(subject.span)?;
        let loans = self.embedded_exclusive_loans(subject);
        (!loans.is_empty()).then(|| verum_common::Shared::new(loans))
    }

    pub(super) fn bind_aggregate_result(
        &mut self,
        value: &Expr,
        ty: &Type,
        acquired: &mut List<crate::context::LiteralLoan>,
    ) -> crate::Result<Option<ReferenceOrigin>> {
        if self.reference_mode(ty, value.span)?.is_some() || !self.carries_stored_loan(ty) {
            return Ok(None);
        }
        let sources = self.aggregate_origins(value, ty);
        self.check_temporary_binding(&sources, value.span)?;
        if !sources.is_empty() {
            *acquired = self.embedded_exclusive_loans(value);
            for source in &sources {
                if !acquired.iter().any(|(origin, _)| origin == source) {
                    self.retain_origin(source, None, value.span)?;
                }
            }
            // As with retain_origin, the aggregate keeps these loans in its
            // lexical region. Do not link just its final field to a holder.
            self.borrow_tracker.clear_last_borrow();
        }
        if let Some(fields) = self.evaluated_value_origins.get(&unparen(value).span)
            .filter(|observed| observed.complete).and_then(|observed| observed.fields.as_ref())
        {
            Ok(Some(ReferenceOrigin::OwnedRecord {
                origins: sources,
                fields: fields.clone(),
            }))
        } else if self.complete_slot_value_origins(value) {
            Ok(Some(ReferenceOrigin::OwnedPayload(sources.into_boxed_slice())))
        } else {
            Ok((!sources.is_empty()).then(|| ReferenceOrigin::Candidates(sources.into_boxed_slice())))
        }
    }

    pub(super) fn closure_return_depth(&self) -> Option<usize> {
        self.closure_return_scope.as_ref().map(|scope| scope.depth)
    }

    /// A break operand leaves every lexical scope up to its target loop.
    /// Resolve bindings now, before a nested block or pattern loses its names.
    /// Loans that survive the jump remain attached to the loop expression.
    pub(super) fn record_break_origins(
        &mut self,
        owner: verum_ast::Span,
        value: &Expr,
        ty: &Type,
        loop_depth: usize,
        region: usize,
    ) -> crate::Result<()> {
        let origins = self.aggregate_origins(value, ty);
        for source in &origins {
            if let Some(var) = self.ctx.env.dropping_loan_storage(
                source.binding, true, Some(loop_depth + 1),
            ) {
                return Err(crate::TypeError::DanglingReference {
                    var, ref_span: self.escaping_operand_span(value, source), drop_span: None,
                });
            }
        }
        self.retain_origins_in_region(&origins, region, value.span)?;
        let complete = self.complete_slot_value_origins(value);
        self.record_owned_value_origins(owner, Some(origins), complete);
        Ok(())
    }

    pub(super) fn check_aggregate_escape(
        &mut self,
        expr: &Expr,
        ty: &Type,
        returning: bool,
    ) -> crate::Result<()> {
        for source in self.aggregate_origins(expr, ty) {
            // A copied capture gets an extra slot origin to prevent a second
            // invocation from lending the same mutable storage twice. A path
            // over a rigid parameter cannot identify that storage as its
            // carrier. Keep the actual payload origins and every projection
            // (including &T) subject to the ordinary lifetime checks.
            if returning && source.fields.is_empty()
                && self.closure_return_scope.as_ref().is_some_and(|scope| scope.copied_slots.contains(&source.binding))
                && matches!(ty, Type::Eq { .. } | Type::PathType { .. })
            {
                let applied = self.unifier.apply(ty);
                let mut carrier = &applied;
                while let Type::Eq { ty: inner, .. } | Type::PathType { space: inner, .. } = carrier {
                    carrier = inner;
                }
                if matches!(carrier, Type::Var(var) if self.unifier.is_rigid(*var)) {
                    continue;
                }
            }
            if returning && self.closure_return_scope.as_ref().is_some_and(|scope| scope.mutable_origins.iter().any(|capture|
                capture.binding == source.binding
                    && (capture.fields.starts_with(&source.fields) || source.fields.starts_with(&capture.fields))))
                && let Some(var) = self.ctx.env.record_storage_name(source.binding)
            {
                return Err(crate::TypeError::DanglingReference {
                    var, ref_span: self.escaping_operand_span(expr, &source), drop_span: None,
                });
            }
            if let Some(var) = self
                .ctx
                .env
                .dropping_loan_storage(source.binding, returning, self.closure_return_depth())
            {
                return Err(crate::TypeError::DanglingReference {
                    var,
                    ref_span: self.escaping_operand_span(expr, &source),
                    drop_span: None,
                });
            }
        }
        Ok(())
    }

    /// Narrow the error to an operand observed to carry this exact loan.
    /// Re-reading a place here could attribute an earlier field's loan to a
    /// later assignment. Missing observations leave the enclosing span intact.
    fn escaping_operand_span(&self, expression: &Expr, source: &RecordReceiver) -> verum_ast::Span {
        let carries = |span| self.evaluated_value_origins.get(&span)
            .and_then(|observed| observed.origins.as_ref()).is_some_and(|origins| origins.contains(source));
        let mut value = expression;
        loop {
            let next = match &unparen(value).kind {
                ExprKind::Record { fields, base, .. } => {
                    let mut child = None;
                    for field in fields {
                        match &field.value {
                            Some(value) if carries(value.span) => { child = Some(value); break; }
                            None if carries(field.span) => return field.name.span,
                            _ => {}
                        }
                    }
                    child.or_else(|| base.as_deref().filter(|base| carries(base.span)))
                }
                ExprKind::Tuple(values) | ExprKind::Array(verum_ast::ArrayExpr::List(values)) =>
                    values.iter().find(|child| carries(child.span)),
                ExprKind::Array(verum_ast::ArrayExpr::Repeat { value, .. }) =>
                    Some(value.as_ref()).filter(|child| carries(child.span)),
                _ => None,
            };
            let Some(child) = next else { return value.span };
            value = child;
        }
    }

    /// Reading a shared reference from an owned record copies the stored loan.
    /// A borrow of the slot itself still depends on the record's lifetime.
    fn returns_stored_reference_field(&mut self, value: &Expr, result: &Type) -> bool {
        let ExprKind::Field { expr: owner, field } = &value.kind else { return false };
        if self.deref_adjustments.contains_key(&value.span) {
            return false;
        }
        let (mut place, owner_ty, complete) = if let Some((place, reference)) = self.exact_record_field_referent(owner) {
            let complete = self.ctx.env.storage_has_payload_origins(place.binding);
            (place, reference, complete)
        } else {
            if !matches!(&unparen(owner).kind, ExprKind::Path(_)) {
                return false;
            }
            let Some((place, owner_ty)) = self.call_input_place(owner) else { return false };
            if !place.fields.is_empty() {
                return false;
            }
            let complete = match self.reference_mode(&owner_ty, owner.span) {
                Ok(None) => self.complete_slot_value_origins(value),
                Ok(Some(_)) => self.ctx.env.is_incoming_referent(place.binding)
                    && self.ctx.env.storage_has_payload_origins(place.binding),
                Err(_) => false,
            };
            (place, owner_ty, complete)
        };
        let Some(declared) = self.lookup_field_type(&self.record_conversion_head(&owner_ty), &field.name) else { return false };
        place.fields.push(field.name.clone());
        if !self.types_equivalent(result, &declared)
            || !matches!(self.is_shared_reference_head(&declared, value.span), Ok(true))
            || self.ctx.env.unverified_payload_write(&place).is_some()
            || !complete
        {
            return false;
        }
        matches!(self.projected_value_origins(value), ProjectionOrigins::Known(origins) if !origins.is_empty())
    }

    pub(super) fn check_return_value_loans(
        &mut self,
        expr: &Expr,
        ty: &Type,
        span: verum_ast::Span,
    ) -> crate::Result<()> {
        self.check_aggregate_escape(expr, ty, true)?;
        // A consumed or scoped receiver can return a reference it already held.
        // The aggregate check above visits every observed origin, including
        // short-lived storage. Other calls keep the lexical receiver bound.
        let value = unparen(expr);
        let complete_receiver_result = matches!(value.kind, ExprKind::MethodCall { .. })
            && (self.type_registry.consumes_receiver(value.span) || self.selected_scoped_inputs(value.span)?.receiver)
            && self.evaluated_value_origins.get(&value.span)
                .is_some_and(|access| access.complete && access.origins.is_some());
        if self.reference_mode(ty, span)?.is_some() && !complete_receiver_result
            && !self.returns_stored_reference_field(value, ty)
        {
            self.check_return_lifetime(expr, span)?;
        }
        if self.collects_returned_loan_inputs() {
            let names = self.return_loan_input_names(expr, ty);
            let proof = self.source_type_registration.returned_loan_inputs.as_mut().unwrap();
            proof.saw_return = true;
            match (proof.names.as_mut(), names) {
                (Some(all), Some(names)) => all.extend(names),
                _ => proof.names = None,
            }
        }
        Ok(())
    }

    fn collects_returned_loan_inputs(&self) -> bool {
        self.source_type_registration.returned_loan_inputs.as_ref().is_some_and(|proof|
            Some(proof.signature) == self.current_function_return_span
                && self.borrow_tracker.current_closure_id().is_none())
    }

    /// Read the evaluated return while all pattern bindings still exist. Only
    /// exhaustive payload observations or actual incoming reference places
    /// can exclude a different argument from the result.
    fn return_loan_input_names(&mut self, expr: &Expr, ty: &Type) -> Option<List<verum_common::Text>> {
        if !self.carries_stored_loan(ty)
            || super::returned_values::is_empty_source_variant(self, expr, ty)
        {
            return Some(List::new());
        }
        let value = unparen(expr);
        let origins = if let ExprKind::Unary { op: UnOp::Ref, expr: place } = &value.kind {
            let origin = if let Some((origin, stored)) = self.call_input_place(place) {
                if self.reference_mode(&stored, place.span).ok()?.is_some() { return None; }
                origin
            } else {
                self.interior_storage_of_place(place)?
            };
            List::from_single(origin)
        } else {
            let complete = self.evaluated_value_origins.get(&value.span)
                .is_some_and(|observed| observed.complete && observed.origins.is_some())
                || matches!(value.kind, ExprKind::Path(_)) && self.complete_slot_value_origins(value);
            if !complete { return None; }
            self.aggregate_origins(value, ty)
        };
        origins.into_iter().map(|origin| {
            let (name, binding) = self.ctx.env.loan_input_source(origin.binding)?;
            let parameter = self.ctx.env.record_source(&name, true)?;
            (parameter.binding == binding && self.current_function_params.contains(&name))
                .then_some(name)
        }).collect()
    }

    /// Unlike a witness identity, a lifetime restriction may conservatively
    /// retain several input loans when a callee can choose its return value.
    pub(super) fn bind_reference_result(
        &mut self,
        value: &Expr,
        holder: &str,
        shared: bool,
    ) -> crate::Result<Option<ReferenceOrigin>> {
        if !shared && let Some(name) = lexical_place_root(value) {
            self.move_named_handle(value)?;
            if let Some((_, id)) = self.take_moved_handle_loan(name, unparen(value).span) {
                self.borrow_tracker.register_holder(holder, id);
            }
        }
        if let Some(origin) = self.reference_result_origin(value) {
            self.check_temporary_binding(std::slice::from_ref(&origin), value.span)?;
            match &unparen(value).kind {
                ExprKind::MethodCall { receiver, args, .. } => self.retain_call_result_place(
                    &origin, holder, !shared, value.span,
                    std::iter::once(receiver.as_ref()).chain(args),
                )?,
                ExprKind::Call { args, .. } if !shared => self.retain_call_result_place(
                    &origin, holder, true, value.span, args.iter(),
                )?,
                ExprKind::Call { .. } | ExprKind::Path(_) if shared => {
                    self.retain_origin(&origin, Some(holder), value.span)?;
                }
                _ => {}
            }
            return Ok(Some(ReferenceOrigin::Exact(origin)));
        }
        if !shared
            && let ExprKind::MethodCall { receiver, args, .. } = &unparen(value).kind
            && args.is_empty() && self.type_registry.explicit_input_target(value.span).is_none()
            && !self.deref_adjustments.contains_key(&receiver.span)
            && let Some(carrier) = self.call_input_place(receiver).map(|(place, _)| place)
                .or_else(|| self.interior_storage_of_place(receiver))
            && self.borrows_owned_receiver_storage(value.span)
        {
            // A runtime index or heap slot has no exact record identity. Its
            // owner still bounds both this handle and later writes through it.
            self.check_temporary_binding(std::slice::from_ref(&carrier), value.span)?;
            self.retain_call_result_place(&carrier, holder, true, value.span, std::iter::once(receiver.as_ref()))?;
            return Ok(Some(ReferenceOrigin::Interior(carrier)));
        }
        if !shared {
            self.retain_exclusive_callback_inputs(value, holder)?;
        }
        if shared && let Some(storage) = self.interior_storage_of_reference(value) {
            self.check_temporary_binding(std::slice::from_ref(&storage), value.span)?;
            self.retain_origin(&storage, Some(holder), value.span)?;
            return Ok(Some(ReferenceOrigin::Interior(storage)));
        }
        let mut candidates = List::new();
        self.collect_reference_candidates(value, &mut candidates);
        self.check_temporary_binding(&candidates, value.span)?;
        if shared {
            for source in &candidates {
                self.retain_origin(source, Some(holder), value.span)?;
            }
            if self.complete_slot_value_origins(value) {
                return Ok(Some(ReferenceOrigin::BorrowBounds(candidates.into_boxed_slice())));
            }
        } else if let ExprKind::MethodCall { receiver, args, .. } = &unparen(value).kind
            && self.type_registry.explicit_input_target(value.span).is_none()
        {
            // A borrowed receiver can lend its place. A consumed receiver can
            // forward a previously acquired exclusive loan in its payload.
            let place_only = args.is_empty() && !self.deref_adjustments.contains_key(&receiver.span);
            let only_shared_inputs = place_only
                && self.type_registry.callable_declaration(value.span).is_some_and(|(_, declaration)|
                    declaration.body.is_some() && super::callable_properties::has_explicit_source_semantics(declaration))
                && matches!(self.type_registry.lookup_call_target(value.span),
                    Some(Type::Function { contexts, params, return_type, .. }) if params.is_empty()
                        && contexts.as_ref().is_none_or(|required| required.is_empty())
                        && matches!(return_type.as_ref(), Type::Reference { mutable: true, inner }
                            if !self.may_supply_call_borrow(inner)))
                && matches!(self.type_registry.declared_receiver(value.span),
                    Some(Type::Reference { mutable: true, inner }) if !self.may_expose_external_exclusive(inner));
            let exclusive_owner = if only_shared_inputs || (place_only && self.lends_guarded_field(value.span))
            {
                self.call_input_place(receiver).map(|(owner, _)| owner)
            } else { None };
            if let Some(owner) = &exclusive_owner && !candidates.contains(owner) {
                self.check_temporary_binding(std::slice::from_ref(owner), value.span)?;
                candidates.push(owner.clone());
            }
            for origin in &candidates {
                if candidates.iter().any(|other| other.binding == origin.binding
                    && other.fields.len() < origin.fields.len() && origin.fields.starts_with(&other.fields))
                { continue; }
                // Existing shared loans still bound the result's lifetime.
                // A plain shared referent supplies no exclusive access to it.
                let mutable = exclusive_owner.as_ref().is_none_or(|owner| owner.binding == origin.binding);
                self.retain_call_result_place(origin, holder, mutable, value.span,
                    std::iter::once(receiver.as_ref()).chain(args))?;
            }
        }
        Ok((!candidates.is_empty())
            .then(|| ReferenceOrigin::Candidates(candidates.into_boxed_slice())))
    }

    /// An opaque function value can return an exclusive subreference of any
    /// of its exclusive inputs. Keep each known input place loaned to the
    /// returned handle, independently of which one the callback selected.
    fn retain_exclusive_callback_inputs(&mut self, value: &Expr, holder: &str) -> crate::Result<()> {
        let value = unparen(value);
        let ExprKind::Call { func, args, .. } = &value.kind else { return Ok(()) };
        if self.type_registry.callable_declaration(value.span).is_some() {
            return Ok(());
        }
        let signature = self.type_registry.lookup_call_target(value.span).cloned().or_else(|| {
            self.observed_operand_type(func).and_then(|ty| match ty {
                Type::Var(binder) => self.unifier.rigid_fn_bound(binder),
                ty => Some(ty),
            })
        });
        let Some(Type::Function { params, .. }) = signature else { return Ok(()) };
        for (argument, parameter) in args.iter().zip(&params) {
            if self.reference_mode(parameter, argument.span)? != Some(true) {
                continue;
            }
            let place = self.reborrow_input_place(argument);
            if let Some((origin, _)) = self.call_input_place(place) {
                self.retain_call_result_place(
                    &origin, holder, true, value.span, std::iter::once(place),
                )?;
            }
        }
        Ok(())
    }

    fn reborrow_input_place<'a>(&self, input: &'a Expr) -> &'a Expr {
        let input = unparen(input);
        let ExprKind::Unary {
            op: UnOp::RefMut | UnOp::RefCheckedMut | UnOp::RefUnsafeMut, expr,
        } = &input.kind else { return input };
        let place = unparen(expr);
        // A built-in reborrow uses the parent handle's permission.
        // A user-defined Deref may select different storage.
        if let ExprKind::Unary { op: UnOp::Deref, expr } = &place.kind
            && let Some(ty) = self.type_registry.lookup_expr(expr.span)
            && self.reference_mode(ty, expr.span).is_ok_and(|mode| mode == Some(true))
        {
            return unparen(expr);
        }
        place
    }

    fn retain_call_result_place<'a>(
        &mut self,
        origin: &RecordReceiver,
        holder: &str,
        mutable: bool,
        span: verum_ast::Span,
        inputs: impl Iterator<Item = &'a Expr>,
    ) -> crate::Result<()> {
        self.acquire_call_result_place(origin, Some(holder), mutable, span, inputs)?;
        Ok(())
    }

    fn acquire_call_result_place<'a>(
        &mut self,
        origin: &RecordReceiver,
        holder: Option<&str>,
        mutable: bool,
        span: verum_ast::Span,
        mut inputs: impl Iterator<Item = &'a Expr>,
    ) -> crate::Result<crate::aliasing::RefId> {
        let (storage, slot) = self.ctx.env.record_loan_target(origin.binding)
            .ok_or(crate::TypeError::UnknownRecordOrigin { span })?;
        let through = inputs.find_map(|input| {
            let input = self.reborrow_input_place(input);
            let name = lexical_place_root(field_root(input).0)?;
            if name == storage.as_str() && self.ctx.env.flow_binding(&storage) == Some(slot) {
                return None;
            }
            let (argument, _) = self.call_input_place(input)?;
            let root = self.ctx.env.record_source(name, true)?;
            (argument.binding == origin.binding && origin.fields.starts_with(&argument.fields)
                && root.binding == origin.binding && origin.fields.starts_with(&root.fields))
                .then(|| (Text::from(name), root.fields.len()))
        });
        let through = through.as_ref().map(|(name, start)| {
            (name, self.ctx.env.flow_binding(name), &origin.fields.as_slice()[*start..])
        });
        self.borrow_tracker.retain_returned_place(holder, (storage, slot, &origin.fields), through, mutable, span)
    }

    pub(super) fn observe_match_arm_origins(&mut self, body: &Expr, needed: bool) {
        if body.span.is_empty() {
            return;
        }
        if !needed {
            // A shared expansion site cannot authenticate a different binding.
            if let Some(previous) = self.evaluated_value_origins.get_mut(&body.span) {
                previous.origins = None;
                previous.complete = false;
            }
            return;
        }
        if self
            .evaluated_value_origins
            .get(&body.span)
            .is_some_and(|observed| observed.complete && observed.origins.is_some())
        {
            return;
        }
        let origins = self.match_value_origins(body);
        self.record_evaluated_origins(body.span, origins);
    }

    pub(super) fn record_evaluated_origins(
        &mut self,
        span: verum_ast::Span,
        origins: Option<List<RecordReceiver>>,
    ) {
        self.record_owned_value_origins(span, origins, false);
    }

    /// Reused expansion sites can union possible loans but keep completeness
    /// only when every evaluation supplied an exhaustive set.
    pub(super) fn record_owned_value_origins(
        &mut self,
        span: verum_ast::Span,
        origins: Option<List<RecordReceiver>>,
        complete: bool,
    ) {
        self.record_payload_fields(span, origins, complete, None);
    }

    fn record_payload_fields(
        &mut self,
        span: verum_ast::Span,
        origins: Option<List<RecordReceiver>>,
        complete: bool,
        fields: Option<RecordFieldOrigins>,
    ) {
        if span.is_empty() {
            return;
        }
        self.evaluated_value_origins
            .entry(span)
            .and_modify(|previous| {
                previous.complete &= complete;
                match (previous.fields.as_mut(), fields.as_ref()) {
                    (Some(saved), Some(observed)) if saved.len() == observed.len()
                        && saved.keys().all(|field| observed.contains_key(field)) =>
                    {
                        for (field, retained) in saved {
                            retained.merge(&observed[field]);
                        }
                    }
                    _ => previous.fields = None,
                }
                match (previous.origins.as_mut(), origins.as_ref()) {
                    (Some(known), Some(observed)) => {
                        for origin in observed {
                            if !known.contains(origin) {
                                known.push(origin.clone());
                            }
                        }
                    }
                    _ => previous.origins = None,
                }
            })
            .or_insert(EvaluatedValueOrigins { origins, complete, fields, exclusive: None });
    }

    pub(super) fn observe_closure_capture_origins(
        &mut self,
        span: verum_ast::Span,
        captures: &[(verum_common::Text, Option<verum_common::Text>, crate::aliasing::CaptureMode, verum_ast::Span)],
        returns_shared_capture: bool,
        is_move: bool,
    ) -> ClosureCaptures {
        let mut origins = List::new();
        let mut copied = List::new();
        let mut mutable_origins = List::new();
        let mut known_shared_moves = is_move && !captures.is_empty();
        for (name, _, mode, capture_span) in captures {
            let Some(scheme) = self.ctx.env.lookup(name).cloned() else {
                known_shared_moves = false;
                continue;
            };
            let carries_loans = self.carries_stored_loan(&scheme.ty);
            let mutable = *mode == crate::aliasing::CaptureMode::MutBorrow
                || self.ctx.env.binding_place_is_mutable(name);
            if known_shared_moves {
                known_shared_moves = !mutable
                    && matches!(self.unifier.apply(&scheme.ty), Type::Reference { mutable: false, inner }
                        if !self.carries_stored_loan(&inner))
                    && self.ctx.env.record_source(name, true).is_some()
                    && self.ctx.env.record_source(name, false)
                        .is_some_and(|place| self.ctx.env.storage_has_payload_origins(place.binding));
            }
            // Mutable capture cells do not have an owned lifecycle receipt.
            // Keep their source storage until that boundary is established.
            if mutable
                && let Some(origin) = self.ctx.env.record_source(name, false)
            {
                if !origins.contains(&origin) { origins.push(origin.clone()); }
                if !mutable_origins.contains(&origin) { mutable_origins.push(origin); }
            }
            // Immutable captures copy their values, including any references
            // in those values. A scalar capture does not borrow its old slot.
            let observed = carries_loans && self.ctx.env.record_source(name, false)
                .is_some_and(|place| self.check_payload_origin_observation(&place, *capture_span));
            let mut payloads = if carries_loans {
                self.ctx.env.reference_candidates(name)
            } else { List::new() };
            // Copying a callable retains its environment. Its old invocation slot
            // only bounds a loan produced by calling it or borrowing that slot.
            if is_move && !mutable && self.is_callable_value(&scheme.ty)
                && let Some(slot) = self.ctx.env.record_source(name, false)
                && self.ctx.env.is_copied_callable_slot(slot.binding)
            {
                payloads.retain(|origin| origin != &slot);
            }
            for origin in &payloads {
                if !origins.contains(origin) { origins.push(origin.clone()); }
                if mutable && self.may_store_writable_reference(&scheme.ty) && !mutable_origins.contains(origin) {
                    mutable_origins.push(origin.clone());
                }
            }
            if !mutable && self.ctx.env.binding_loan_region(name).is_some()
                && !copied.iter().any(|capture: &CopiedCapture| &capture.name == name)
            {
                let indexed_callable = if self.is_callable_value(&scheme.ty) {
                    self.ctx.env.visible_flow_id(name)
                        .and_then(|binding| self.source_type_registration.body_terms.get(&binding)).cloned()
                } else {
                    None
                };
                // Moving a fully observed owned value preserves the loans in
                // that value. Borrowing its new capture slot is a separate loan.
                let owns_observed_payload = is_move && observed
                    && self.ctx.env.binding_has_payload_origins(name)
                    && self.reference_mode(&scheme.ty, *capture_span).is_ok_and(|mode| mode.is_none())
                    && !self.may_store_writable_reference(&scheme.ty);
                let exclusive_target = if is_move && matches!(scheme.ty, Type::Reference { mutable: true, .. }) {
                    self.ctx.env.record_source(name, true)
                } else {
                    None
                };
                copied.push(CopiedCapture {
                    name: name.clone(), scheme, origins: payloads, indexed_callable, owns_observed_payload,
                    exclusive_target,
                });
            }
        }
        // A callback that stores only one incoming shared reference carries
        // exactly that loan when it replaces an owned record field.
        let complete = known_shared_moves || returns_shared_capture && captures.len() == 1
            && mutable_origins.is_empty()
            && matches!(origins.as_slice(), [origin] if self.ctx.env.is_incoming_referent(origin.binding));
        self.record_owned_value_origins(span, Some(origins), complete);
        ClosureCaptures { copied, mutable_origins }
    }

    pub(super) fn bind_copied_capture_values(&mut self, captures: List<CopiedCapture>, invoked_once: bool) {
        for mut capture in captures {
            // Formation copies an immutable capture into distinct owned
            // storage. Its payload keeps the old loans; taking its address
            // borrows this new slot, not the captured reference's referent.
            // A closure that only returns its captured incoming shared reference
            // stores no exclusive capability in the callable slot.
            let can_lend_exclusively = !capture.scheme.returns_shared_capture
                && self.may_store_writable_reference(&capture.scheme.ty)
                && !self.parameter_has_copy_bound(&capture.scheme.ty);
            let transfers_reference = invoked_once && matches!(capture.scheme.ty,
                Type::Reference { mutable: true, .. } | Type::CheckedReference { mutable: true, .. });
            let callable = self.is_callable_value(&capture.scheme.ty);
            let inherited_eq = self.ctx.env.lookup_eq_term_binding(&capture.name).cloned();
            self.ctx.env.insert(capture.name.clone(), capture.scheme);
            if let Some(eq_term) = inherited_eq {
                self.ctx.env.insert_eq_term_binding(capture.name.clone(), eq_term);
            }
            if let Some(term) = capture.indexed_callable
                && let Some(binding) = self.ctx.env.flow_binding(&capture.name)
            {
                self.source_type_registration.body_terms.insert(binding, term);
            }
            self.ctx.env.set_binding_loan_region(&capture.name, self.borrow_tracker.scope_depth());
            // The same closure can be called again while a previous result
            // is live. A writable capability held by the closure may only
            // be reborrowed for this invocation.
            // A consumed move closure can hand its existing external reference
            // to its result once. Taking the address of the capture itself
            // still borrows this invocation's local slot.
            if can_lend_exclusively && !transfers_reference
                && let Some(slot) = self.ctx.env.record_source(&capture.name, false) {
                if callable { self.ctx.env.mark_copied_callable(&capture.name); }
                if let Some(scope) = &mut self.closure_return_scope {
                    scope.copied_slots.insert(slot.binding);
                    if let Some(target) = capture.exclusive_target {
                        scope.exclusive_targets.insert(slot.binding, target);
                    }
                }
                capture.origins.push(slot);
            }
            let origin = if capture.owns_observed_payload {
                ReferenceOrigin::OwnedPayload(capture.origins.into_boxed_slice())
            } else if capture.origins.len() == 1 {
                ReferenceOrigin::Exact(capture.origins.into_iter().next().expect("one origin"))
            } else {
                ReferenceOrigin::Candidates(capture.origins.into_boxed_slice())
            };
            self.ctx.env.set_reference_origin(&capture.name, origin);
        }
    }

    pub(super) fn observe_record_shorthand_origins(
        &mut self, field: &verum_ast::expr::FieldInit, ty: &Type,
    ) {
        let mut origins = List::new();
        let complete = if self.carries_stored_loan(ty) {
            let name = &field.name.name;
            let known = self.ctx.env.binding_has_payload_origins(name)
                || (self.reference_mode(ty, field.span).is_ok_and(|mode| mode.is_some())
                    && self.ctx.env.record_source(name, true).is_some());
            let observed = self.ctx.env.record_source(name, false)
                .is_some_and(|place| self.check_payload_origin_observation(&place, field.name.span));
            origins = self.ctx.env.reference_candidates(name);
            known && observed
        } else {
            true
        };
        self.record_owned_value_origins(field.span, Some(origins), complete);
    }

    pub(in crate::infer) fn operand_has_complete_payload(&mut self, value: &Expr) -> bool {
        self.observed_operand_type(value).is_some_and(|ty|
            !self.carries_stored_loan(&ty) || self.observed_known_owned_payload(value))
    }

    /// Once the selected consuming body has been proved, its result may carry
    /// the moved receiver's payload and any of its evaluated value operands.
    /// A named function has no capture storage; a closure keeps its real loans.
    pub(super) fn verified_consuming_operand_origins(
        &mut self, receiver: &Expr, arguments: &[Expr], result: &Type, site: verum_ast::Span,
        conditional_self: Option<List<RecordReceiver>>,
    ) -> Option<List<RecordReceiver>> {
        // A selected override can forward a single whole parameter. The
        // other operands are consumed normally, without lending their slots.
        if let Some((_, method)) = self.type_registry.callable_declaration(site)
            && let Some(input) = Self::consuming_returned_parameter(method).and_then(|index| arguments.get(index))
            && !self.deref_adjustments.contains_key(&input.span)
            && self.operand_has_complete_payload(input)
        {
            let mut origins = List::new();
            self.collect_evaluated_operand_origins(input, &mut origins);
            return Some(origins);
        }
        let ty = self.observed_operand_type(receiver)?;
        let mut origins = if let Some(payload) = conditional_self {
            payload
        } else if self.carries_stored_loan(&ty) {
            if !self.observed_known_owned_payload(receiver) { return None; }
            self.observed_operand_origins(receiver)?
        } else {
            List::new()
        };
        for argument in arguments {
            if self.deref_adjustments.contains_key(&argument.span) { return None; }
            if !self.operand_has_complete_payload(argument)
                && !self.callable_has_closed_environment(argument)
            {
                // During the call, a closure that only reads an immutable
                // captured reference returns that referent. Its slot cannot
                // itself supply the shared reference returned by this method.
                if self.reference_mode(result, argument.span).ok()? != Some(false) { return None; }
                let referent = self.single_shared_reference_read(argument)?;
                if !self.check_payload_origin_observation(&referent, argument.span) { return None; }
                if !origins.contains(&referent) { origins.push(referent); }
            }
            self.collect_evaluated_operand_origins(argument, &mut origins);
        }
        Some(origins)
    }

    /// Consuming a rigid parameter cannot lend the slot that held it. A method
    /// accepting additional values of that same parameter may return payload
    /// loans from any of them, including the receiver, in any combination.
    pub(super) fn observe_consumed_parameter_result(
        &mut self, span: verum_ast::Span, receiver: &Expr, args: &[Expr], result: &Type,
    ) -> bool {
        let Some(Type::Var(parameter)) = self.observed_operand_type(receiver) else { return false; };
        let Some(Type::Function { params, contexts, .. }) = self.type_registry.lookup_call_target(span) else {
            return false;
        };
        if !self.unifier.is_rigid(parameter) || !self.carries_stored_loan(result)
            || contexts.as_ref().is_some_and(|contexts| !contexts.is_empty()) || params.len() != args.len()
            || !self.observed_known_owned_payload(receiver)
            || !params.iter().all(|ty| self.unifier.apply(ty) == Type::Var(parameter))
        { return false; }
        let mut origins = List::new();
        self.collect_evaluated_operand_origins(receiver, &mut origins);
        for argument in args {
            if self.observed_operand_type(argument) != Some(Type::Var(parameter))
                || self.deref_adjustments.contains_key(&argument.span)
                || !self.observed_known_owned_payload(argument)
            { return false; }
            self.collect_evaluated_operand_origins(argument, &mut origins);
        }
        self.record_owned_value_origins(span, Some(origins), true);
        true
    }

    /// Take a value's loan bounds at its own evaluation point. In particular,
    /// the right operand may replace storage that supplied the left operand.
    pub(super) fn owned_arithmetic_input(
        &mut self, op: verum_ast::BinOp, input: &Expr, ty: &Type,
    ) -> Option<ArithmeticOperand> {
        use verum_ast::BinOp;
        if !matches!(op, BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem | BinOp::Pow)
            || self.deref_adjustments.contains_key(&input.span)
        { return None; }
        let nominal = matches!(ty, Type::Named { .. } | Type::Generic { .. });
        let abstract_parameter = matches!(ty, Type::Var(var) if self.unifier.is_rigid(*var));
        if !(nominal || abstract_parameter) || !self.carries_stored_loan(ty) { return None; }
        Some(ArithmeticOperand {
            origins: self.aggregate_origins(input, ty),
            complete: self.complete_slot_value_origins(input),
        })
    }

    /// The homogeneous by-value protocol member may return any loan already
    /// carried by either input. The declaration, its Output equation and both
    /// evaluated values are required before these bounds are exhaustive.
    pub(super) fn arithmetic_result_origins(
        &mut self, op: verum_ast::BinOp, right: &Expr, left_ty: &Type, right_ty: &Type,
        result: &Type, mut left: ArithmeticOperand, span: verum_ast::Span,
    ) -> Option<ArithmeticOperand> {
        use crate::protocol::ProtocolBound;
        use verum_ast::method_dispatch::ReceiverKind;
        if left_ty != right_ty || left_ty != result { return None; }
        let right = self.owned_arithmetic_input(op, right, right_ty)?;
        let mapping = self.operator_protocols.get_binary_protocol(op)?;
        let name = self.source_operator_in("core.base.protocols", &mapping.protocol);
        let method = self.protocol_checker.read().get_protocol_definition(&name)?
            .methods.get(&mapping.method)?.apply_owner(std::slice::from_ref(right_ty), left_ty).ok()?;
        let scope = method.scope.as_ref()?;
        let Type::Function { params, contexts, return_type, .. } = &method.ty else { return None; };
        if method.is_async || scope.requires_unsafe || scope.is_generator || scope.extern_abi.is_some()
            || scope.is_variadic || method.dispatch?.receiver != ReceiverKind::SelfValue
            || !method.context_requirements.is_empty() || contexts.as_ref().is_some_and(|c| !c.is_empty())
            || params.as_slice() != std::slice::from_ref(right_ty)
            || !(return_type.as_ref() == result || return_type.ordinary_projection().is_some_and(|(owner, member)|
                owner == left_ty && member == "Output"))
        { return None; }
        let application = ProtocolBound::positive(Self::text_to_path(&name), List::from_single(right_ty.clone()));
        let output = self.abstract_operator_output(left_ty, application, span, crate::TypeError::Other).ok()?;
        if !self.types_equivalent(&output, result) { return None; }
        for origin in right.origins {
            if !left.origins.contains(&origin) { left.origins.push(origin); }
        }
        left.complete &= right.complete;
        (left.complete || !left.origins.is_empty()).then_some(left)
    }

    /// Observe the values that the eager collection stores while clause locals
    /// are still resolvable. References to per-row bindings cannot outlive
    /// the row. References to enclosing storage travel with the result.
    pub(super) fn observe_comprehension_origins(
        &mut self, span: verum_ast::Span, values: &[(&Expr, &Type)],
    ) -> crate::Result<()> {
        let mut origins = List::new();
        let mut complete = true;
        for &(value, ty) in values {
            if !self.carries_stored_loan(ty) { continue; }
            self.check_aggregate_escape(value, ty, false)?;
            self.collect_evaluated_operand_origins(value, &mut origins);
            complete &= self.operand_has_complete_payload(value);
        }
        self.record_owned_value_origins(span, Some(origins), complete);
        Ok(())
    }

    /// Taking the address of owned inline storage has a stable identity across
    /// evaluation of later fields. Loading a handle could instead read a
    /// different address if a later field reassigns the handle.
    fn borrowed_record_field_address(&mut self, value: &Expr) -> Option<RecordReceiver> {
        let ExprKind::Unary { op: UnOp::Ref | UnOp::RefChecked, expr } = &unparen(value).kind else {
            return None;
        };
        let (root, _) = field_root(expr);
        let name = lexical_place_root(root)?;
        let ty = self.ctx.env.lookup(name)?.ty.clone();
        if self.reference_mode(&ty, root.span).ok()?.is_some()
            || self.deref_adjustments.contains_key(&expr.span)
        {
            return None;
        }
        self.reference_result_origin(value)
    }

    /// Aggregate fields are evaluated individually, before later fields can
    /// replace the places from which earlier field values were copied.
    pub(super) fn observe_aggregate_result_origins(&mut self, value: &Expr, ty: &Type) -> crate::Result<()> {
        let mut origins = List::new();
        let mut complete;
        let mut field_origins = None;
        let mut cleanup_targets = List::new();
        let mut opaque_cleanup = false;
        match &unparen(value).kind {
            ExprKind::Tuple(values) | ExprKind::Array(verum_ast::ArrayExpr::List(values)) => {
                complete = true;
                for value in values {
                    complete &= self.operand_has_complete_payload(value);
                    self.collect_evaluated_operand_origins(value, &mut origins);
                }
            }
            ExprKind::Array(verum_ast::ArrayExpr::Repeat { value: elem, .. }) => {
                complete = self.operand_has_complete_payload(elem);
                self.collect_evaluated_operand_origins(elem, &mut origins);
            }
            ExprKind::Record { fields, base, .. } => {
                complete = true;
                if !fields.is_empty() && base.is_none() && self.carries_stored_loan(ty) {
                    field_origins = Some(RecordFieldOrigins::new());
                }
                // A selected destructor on the record itself may copy a sibling
                // loan into a writable referent even without an explicit call.
                // Resolve destinations by field declaration, never by origin
                // order. Records without a selected Drop impl drop their fields
                // independently (each field's own cleanup was already checked
                // when that field value was evaluated), and observing-only /
                // non-loan-writing Drop impls are preserved (T4327).
                let cleanup = !self.write_value_has_no_selected_drop(ty, value.span)
                    && self.drop_may_write_loans(ty, value.span);
                let declarations = if cleanup {
                    match self.extract_record_fields(ty) {
                        Ok(map) if !map.is_empty() => Some(map),
                        _ => {
                            opaque_cleanup = true;
                            None
                        }
                    }
                } else {
                    None
                };
                opaque_cleanup |= cleanup && base.is_some();
                for field in fields {
                    let retained = if let Some(value) = &field.value {
                        complete &= self.operand_has_complete_payload(value);
                        let mut retained = List::new();
                        self.collect_evaluated_operand_origins(value, &mut retained);
                        retained
                    } else if let Some(observed) = self.evaluated_value_origins.get(&field.span)
                        && let Some(known) = &observed.origins
                    {
                        complete &= observed.complete;
                        known.clone()
                    } else {
                        self.record_evaluated_origins(value.span, None);
                        return Ok(());
                    };
                    if let Some(declarations) = &declarations
                        && let Some(declared) = declarations.get(&field.name.name)
                        && self.may_store_writable_reference(declared)
                    {
                        let head = self.place_reference_head(declared, field.span)?;
                        if let Some((inner, writable, _)) = head.reference_parts() {
                            if writable && self.carries_stored_loan(inner) {
                                opaque_cleanup |= retained.is_empty();
                                cleanup_targets.extend(retained.iter().cloned());
                            }
                        } else {
                            opaque_cleanup = true;
                        }
                    }
                    for origin in &retained {
                        if !origins.contains(origin) { origins.push(origin.clone()); }
                    }
                    if let Some(known) = &mut field_origins {
                        let referent = field.value.as_ref().and_then(|value| self.borrowed_record_field_address(value));
                        known.insert(field.name.name.clone(), crate::context::RecordFieldOrigin::new(retained, referent));
                    }
                }
                if let Some(base) = base {
                    complete &= self.operand_has_complete_payload(base);
                    self.collect_evaluated_operand_origins(base, &mut origins);
                }
            }
            _ => return Ok(()),
        }
        if !self.carries_stored_loan(ty) { origins.clear(); }
        let fields = field_origins.filter(|_| complete && !origins.is_empty());
        if !opaque_cleanup && complete {
            for target in &cleanup_targets {
                let incoming = origins.iter()
                    .filter(|origin| *origin != target)
                    .cloned().collect::<List<_>>();
                self.retain_addressed_store(
                    Some(List::from_single(target.clone())), None, &incoming, true, value.span,
                )?;
            }
        }
        self.record_payload_fields(value.span, Some(origins), complete, fields);
        if opaque_cleanup || (!complete && !cleanup_targets.is_empty()) {
            self.retain_element_cleanup_writes(value, ty)?;
        }
        Ok(())
    }

    /// Recognize a checked move closure whose entire body reads one immutable
    /// shared reference from its enclosing scope. Resolve the name while its
    /// declaring scope is live, before a local alias can shadow it.
    pub(super) fn is_stored_shared_reference_callable(&mut self, value: &Expr) -> bool {
        let value = unparen(value);
        if let ExprKind::Path(path) = &value.kind {
            let Some(name) = path.as_ident() else { return false };
            return self.ctx.env.lookup(&name.name).is_some_and(|scheme| scheme.returns_shared_capture)
                && !self.ctx.env.binding_place_is_mutable(&name.name);
        }
        self.single_copied_reference_origin(value)
            .is_some_and(|origin| self.ctx.env.is_incoming_referent(origin.binding))
    }

    pub(super) fn single_copied_reference_origin(&mut self, value: &Expr) -> Option<RecordReceiver> {
        if !matches!(&unparen(value).kind, ExprKind::Closure {move_: true, ..}) { return None; }
        self.single_shared_reference_read(value)
    }

    fn single_shared_reference_read(&mut self, value: &Expr) -> Option<RecordReceiver> {
        let value = unparen(value);
        let ExprKind::Closure { async_: false, contexts, params, body, .. } = &value.kind else {
            return None;
        };
        if !contexts.is_empty() { return None; }
        let mut tail = unparen(body);
        if let ExprKind::Block(block) = &tail.kind {
            let result = block.expr.as_deref().filter(|_| block.stmts.is_empty())?;
            tail = unparen(result);
        }
        let ExprKind::Path(path) = &tail.kind else { return None; };
        let name = path.as_ident()?;
        if params.iter().any(|param| match &param.pattern.kind {
            verum_ast::PatternKind::Ident { name: parameter, subpattern: None, .. } => parameter.name == name.name,
            verum_ast::PatternKind::Wildcard => false,
            _ => true,
        }) || self.ctx.env.binding_place_is_mutable(&name.name) {
            return None;
        }
        let scheme = self.ctx.env.lookup(&name.name)?;
        if !matches!(&scheme.ty, Type::Reference { mutable: false, .. } | Type::CheckedReference { mutable: false, .. }) {
            return None;
        }
        self.ctx.env.record_source(&name.name, true)
    }

    fn shared_callable_result_origins(&mut self, operation: &Expr) -> Option<List<RecordReceiver>> {
        let ExprKind::Path(path) = &unparen(operation).kind else { return None };
        let name = &path.as_ident()?.name;
        if !self.is_stored_shared_reference_callable(operation) { return None; }
        let slot = self.ctx.env.record_source(name, false)?;
        if !self.check_payload_origin_observation(&slot, operation.span) { return None; }
        let origins = self.ctx.env.reference_candidates(name);
        (!origins.is_empty()).then_some(origins)
    }

    fn callable_storage_loan(&mut self, operation: &Expr) -> Option<RecordReceiver> {
        let operation = unparen(operation);
        if !self.lending_callable_fields(operation).iter().any(|field| field.is_empty()) {
            return None;
        }
        if let Some((place, ty)) = self.call_input_place(operation)
            && self.is_callable_value(&ty)
            && lexical_place_root(operation).is_some_and(|name| self.ctx.env.binding_loan_region(name).is_some())
        {
            return Some(place);
        }
        if !matches!(operation.kind, ExprKind::Call { .. } | ExprKind::MethodCall { .. }
            | ExprKind::Field { .. } | ExprKind::Closure { .. }) { return None; }
        let actual = self.observed_operand_type(operation)
            .or_else(|| self.type_registry.lookup_expr(operation.span).cloned())?;
        if !self.is_callable_value(&actual) { return None; }
        self.ctx.env.borrowed_temporary(self.borrow_tracker.scope_depth() + 1, None)
    }

    /// Reading a loan through a resource's Deref implementation requires the
    /// resource to stay live even when its body returns a reference field.
    pub(super) fn retain_deref_guard(
        &mut self, receiver: &Expr, subject: &Type, member: &verum_ast::Ident,
        result: &Type, span: verum_ast::Span,
    ) -> crate::Result<()> {
        use verum_common::well_known_types::WellKnownProtocol;
        let role = match member.as_str() {
            "deref" => WellKnownProtocol::Deref,
            "deref_mut" => WellKnownProtocol::DerefMut,
            _ => return Ok(()),
        };
        if !self.type_contains_affine(subject)
            || self.reference_mode(result, span)?.is_none()
            || self.write_value_has_no_selected_drop(subject, span)
        {
            return Ok(());
        }
        let Some(protocol) = self.source_operator_name(role) else { return Ok(()) };
        self.load_source_operator_implementation(subject, role, span)?;
        {
            let registry = self.protocol_checker.read();
            let path = Self::text_to_path(&protocol);
            let Some((implementation, _)) = registry.find_impl_with_substitution(subject, &path) else {
                return Ok(());
            };
            // A local inherent method with the same name can have an independent
            // contract. An archived protocol implementation can lack source bodies.
            if let Some((module, source)) = self.type_registry.callable_declaration(span)
                && let Some((owner, block, index)) = registry.method_source_for_implementation(implementation, &member.name)
                && matches!(&block.items[index].kind, verum_ast::decl::ImplItemKind::Function(function)
                    if module != &owner || source.span != function.span)
            {
                return Ok(());
            }
        }
        let guard = self.borrowed_call_input_origins(receiver, AutoBorrowRoot::IncludeExclusive);
        // Merge the guard lifetime with the selected body's referent. Keeping
        // both bounds also handles a reference stored from a shorter scope.
        self.record_owned_value_origins(span, guard, true);
        Ok(())
    }

    /// Only a concrete, substituted record field can turn an input address
    /// into a fresh exclusive loan. An unknown payload (e.g. the old T in
    /// replace(&mut T, T) -> T) still needs its lifetime bounds, but gives
    /// no evidence that the result owns the address of the slot.
    fn has_exclusive_result_field(&self, result: &Type) -> bool {
        self.resolve_to_record_type(&self.unifier.apply(result))
            .is_some_and(|fields| fields.values().any(|field| self.is_exclusive_owned_component(field)))
    }

    /// Argument evaluation checks temporary addresses for conflicts without
    /// activating them. An owned result may keep some of those addresses. Fix
    /// their permission before the next operand (including a chained method)
    /// runs, while the selected parameters and evaluated places are available.
    pub(super) fn observe_call_result_origins(
        &mut self,
        span: verum_ast::Span,
        result: &Type,
        args: &[Expr],
        params: Option<&[Type]>,
        callable: Option<&Expr>,
        receiver: Option<(&Expr, bool)>,
        precise: Option<List<RecordReceiver>>,
    ) -> crate::Result<()> {
        self.observe_call_bounds(span, result, args, params, callable, receiver, precise)?;
        let Some(sources) = self.evaluated_value_origins.get(&span)
            .and_then(|value| value.origins.as_ref()).filter(|places| !places.is_empty())
        else { return Ok(()); };
        if self.type_registry.constructed_value(span).is_some()
            || self.reference_mode(result, span)?.is_some()
            || !self.has_exclusive_result_field(result)
        {
            return Ok(());
        }
        let sources = sources.clone();
        let scoped = self.selected_scoped_inputs(span)?;
        let mut loans = List::new();
        for (index, argument) in args.iter().enumerate() {
            if scoped.arguments.contains(&index) { continue; }
            let parameter = params.and_then(|parameters| parameters.get(index))
                .or_else(|| self.type_registry.lookup_expr(argument.span))
                .map(|ty| self.unifier.apply(ty));
            if parameter.as_ref().is_some_and(|ty| self.is_exclusive_owned_component(ty)) {
                let mut places = List::new();
                self.collect_evaluated_operand_origins(argument, &mut places);
                if places.is_empty() && let Some((place, _)) = self.call_input_place(argument) {
                    places.push(place);
                }
                for origin in places {
                    if !sources.contains(&origin) { continue; }
                    let id = self.acquire_call_result_place(
                        &origin, None, true, unparen(argument).span, std::iter::once(argument),
                    )?;
                    loans.push((origin, id));
                }
            } else if parameter.as_ref().map(|ty| self.reference_mode(ty, argument.span)).transpose()?.flatten().is_none() {
                // A value parameter moves the aggregate's existing loans,
                // without granting exclusive access to its shared fields.
                loans.extend(self.embedded_exclusive_loans(argument).into_iter()
                    .filter(|(origin, _)| sources.contains(origin)));
            }
        }
        if let Some((receiver, false)) = receiver {
            loans.extend(self.embedded_exclusive_loans(receiver).into_iter()
                .filter(|(origin, _)| sources.contains(origin)));
        }
        if !loans.is_empty() && let Some(observed) = self.evaluated_value_origins.get_mut(&span) {
            observed.exclusive = Some(Shared::new(loans));
        }
        Ok(())
    }

    /// A call result may carry any evaluated input or callable capture unless
    /// the selected body establishes a narrower result. This observation is
    /// deliberately independent of permission to mutate those inputs.
    fn observe_call_bounds(
        &mut self,
        span: verum_ast::Span,
        result: &Type,
        args: &[Expr],
        params: Option<&[Type]>,
        callable: Option<&Expr>,
        receiver: Option<(&Expr, bool)>,
        precise: Option<List<RecordReceiver>>,
    ) -> crate::Result<()> {
        if !self.carries_stored_loan(result) {
            self.record_evaluated_origins(span, Some(List::new()));
            return Ok(());
        }
        let scoped = self.selected_scoped_inputs(span)?;
        if callable.is_none() && let Some((receiver, true)) = receiver
            && params.is_some_and(|params| params.len() == args.len())
            && let Some(origins) = self.scoped_method_result_bounds(span, receiver, args, params.unwrap_or_default(), &scoped)?
        {
            self.record_owned_value_origins(span, Some(origins), true);
            return Ok(());
        }
        if receiver.is_none()
            && let Some(parameters) = params
            && let Some(destination) = self.scoped_static_mutable_input(span, args, parameters, &scoped)?
            && let Some(origins) = self.scoped_static_result_bounds(span, destination, args, parameters)
        {
            self.record_owned_value_origins(span, Some(origins), true);
            return Ok(());
        }
        if callable.is_none() && args.is_empty() && let Some((owner, true)) = receiver
            && let Some((name, address)) = self.returned_receiver_slot(span, owner, result)
        {
            let origins = List::from_single(address.clone());
            let mut fields = RecordFieldOrigins::new();
            fields.insert(name, crate::context::RecordFieldOrigin::new(origins.clone(), Some(address)));
            self.record_payload_fields(span, Some(origins), true, Some(fields));
            return Ok(());
        }
        if callable.is_none() && receiver.is_some() && args.is_empty()
            && self.retains_owned_waker(span, result)
        {
            self.record_owned_value_origins(span, Some(List::new()), true);
            return Ok(());
        }
        // The same declared result type is read again in this invocation.
        // When the completed factory requires that type to have no stored
        // loan, its actual clone cannot lend the source slot into another call.
        if callable.is_none() && args.is_empty() && let Some((source,true)) = receiver
            && let ExprKind::Path(path) = &unparen(source).kind
            && let Some(place) = path.as_ident().and_then(|name| self.ctx.env.record_source(&name.name,false))
            && self.condition_copied_argument_read(&place,span)
        {
            self.record_owned_value_origins(span,Some(List::new()),true);
            return Ok(());
        }
        if let Some(operation) = callable
            && self.reference_mode(result, span)? == Some(false)
            && let Some(origins) = self.shared_callable_result_origins(operation)
        {
            self.record_owned_value_origins(span, Some(origins), true);
            return Ok(());
        }
        if callable.is_none() && args.is_empty() && let Some((receiver, true)) = receiver
            && let Some(origins) = self.captured_receiver_payload(receiver, span) {
            self.record_owned_value_origins(span, Some(origins), true);
            return Ok(());
        }
        if callable.is_none() && let Some((source, true)) = receiver
            && let Some(owner) = self.constructs_from_retained_receiver(span, args)
            && let Some(mut origins) = self.shared_input_origins(source, &owner, span, false)
            && args.iter().all(|argument| self.operand_has_complete_payload(argument))
        {
            for argument in args { self.collect_evaluated_operand_origins(argument, &mut origins); }
            self.record_owned_value_origins(span, Some(origins), true);
            return Ok(());
        }
        if receiver.is_none() && callable.is_none()
            && let Some(origins) = self.initialized_allocation_origins(span, result, args)
        {
            self.record_owned_value_origins(span, Some(origins), true);
            return Ok(());
        }
        if receiver.is_none() && self.constructs_record_from_inputs(span, result, args)
            && args.iter().all(|argument| self.operand_has_complete_payload(argument))
        {
            let mut origins = List::new();
            for argument in args {
                self.collect_evaluated_operand_origins(argument, &mut origins);
            }
            self.record_owned_value_origins(span, Some(origins), true);
            return Ok(());
        }
        if let Some(origins) = precise {
            // A checked whole-value forward transfers exactly the payload
            // observed at its argument, including any uncertainty.
            let mut complete = self.type_registry.returned_value(span)
                .and_then(|body| {
                    if body.forwards_receiver() && self.type_registry.consumes_receiver(span) {
                        receiver.map(|(expression, _)| expression)
                    } else {
                        args.get(body.forwarded_parameter()?)
                    }
                })
                .is_some_and(|argument| self.operand_has_complete_payload(argument));
            if !complete
                && callable.is_none()
                && let Some((receiver, true)) = receiver
                && self.shared_receiver_result_bounds(span, receiver, result, args).is_some()
            {
                complete = true;
            }
            self.record_owned_value_origins(span, Some(origins), complete);
            return Ok(());
        }
        if let Some((receiver, true)) = receiver
            && args.is_empty()
            && let Some((place, _)) = self.call_input_place(receiver)
            && self.ctx.env.storage_has_payload_origins(place.binding)
            && self.checked_receiver_exchange_result(span)
            && let Some(origins) = self.ctx.env.exchanged_value_origins(&place)
        {
            self.record_owned_value_origins(span, Some(origins), true);
            return Ok(());
        }
        if matches!(self.type_registry.lookup_call_target(span),
            Some(Type::Function { contexts: Some(contexts), .. }) if !contexts.is_empty())
        {
            // These operands do not describe a supplied context's payload.
            self.record_evaluated_origins(span, None);
            return Ok(());
        }
        if callable.is_none() && let Some((receiver, true)) = receiver
            && let Some(origins) = self.shared_receiver_result_bounds(span, receiver, result, args)
        {
            self.record_owned_value_origins(span, Some(origins), true);
            return Ok(());
        }
        if callable.is_none()
            && let Some((receiver, true)) = receiver
            && let Some(parameters) = params
            && let Some((origins, complete)) =
                self.apply_shared_receiver_mapper_origins(span, receiver, args, parameters, result)
        {
            self.record_owned_value_origins(span, Some(origins), complete);
            return Ok(());
        }
        if callable.is_none()
            && args.is_empty()
            && let Some((receiver, true)) = receiver
            && let Some(bounds) = self.incoming_receiver_sum_bounds(span, receiver, result)
        {
            self.record_owned_value_origins(span, Some(bounds), true);
            return Ok(());
        }
        if let Some(origins) = self.static_protocol_input_bounds(span, args) {
            self.record_owned_value_origins(span, Some(origins), true);
            return Ok(());
        }
        let mut copied_callback = None;
        let payload_inputs = callable.and_then(|operation| {
            let signature = self.observed_operand_type(operation)
                .or_else(|| self.type_registry.lookup_expr(operation.span).cloned())?;
            let mut inputs = self.callback_payload_inputs(operation, &signature);
            let (retained, copied) = self.conditional_mapper_inputs(span, operation, result);
            inputs.extend(retained);
            copied_callback = copied;
            Some(inputs)
        }).unwrap_or_default();
        let mut found = List::new();
        let mut returned_parameters = None;
        for (index, argument) in args.iter().enumerate() {
            let mut argument_origins = List::new();
            if u16::try_from(index).is_ok_and(|index| payload_inputs.contains(&index))
                && let Some(Type::Reference { mutable: false, inner }) = params.and_then(|p| p.get(index))
                && let Some(origins) = self.shared_input_origins(argument, inner, span, false) {
                for origin in origins {
                    if !found.contains(&origin) { found.push(origin); }
                }
                continue;
            }
            let actual = self.observed_operand_type(argument)
                .or_else(|| self.type_registry.lookup_expr(argument.span).cloned());
            let borrowed = params.and_then(|params| params.get(index))
                .map(|ty| self.reference_mode(ty, argument.span))
                .transpose()?.flatten().is_some();
            if borrowed && actual.as_ref().is_some_and(|ty|
                self.reference_mode(ty, argument.span).is_ok_and(|mode| mode.is_none()))
            {
                if let Some(origins) = self.borrowed_call_input_origins(
                    argument, AutoBorrowRoot::IncludeExclusive,
                ) {
                    argument_origins = origins;
                } else {
                    self.record_evaluated_origins(span, None);
                    return Ok(());
                }
            } else {
                self.collect_evaluated_operand_origins(argument, &mut argument_origins);
            }
            if scoped.arguments.contains(&index) {
                let parameter = params.and_then(|parameters| parameters.get(index))
                    .ok_or(crate::TypeError::UnknownRecordOrigin { span: argument.span })?;
                let head = self.place_reference_head(parameter, argument.span)?;
                let (payload, _, _) = head.reference_parts()
                    .ok_or(crate::TypeError::UnknownRecordOrigin { span: argument.span })?;
                argument_origins = self.scoped_argument_loans(&argument_origins, payload, argument.span)?;
            }
            // An incoming reference already outlives the caller's local storage.
            // Ask for the selected implementation when an argument could lend
            // an owned local or expression temporary to the result.
            if argument_origins.iter().any(|origin|
                self.ctx.env.dropping_loan_storage(origin.binding, true, self.closure_return_depth()).is_some())
            {
                let used = returned_parameters.get_or_insert_with(|| self.checked_return_parameters(span, receiver.is_some()));
                if used.as_ref().and_then(|inputs| inputs.get(index)) == Some(&false) { continue; }
            }
            for origin in argument_origins {
                if !found.contains(&origin) { found.push(origin); }
            }
        }
        if let Some(callable) = callable {
            // An argument can independently borrow this binding. Discharge only
            // the origin contributed by evaluating the captured callable itself.
            let mut environment = List::new();
            self.collect_evaluated_operand_origins(callable, &mut environment);
            for origin in environment {
                if copied_callback.as_ref().is_none_or(|slot| slot.binding != origin.binding)
                    && !found.contains(&origin) { found.push(origin); }
            }
            if self.reference_mode(result, span)?.is_some()
                && let Some(storage) = self.callable_storage_loan(callable)
                && copied_callback.as_ref().is_none_or(|slot| slot.binding != storage.binding)
                && !found.contains(&storage)
            {
                found.push(storage);
            }
        }
        if let Some((receiver, borrowed)) = receiver {
            if scoped.receiver && borrowed
                && let Some(origins) = self.scoped_receiver_payload_origins(span, receiver)
            {
                for origin in origins {
                    if !found.contains(&origin) { found.push(origin); }
                }
            } else {
                if borrowed && let Some(origins) = self.borrowed_call_input_origins(
                    receiver, AutoBorrowRoot::IncludeExclusive,
                ) {
                    for origin in origins {
                        if !found.contains(&origin) { found.push(origin); }
                    }
                }
                self.collect_evaluated_operand_origins(receiver, &mut found);
            }
        }
        // A quantified callback may carry its observed environment. A structural
        // closure with no captures can only forward its observed inputs. An
        // erased function value needs separate evidence about its producer.
        let closed_operation = callable.is_some_and(|operation| {
            if matches!(unparen(operation).kind, ExprKind::Closure { .. }) {
                return self.callable_has_closed_environment(operation);
            }
            self.bounded_callback_environment(operation)
                || !payload_inputs.is_empty() && self.operand_has_complete_payload(operation)
        });
        let complete = if self.type_registry.constructed_value(span).is_some() {
            args.iter().all(|argument| self.operand_has_complete_payload(argument))
        } else if closed_operation && let Some(parameters) = params.filter(|ps| ps.len() == args.len()) {
            parameters.iter().zip(args).enumerate().all(|(index, (parameter, argument))| match self.unifier.apply(parameter) {
                Type::Reference { mutable: false, inner } => {
                    let lends_storage = !u16::try_from(index).is_ok_and(|index| payload_inputs.contains(&index));
                    let Some(bounds) = self.shared_input_origins(argument, &inner, span, lends_storage) else { return false; };
                    for bound in bounds {
                        if !found.contains(&bound) { found.push(bound); }
                    }
                    true
                }
                other => other.reference_parts().is_none() && self.operand_has_complete_payload(argument),
            })
        } else { false };
        let conditioned = callable.is_some_and(|operation|
            self.condition_captured_call_result(span, operation, args, result, &mut found));
        self.record_owned_value_origins(span, Some(found), complete || conditioned);
        Ok(())
    }

    fn bounded_callback_environment(&self, operation: &Expr) -> bool {
        let Some(Type::Var(variable)) = self.observed_operand_type(operation) else { return false; };
        matches!(self.unifier.rigid_fn_bound_ref(variable), Some(Type::Function { contexts, .. })
            if contexts.as_ref().is_none_or(|contexts| contexts.is_empty()))
            && self.observed_known_owned_payload(operation)
    }

    /// A callback with no runtime context and only these inputs cannot install
    /// a loan from this activation into a hidden shared referent. Its incoming
    /// loans still bound subsequent reads, including reads through aliases.
    fn callback_shared_write_bounds(
        &mut self, operation: &Expr, args: &[Expr], params: &[Type],
    ) -> Option<List<RecordReceiver>> {
        if params.len() != args.len() || !self.bounded_callback_environment(operation) { return None; }
        let mut origins = self.observed_operand_origins(operation)?;
        for (parameter, argument) in params.iter().zip(args) {
            match self.unifier.apply(parameter) {
                Type::Reference { mutable: false, inner } => {
                    for bound in self.shared_input_bounds(argument, &inner, operation.span)? {
                        if !origins.contains(&bound) { origins.push(bound); }
                    }
                }
                scalar if self.forwarding_scalar(&scalar) => {}
                ty => {
                    for bound in self.owned_generic_bounds(argument, &ty)? {
                        if !origins.contains(&bound) { origins.push(bound); }
                    }
                }
            }
        }
        origins.iter().all(|origin| self.ctx.env.is_incoming_referent(origin.binding)).then_some(origins)
    }

    fn owned_generic_bounds(&mut self, input: &Expr, declared: &Type) -> Option<List<RecordReceiver>> {
        let declared = self.unifier.apply(declared);
        if !self.rigid_owned_input(&declared)
            || self.observed_operand_type(input).as_ref() != Some(&declared)
            || !self.operand_has_complete_payload(input)
        { return None; }
        self.observed_operand_origins(input)
    }

    /// An associated item of a rigid receiver is an abstract value in its own
    /// right. Selecting it as a by-value input carries its observed payload.
    fn rigid_owned_input(&self, ty: &Type) -> bool {
        let binder = ty.ordinary_projection().map_or(ty, |(receiver, _)| receiver);
        matches!(binder, Type::Var(variable) if self.unifier.is_rigid(*variable))
    }

    /// A selected safe method with no other borrow-carrying input can lend
    /// its receiver or forward its contents. Preserve both possibilities.
    fn shared_receiver_result_bounds(
        &mut self,
        span: verum_ast::Span,
        receiver: &Expr,
        result: &Type,
        args: &[Expr],
    ) -> Option<List<RecordReceiver>> {
        if self.type_registry.callable_declaration(span).is_some_and(|(_, source)|
            source.is_async || source.is_generator) { return None; }
        let Type::Reference { mutable: false, inner } = self.type_registry.declared_receiver(span)?
            else { return None; };
        let owner = self.unifier.apply(inner);
        let result = self.unifier.apply(result);
        let shared_result = matches!(result, Type::Reference { mutable: false, .. });
        let same_parameter = matches!(owner, Type::Var(var) if self.unifier.is_rigid(var)) && result == owner;
        let shared_projection = !shared_result
            && !same_parameter
            && self.carries_stored_loan(&result)
            && !self.may_store_writable_reference(&result);
        if !shared_result && !same_parameter && !shared_projection { return None; }
        let Type::Function { params, contexts, .. } = self.type_registry.lookup_call_target(span)? else { return None; };
        if params.len() != args.len() || contexts.as_ref().is_some_and(|inputs| !inputs.is_empty())
            || !params.iter().all(|param| self.forwarding_scalar(&self.unifier.apply(param)))
        { return None; }
        self.shared_input_bounds(receiver, &owner, span)
    }

    /// The only input of this synchronous protocol member is a borrowed
    /// caller-owned receiver. A case moved from its returned sum may still
    /// borrow that receiver or one of its contents.
    fn incoming_receiver_sum_bounds(
        &mut self,
        span: verum_ast::Span,
        receiver: &Expr,
        result: &Type,
    ) -> Option<List<RecordReceiver>> {
        let member = self.type_registry.bound_member(span)?;
        if member.kind != crate::core_metadata::ReceiverKind::SelfMut {
            return None;
        }
        let selected = member.receiver.clone();
        let parameter = member.parameter;
        let Type::Function {
            params, contexts, ..
        } = self.type_registry.lookup_call_target(span)?
        else {
            return None;
        };
        if !params.is_empty()
            || contexts.as_ref().is_some_and(|scope| !scope.is_empty())
            || !matches!(
                self.expand_generic_to_variant(result).ok()?,
                Type::Variant(_)
            )
        {
            return None;
        }
        let (place, actual) =
            self.record_place_for_auto_borrow(receiver, AutoBorrowRoot::IncludeExclusive)?;
        let Type::Reference {
            mutable: true,
            inner,
        } = self.unifier.apply(&actual)
        else {
            return None;
        };
        let input = self.ctx.env.incoming_referent_parameter(place.binding)?;
        if !place.fields.is_empty()
            || parameter.is_some_and(|parameter| input != parameter)
            || !self.types_equivalent(&inner, &selected)
            || self.ctx.env.unverified_payload_write(&place).is_some()
        {
            return None;
        }
        let mut sources = self.ctx.env.referent_value_origins(&place)?;
        if !self.check_payload_origin_observation(&place, span) {
            return None;
        }
        if !sources.contains(&place) {
            sources.push(place);
        }
        Some(sources)
    }

    /// An open protocol's safe synchronous static member can lend a shared
    /// argument or its contents. A concrete declaration can establish a
    /// narrower return path in the ordinary call analysis.
    fn static_protocol_input_bounds(
        &mut self, span: verum_ast::Span, args: &[Expr],
    ) -> Option<List<RecordReceiver>> {
        let Type::Function { params, .. } = self.type_registry.synchronous_static_protocol_target(span)?
            else { return None; };
        if params.len() != args.len() { return None; }
        let mut bounds = List::new();
        let parameters: List<_> = params.iter().map(|parameter| self.unifier.apply(parameter)).collect();
        for (parameter, argument) in parameters.into_iter().zip(args) {
            match parameter {
                Type::Reference { mutable: false, inner } => {
                    for origin in self.shared_input_bounds(argument, &inner, span)? {
                        if !bounds.contains(&origin) { bounds.push(origin); }
                    }
                }
                ty if !self.may_return_input_loan(&ty) => {}
                _ => return None,
            }
        }
        (!bounds.is_empty()).then_some(bounds)
    }

    /// A selected static call can return old values from its exclusive input
    /// and stored references from its scoped shared operands.
    fn scoped_static_result_bounds(
        &mut self, span: verum_ast::Span, destination: usize, args: &[Expr], params: &[Type],
    ) -> Option<List<RecordReceiver>> {
        let mut origins = List::new();
        for (index, (arg, param)) in args.iter().zip(params).enumerate() {
            let head = self.place_reference_head(param, arg.span).ok()?;
            if !self.may_supply_call_borrow(&head) { continue; }
            let (inner, mutable, _) = head.reference_parts()?;
            if !self.carries_stored_loan(inner) { continue; }
            let bounds = if index == destination {
                let places = self.borrowed_call_input_origins(arg, AutoBorrowRoot::IncludeExclusive)
                    .or_else(|| self.observed_operand_origins(arg))?;
                self.exchanged_input_bounds(&places, span)?
            } else if !mutable {
                self.shared_input_origins(arg, inner, span, false)?
            } else {
                return None;
            };
            for source in bounds {
                if !origins.contains(&source) { origins.push(source); }
            }
        }
        Some(origins)
    }

    /// The scoped receiver cannot lend its address. Other scoped references may
    /// contribute their stored loans, and owned arguments contribute their
    /// evaluated contents. A callable, raw address or context can add sources.
    fn scoped_method_result_bounds(
        &mut self, span: verum_ast::Span, receiver: &Expr, arguments: &[Expr],
        parameters: &[Type], scoped: &verum_ast::source_signature::ScopedBorrowOperands,
    ) -> crate::Result<Option<List<RecordReceiver>>> {
        if self.scoped_receiver_has_no_other_loans(span, Some(parameters), scoped)? {
            return Ok(self.scoped_receiver_payload_origins(span, receiver));
        }
        if !self.scoped_receiver_has_observed_inputs(span, arguments, parameters, scoped)? {
            return Ok(None);
        }
        let Some(mut result) = self.scoped_receiver_payload_origins(span, receiver) else { return Ok(None) };
        for (index, (argument, parameter)) in arguments.iter().zip(parameters).enumerate() {
            let head = self.place_reference_head(parameter, argument.span)?;
            if !self.may_supply_call_borrow(&head) { continue; }
            let origins = match head {
                Type::Reference { mutable: false, inner } if scoped.arguments.contains(&index) => {
                    self.shared_input_origins(argument, &inner, span, false)
                }
                ty if ty.reference_parts().is_none() && self.operand_has_complete_payload(argument) => {
                    self.observed_operand_origins(argument)
                }
                _ => None,
            };
            let Some(origins) = origins else { return Ok(None) };
            for origin in origins {
                if !result.contains(&origin) { result.push(origin); }
            }
        }
        Ok(Some(result))
    }

    /// A verified scoped method can transfer loans already held by its
    /// receiver. Read those loans from the observed referent. An unknown
    /// write or an untracked dereference cannot establish a complete bound.
    fn scoped_receiver_payload_origins(
        &mut self, span: verum_ast::Span, receiver: &Expr,
    ) -> Option<List<RecordReceiver>> {
        if self.deref_adjustments.contains_key(&receiver.span) { return None; }
        let receiver_type = self.type_registry.declared_receiver(span).cloned()
            .or_else(|| self.type_registry.bound_member(span).map(|method| method.receiver.clone()))
            .or_else(|| self.observed_operand_type(receiver))?;
        let head = self.place_reference_head(&receiver_type, span).ok()?;
        let payload = head.reference_parts().map_or(&head, |(inner, _, _)| inner);
        if !self.carries_stored_loan(payload) { return Some(List::new()); }
        let shared = matches!(head.reference_parts(), Some((_, false, _)));
        let places = if shared {
            self.scoped_shared_receiver_places(receiver, payload)?
        } else {
            self.borrowed_call_input_origins(receiver, AutoBorrowRoot::IncludeExclusive)?
        };
        if places.is_empty() { return Some(List::new()); }
        if shared
            && let Some(scope) = &self.closure_return_scope
            && places.iter().all(|place| {
                place.fields.is_empty()
                    && scope.copied_slots.contains(&place.binding)
                    && !scope.exclusive_targets.contains_key(&place.binding)
                    && self.ctx.env.unverified_payload_write(place).is_none()
            })
        {
            let mut origins = List::new();
            for place in &places {
                let stored = self.ctx.env.referent_value_origins(place)?;
                for source in stored {
                    if source.binding != place.binding && !origins.contains(&source) {
                        origins.push(source);
                    }
                }
            }
            return Some(origins);
        }
        self.exchanged_input_bounds(&places, span)
    }

    /// A registered smart pointer exposes its retained element through the
    /// native dereference operation. The carrier bounds all of its stored loans.
    /// A user-defined Deref can select unrelated storage.
    fn scoped_deref_storage(&mut self, receiver: &Expr, payload: &Type) -> Option<RecordReceiver> {
        let ExprKind::Unary { op: UnOp::Ref, expr } = &unparen(receiver).kind else { return None };
        let ExprKind::Unary { op: UnOp::Deref, expr: storage } = &unparen(expr).kind else { return None };
        if self.deref_adjustments.contains_key(&storage.span) { return None; }
        let (place, ty) = self.call_input_place(storage)?;
        let head = self.place_reference_head(&ty, storage.span).ok()?;
        let (name, [element]) = self.conversion_nominal_head(&head)? else { return None };
        (self.declared_runtime_storage_carrier(&name)?.is_smart_pointer()
            && self.types_equivalent(element, payload)).then_some(place)
    }

    fn scoped_shared_receiver_places(
        &mut self, receiver: &Expr, payload: &Type,
    ) -> Option<List<RecordReceiver>> {
        let actual = self.observed_operand_type(receiver)
            .or_else(|| self.type_registry.lookup_expr(receiver.span).cloned())?;
        let actual_head = self.place_reference_head(&actual, receiver.span).ok()?;
        match actual_head {
            Type::Reference { mutable: false, inner } if self.types_equivalent(&inner, payload) => {
                if let ExprKind::Field { expr: base, .. } = &unparen(receiver).kind
                    && let Some(observed) = self
                        .evaluated_value_origins
                        .get(&unparen(base).span)
                        .filter(|observed| observed.complete)
                        .and_then(|observed| observed.origins.as_ref())
                {
                    Some(observed.clone())
                } else if let Some(place) = self.reference_result_origin(receiver) {
                    Some(List::from_single(place))
                } else if let Some(storage) = self.interior_storage_of_reference(receiver) {
                    Some(List::from_single(storage))
                } else if let Some(storage) = self.scoped_deref_storage(receiver, payload) {
                    Some(List::from_single(storage))
                } else if self.observed_known_owned_payload(receiver) {
                    self.observed_operand_origins(receiver)
                } else if let Some(observed) = self
                    .evaluated_value_origins
                    .get(&unparen(receiver).span)
                    .filter(|observed| observed.complete)
                    .and_then(|observed| observed.origins.as_ref())
                {
                    Some(observed.clone())
                } else {
                    None
                }
            }
            _ => self.borrowed_call_input_origins(receiver, AutoBorrowRoot::IncludeExclusive)
                .or_else(|| self.interior_storage_of_place(receiver).map(List::from_single))
                .or_else(|| {
                    self.complete_slot_value_origins(receiver).then(|| {
                        let mut found = List::new();
                        self.collect_evaluated_operand_origins(receiver, &mut found);
                        found
                    })
                }),
        }
    }

    fn exchanged_input_bounds(
        &mut self, places: &[RecordReceiver], span: verum_ast::Span,
    ) -> Option<List<RecordReceiver>> {
        if places.is_empty() { return None; }
        let mut origins = List::new();
        for place in places {
            if !self.ctx.env.storage_has_payload_origins(place.binding)
                || !self.check_payload_origin_observation(place, span) { return None; }
            for source in self.ctx.env.exchanged_value_origins(place)? {
                if !origins.contains(&source) { origins.push(source); }
            }
        }
        Some(origins)
    }

    /// The selected exclusive loan points into one owned allocation. The whole
    /// carrier bounds writes through it, including writes at a dynamic list index.
    fn bounded_heap_owner(&mut self, input: &Expr) -> Option<RecordReceiver> {
        let input = unparen(input);
        let ExprKind::MethodCall { receiver, args, .. } = &input.kind else { return None };
        if !args.is_empty() || self.deref_adjustments.contains_key(&receiver.span)
            || self.type_registry.explicit_input_target(input.span).is_some()
        {
            return None;
        }
        let declared = self.type_registry.declared_receiver(input.span)?.clone();
        let element = self.owned_slot_element(
            &declared, verum_common::well_known_types::WellKnownType::Heap, true, input.span,
        )?;
        let Type::Function { return_type, contexts, .. } = self.type_registry.lookup_call_target(input.span)?
            else { return None };
        if contexts.as_ref().is_some_and(|contexts| !contexts.is_empty()) { return None; }
        let Type::Reference { mutable: true, inner } = self.place_reference_head(return_type, input.span).ok()?
            else { return None };
        if !self.types_equivalent(&inner, &element) || !self.borrows_validated_storage_slot(input.span) {
            return None;
        }
        self.call_input_place(receiver).map(|(place, _)| place)
            .or_else(|| self.interior_storage_of_place(receiver))
    }

    fn shared_input_bounds(
        &mut self, input: &Expr, owner: &Type, span: verum_ast::Span,
    ) -> Option<List<RecordReceiver>> {
        self.shared_input_origins(input, owner, span, true)
    }

    pub(in crate::infer) fn shared_input_origins(
        &mut self, input: &Expr, owner: &Type, span: verum_ast::Span, include_storage: bool,
    ) -> Option<List<RecordReceiver>> {
        if self.deref_adjustments.contains_key(&input.span) { return None; }
        let actual = self.observed_operand_type(input)?;
        let places = match actual {
            Type::Reference { mutable: false, inner } if self.types_equivalent(&inner, owner) => {
                if let Some(place) = self.reference_result_origin(input) {
                    List::from_single(place)
                } else if let Some(places) = self.interior_storage_origins_of_reference(input) {
                    places
                } else if self.observed_known_owned_payload(input) {
                    let origins = self.observed_operand_origins(input)?;
                    // Incoming stored references can have no loans local to this call.
                    if origins.is_empty() {
                        return Some(origins);
                    }
                    origins
                } else {
                    return None;
                }
            }
            actual if self.types_equivalent(&actual, owner) => self.borrowed_call_input_origins(
                input, AutoBorrowRoot::IncludeExclusive,
            ).or_else(|| self.interior_storage_of_place(input).map(List::from_single))?,
            _ => return None,
        };
        if places.is_empty() { return None; }
        let mut bounds = if include_storage { places.clone() } else { List::new() };
        for place in places {
            if include_storage && let Some(carried) = self.ctx.env.copied_input_payload_bounds(&place) {
                for source in carried {
                    if !bounds.contains(&source) { bounds.push(source); }
                }
                continue;
            }
            if !self.ctx.env.storage_has_payload_origins(place.binding)
                || !self.check_payload_origin_observation(&place, span) { return None; }
            for stored in self.ctx.env.referent_value_origins(&place)? {
                if !bounds.contains(&stored) { bounds.push(stored); }
            }
        }
        Some(bounds)
    }

    pub(super) fn collect_evaluated_operand_origins(
        &mut self,
        value: &Expr,
        found: &mut List<RecordReceiver>,
    ) {
        if let Some(origins) = self.observed_operand_origins(value) {
            for origin in origins {
                if !found.contains(&origin) { found.push(origin); }
            }
        } else {
            self.collect_reference_candidates(value, found);
        }
    }

    /// Prove which lexical origins a value can carry while its pattern bindings
    /// are live. A missing observation preserves the scrutinee as a candidate.
    fn match_value_origins(&mut self, body: &Expr) -> Option<List<RecordReceiver>> {
        let mut pending = List::from_iter([body]);
        let mut origins = List::new();
        while let Some(value) = pending.pop() {
            if !value.span.is_empty()
                && self.type_registry.lookup_expr(value.span)
                    .is_some_and(|ty| !self.carries_stored_loan(ty))
            {
                continue;
            }
            let inner = unparen(value);
            if !inner.span.is_empty()
                && let Some(observed) = self.evaluated_value_origins.get(&inner.span)
                && observed.complete
                && let Some(sources) = observed.origins.as_ref()
            {
                for source in sources {
                    if !origins.contains(source) {
                        origins.push(source.clone());
                    }
                }
                continue;
            }
            match &inner.kind {
                ExprKind::Path(path) => {
                    if self.type_registry.constructed_value(inner.span).is_some() {
                        continue;
                    }
                    let binding = &path.as_ident()?.name;
                    let sources = self.ctx.env.reference_candidates(binding);
                    if sources.is_empty() {
                        return None;
                    }
                    for source in sources {
                        if !origins.contains(&source) {
                            origins.push(source);
                        }
                    }
                }
                ExprKind::Tuple(parts) | ExprKind::Array(verum_ast::expr::ArrayExpr::List(parts)) => {
                    pending.extend(parts.iter());
                }
                ExprKind::Record { fields, base, .. } => {
                    for field in fields {
                        pending.push(field.value.as_ref()?);
                    }
                    pending.extend(base.as_deref());
                }
                ExprKind::Field { expr, .. } | ExprKind::TupleIndex { expr, .. } => {
                    match self.projected_value_origins(value) {
                        ProjectionOrigins::Known(sources) => for source in sources {
                            if !origins.contains(&source) {
                                origins.push(source);
                            }
                        },
                        ProjectionOrigins::Unknown => pending.push(expr),
                        ProjectionOrigins::Invalidated => return None,
                    }
                }
                ExprKind::Unary { op: UnOp::Deref, expr } => {
                    let operand = unparen(expr);
                    let Some(ty) = self.observed_operand_type(operand).or_else(|| {
                        self.type_registry.lookup_expr(operand.span).cloned()
                    }) else {
                        return None;
                    };
                    let mut operand_origins = List::new();
                    self.collect_reference_candidates(operand, &mut operand_origins);
                    let Some((_, payloads)) =
                        self.read_value_origins(ty, operand_origins, operand.span, true)
                    else {
                        return None;
                    };
                    for source in payloads {
                        if !origins.contains(&source) {
                            origins.push(source);
                        }
                    }
                }
                ExprKind::Call { args, .. } => {
                    if self.type_registry.constructed_value(value.span).is_some() {
                        pending.extend(args.iter());
                        continue;
                    }
                    if self.type_registry.callable_declaration(value.span).is_none() {
                        return None;
                    }
                    let Type::Function { params, contexts, .. } =
                        self.type_registry.lookup_call_target(value.span)? else { return None };
                    if params.len() != args.len()
                        || contexts.as_ref().is_some_and(|contexts| !contexts.is_empty())
                    {
                        return None;
                    }
                    if params.iter().all(|ty| !self.may_supply_call_borrow(ty)) {
                        // No parameter can supply a borrow.
                    } else if params.iter().all(|ty| {
                        !self.may_supply_call_borrow(ty)
                            || matches!(
                                self.unifier.apply(ty),
                                Type::Reference { .. } | Type::CheckedReference { .. }
                            )
                    }) && let Some(sources) = self
                        .evaluated_value_origins
                        .get(&value.span)
                        .and_then(|observed| observed.origins.as_ref())
                    {
                        for source in sources {
                            if !origins.contains(source) {
                                origins.push(source.clone());
                            }
                        }
                    } else {
                        return None;
                    }
                }
                ExprKind::MethodCall { args, .. } => {
                    if self.type_registry.constructed_value(value.span).is_some() {
                        pending.extend(args.iter());
                        continue;
                    }
                    // A static or direct instance declaration with empty contexts
                    // and only non-borrowing or safe managed-reference operands
                    // can only return loans already recorded in `evaluated_value_origins`
                    // (which respects `@noescape` parameters).
                    let is_static = self.type_registry.explicit_input_target(value.span).is_some();
                    let target = if is_static {
                        self.type_registry.explicit_input_target(value.span)?
                    } else {
                        if self.type_registry.callable_declaration(value.span).is_none() {
                            return None;
                        }
                        self.type_registry.lookup_call_target(value.span)?
                    };
                    let Type::Function { params, contexts, .. } = target else { return None };
                    let expected_len = if is_static { args.len() } else { args.len().checked_add(1)? };
                    if (params.len() != args.len() && params.len() != expected_len)
                        || contexts.as_ref().is_some_and(|contexts| !contexts.is_empty())
                    {
                        return None;
                    }
                    if is_static && params.iter().all(|ty| !self.may_supply_call_borrow(ty)) {
                        // No parameter can supply a borrow.
                    } else if params.iter().all(|ty| {
                        !self.may_supply_call_borrow(ty)
                            || matches!(
                                self.unifier.apply(ty),
                                Type::Reference { .. } | Type::CheckedReference { .. }
                            )
                    }) && let Some(sources) = self
                        .evaluated_value_origins
                        .get(&value.span)
                        .and_then(|observed| observed.origins.as_ref())
                    {
                        for source in sources {
                            if !origins.contains(source) {
                                origins.push(source.clone());
                            }
                        }
                    } else {
                        return None;
                    }
                }
                _ => return None,
            }
        }
        Some(origins)
    }

    pub(super) fn with_residual_loan_target<T>(
        &mut self, check: impl FnOnce(&mut Self) -> crate::Result<T>,
    ) -> crate::Result<(T, List<RecordReceiver>)> {
        let outer = self.residual_loan_target.replace(ResidualLoanTarget {
            region: self.borrow_tracker.scope_depth(),
            origins: List::new(),
        });
        let result = check(self);
        let target = std::mem::replace(&mut self.residual_loan_target, outer)
            .expect("scoped residual destination");
        result.map(|value| (value, target.origins))
    }

    pub(super) fn check_residual_loans(
        &mut self, operand: &Expr, carrier: &Type, residual: &Type, target_residual: &Type,
    ) -> crate::Result<()> {
        if self.collects_returned_loan_inputs() && self.residual_loan_target.is_none() {
            // A propagated residual is a distinct exit from the method.
            self.source_type_registration.returned_loan_inputs.as_mut().unwrap().names = None;
        }
        if !self.carries_stored_loan(residual) || !self.carries_stored_loan(target_residual) {
            return Ok(());
        }
        let Some(region) = self.residual_loan_target.as_ref().map(|target| target.region) else {
            return self.check_aggregate_escape(operand, carrier, true);
        };
        let origins = self.aggregate_origins(operand, carrier);
        self.retain_origins_in_region(&origins, region, operand.span)?;
        let target = self.residual_loan_target.as_mut().expect("active residual destination");
        for origin in origins {
            if !target.origins.contains(&origin) { target.origins.push(origin); }
        }
        Ok(())
    }

    pub(super) fn observe_control_result(
        &mut self, span: verum_ast::Span, value: &Expr, result: &Type,
        mut origins: List<RecordReceiver>,
    ) {
        for origin in self.aggregate_origins(value, result) {
            if !origins.contains(&origin) { origins.push(origin); }
        }
        self.record_evaluated_origins(span, Some(origins));
    }

    /// The success payload of a core sum is moved out of the evaluated
    /// operand. A user-defined Try implementation can compute another value,
    /// so its input loans are candidates, never an exhaustive receipt.
    pub(super) fn observe_try_output(
        &mut self, operand: &Expr, carrier: &Type, output: &Type, span: verum_ast::Span,
    ) {
        if !self.carries_stored_loan(output) { return; }
        let projection = crate::protocol::TryProtocolResolution::core_sum_arguments(carrier, false)
            .is_some_and(|arguments| self.types_equivalent(&arguments[0], output));
        let origins = self.aggregate_origins(operand, carrier);
        let complete = projection && self.complete_slot_value_origins(operand);
        self.record_owned_value_origins(span, Some(origins), complete);
    }

    pub(in crate::infer) fn evaluated_result_origins(&self, value: &Expr) -> Option<&List<RecordReceiver>> {
        let value = unparen(value);
        match &value.kind {
            ExprKind::Field { .. }
                if self.source_type_registration.bound_method_external_storage.contains_key(&value.span) =>
            {
                self.evaluated_value_origins.get(&value.span)?.origins.as_ref()
            }
            ExprKind::Await(_) | ExprKind::Call { .. } | ExprKind::MethodCall { .. } | ExprKind::MetaFunction { .. } | ExprKind::Closure { .. }
            | ExprKind::Binary { .. } | ExprKind::Index { .. } | ExprKind::Tuple(_) | ExprKind::Array(_) | ExprKind::Record { .. }
            | ExprKind::Comprehension { .. } | ExprKind::MapComprehension { .. } | ExprKind::SetComprehension { .. }
            | ExprKind::Loop { .. } | ExprKind::Try(_) | ExprKind::TryBlock(_)
            | ExprKind::TryRecover { .. } | ExprKind::TryRecoverFinally { .. } =>
                self.evaluated_value_origins.get(&value.span)?.origins.as_ref(),
            ExprKind::Match { .. } => self.evaluated_value_origins.get(&value.span)
                .filter(|observed| observed.complete)
                .and_then(|observed| observed.origins.as_ref()),
            _ => None,
        }
    }

    /// A visible loan is only one candidate when a producer can also read a
    /// context or callback environment. A checked insertion needs the complete
    /// set, including when an opaque result was first bound to a local.
    pub(super) fn complete_slot_value_origins(&mut self, value: &Expr) -> bool {
        let mut value = unparen(value);
        while let ExprKind::Block(block) | ExprKind::Unsafe(block) = &value.kind {
            let Some(tail) = block.expr.as_deref() else {
                return false;
            };
            if !block.stmts.is_empty() {
                return false;
            }
            value = unparen(tail);
        }
        if self
            .evaluated_value_origins
            .get(&value.span)
            .is_some_and(|observed| observed.complete && observed.origins.is_some())
        {
            return true;
        }
        // A selected module function or a proved capture-free closure has
        // a complete empty environment. The function type alone, or an
        // empty candidate list for an opaque value, cannot establish this.
        if !self.deref_adjustments.contains_key(&value.span)
            && (matches!(value.kind, ExprKind::Closure { .. })
                || matches!(value.kind, ExprKind::Path(_))
                    && matches!(self.type_registry.lookup_expr(value.span), Some(Type::Function { .. })))
            && self.callable_has_closed_environment(value)
        {
            return true;
        }
        match &value.kind {
            ExprKind::Path(_) => {
                self.reference_result_origin(value).is_some()
                    || self.interior_storage_of_reference(value).is_some()
                    || lexical_place_root(value)
                        .is_some_and(|name| self.ctx.env.binding_has_payload_origins(name))
            }
            ExprKind::TupleIndex { expr, index }
                if matches!(unparen(expr).kind, ExprKind::Call { .. } | ExprKind::MethodCall { .. })
                    && !self.deref_adjustments.contains_key(&expr.span)
                    && !self.deref_adjustments.contains_key(&value.span)
                    && matches!(self.type_registry.lookup_expr(expr.span),
                        Some(Type::Tuple(items)) if (*index as usize) < items.len()) =>
            {
                // Taking a member of a fresh tuple can carry any of the tuple's
                // stored loans. It does not borrow the field's temporary slot.
                self.complete_slot_value_origins(expr)
            }
            ExprKind::Field { expr, .. } | ExprKind::TupleIndex { expr, .. } => {
                // Moving an inline field carries its owner's stored loans. An
                // implicit dereference or an opaque earlier write needs its own proof.
                let (root, _) = field_root(value);
                lexical_place_root(root).is_some_and(|name| self.ctx.env.binding_has_payload_origins(name))
                    && self.call_input_place(expr).is_some()
            }
            ExprKind::Unary {
                op: UnOp::Ref | UnOp::RefMut | UnOp::RefChecked | UnOp::RefCheckedMut,
                expr: place,
            } => self.reference_result_origin(value).is_some()
                || self.interior_storage_of_reference(value).is_some()
                || self.stored_slice_borrow_origins(place).is_some(),
            ExprKind::Record {
                fields, base: None, ..
            } => fields.iter().all(|field| {
                let ty = match field.value.as_ref() {
                    Some(value) => self.type_registry.lookup_expr(value.span),
                    None => self
                        .ctx
                        .env
                        .lookup(&field.name.name)
                        .map(|scheme| &scheme.ty),
                };
                ty.is_some_and(|ty| !self.carries_stored_loan(ty))
            }),
            ExprKind::Call { .. } | ExprKind::MethodCall { .. } => {
                self.evaluated_result_origins(value).is_some()
                    && self.type_registry.declared_receiver(value.span).is_none()
                    && matches!(self.type_registry.explicit_input_target(value.span), Some(Type::Function { params, contexts, .. })
                        if contexts.as_ref().is_none_or(|contexts| contexts.is_empty())
                            && params.iter().all(|ty| !self.may_return_input_loan(ty)))
            }
            _ => false,
        }
    }

    pub(super) fn collect_reference_candidates(&mut self, value: &Expr, found: &mut List<RecordReceiver>) {
        fn add(found: &mut List<RecordReceiver>, source: RecordReceiver) {
            if !found.contains(&source) {
                found.push(source);
            }
        }
        // Use the result established by ordinary inference. Re-inferring here
        // would consume affine operands twice; descending into a loan-free
        // result confuses its evaluation inputs with its stored value.
        if !value.span.is_empty()
            && self.type_registry.lookup_expr(value.span)
                .is_some_and(|ty| !self.carries_stored_loan(ty))
        {
            return;
        }
        if let Some(origins) = self.evaluated_result_origins(value) {
            for origin in origins { add(found, origin.clone()); }
            return;
        }
        if let Some(source) = self.reference_result_origin(value) {
            add(found, source);
            return;
        }
        match &unparen(value).kind {
            ExprKind::Path(path) => {
                if let Some(name) = lexical_place_root(value)
                    && (path.as_ident().is_some() || self.ctx.env.binding_has_payload_origins(name))
                {
                    if let Some(place) = self.ctx.env.record_source(name, false) {
                        self.check_payload_origin_observation(&place, value.span);
                    }
                    for origin in self.ctx.env.reference_candidates(name) {
                        add(found, origin);
                    }
                }
            }
            ExprKind::Tuple(values) | ExprKind::Array(verum_ast::expr::ArrayExpr::List(values)) => {
                for value in values {
                    self.collect_reference_candidates(value, found);
                }
            }
            ExprKind::Array(verum_ast::expr::ArrayExpr::Repeat { value, .. }) => {
                self.collect_reference_candidates(value, found)
            }
            ExprKind::Record { fields, base, .. } => {
                for field in fields {
                    if let Some(value) = &field.value {
                        self.collect_reference_candidates(value, found);
                    } else {
                        for origin in self.ctx.env.reference_candidates(&field.name.name) {
                            add(found, origin);
                        }
                    }
                }
                if let Some(base) = base {
                    self.collect_reference_candidates(base, found);
                }
            }
            ExprKind::Field { expr, .. } | ExprKind::TupleIndex { expr, .. } => {
                match self.projected_value_origins(value) {
                    ProjectionOrigins::Known(origins) => for origin in origins { add(found, origin); },
                    ProjectionOrigins::Unknown => self.collect_reference_candidates(expr, found),
                    ProjectionOrigins::Invalidated => {}
                }
            }
            ExprKind::Unary { op: UnOp::Deref, expr } => {
                let ty = self.observed_operand_type(expr)
                    .or_else(|| self.type_registry.lookup_expr(expr.span).cloned());
                let mut origins = List::new();
                self.collect_reference_candidates(expr, &mut origins);
                if let Some(ty) = ty
                    && let Some((_, payloads)) = self.read_value_origins(ty, origins.clone(), value.span, true)
                {
                    origins = payloads;
                }
                for origin in origins { add(found, origin); }
            }
            ExprKind::Call { func, args, .. } => {
                if let Some(origins) = self.returned_value_origins(value) {
                    for origin in origins { add(found, origin); }
                    return;
                }
                for arg in args {
                    self.collect_reference_candidates(arg, found);
                }
                self.collect_reference_candidates(func, found);
            }
            ExprKind::MethodCall { receiver, args, .. } => {
                if let Some(origins) = self.returned_value_origins(value) {
                    for origin in origins { add(found, origin); }
                    return;
                }
                // A consumed receiver passes on any loans in its value. Only
                // a borrowed (or unresolved) receiver also lends its own slot.
                if self.type_registry.explicit_input_target(value.span).is_none() {
                    if !self.type_registry.consumes_receiver(value.span)
                        && let Some(sources) = self.borrowed_call_input_origins(receiver, AutoBorrowRoot::SharedOnly)
                    {
                        for source in sources { add(found, source); }
                    }
                    self.collect_reference_candidates(receiver, found);
                }
                for arg in args {
                    self.collect_reference_candidates(arg, found);
                }
            }
            ExprKind::Unary {
                op:
                    UnOp::Ref
                    | UnOp::RefMut
                    | UnOp::RefChecked
                    | UnOp::RefCheckedMut
                    | UnOp::RefUnsafe
                    | UnOp::RefUnsafeMut,
                expr,
            } => {
                self.collect_borrowed_place_candidates(expr, found);
            }
            ExprKind::Index { index, .. } if matches!(index.kind, ExprKind::Range { .. }) => {
                self.collect_borrowed_place_candidates(value, found);
            }
            ExprKind::Block(block) | ExprKind::Async(block) | ExprKind::Unsafe(block) => {
                self.collect_block_candidates(block, found)
            }
            ExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.collect_block_candidates(then_branch, found);
                if let Some(tail) = else_branch {
                    self.collect_reference_candidates(tail, found);
                }
            }
            ExprKind::Match { expr, arms } => {
                let mut uncertain = false;
                for arm in arms {
                    if let Some(origins) = self.evaluated_value_origins.get(&arm.body.span).and_then(|observed| observed.origins.as_ref()) {
                        for origin in origins {
                            add(found, origin.clone());
                        }
                    } else {
                        uncertain = true;
                        self.collect_reference_candidates(&arm.body, found);
                    }
                }
                if uncertain {
                    self.collect_reference_candidates(expr, found);
                }
            }
            ExprKind::NamedArg { value, .. } => self.collect_reference_candidates(value, found),
            _ => {}
        }
    }

    /// Resolve the object addressed by a record's observed shared reference.
    fn exact_record_field_referent(&mut self, value: &Expr) -> Option<(RecordReceiver, Type)> {
        let ExprKind::Field { expr: root, field } = &unparen(value).kind else { return None; };
        let name = lexical_place_root(unparen(root))?;
        if self.deref_adjustments.contains_key(&root.span) || self.deref_adjustments.contains_key(&value.span) {
            return None;
        }
        let record = self.ctx.env.lookup(name)?.ty.clone();
        if self.reference_mode(&record, root.span).ok()?.is_some() {
            return None;
        }
        let reference = self.lookup_field_type(&self.record_conversion_head(&record), &field.name)?;
        if !self.is_shared_reference_head(&reference, value.span).ok()? {
            return None;
        }
        self.ctx.env.exact_stored_field(name, &field.name).map(|place| (place, reference))
    }

    /// Field selection implicitly dereferences its receiver. Its value keeps
    /// the referent's payload loans, while an explicit `&receiver.field` still
    /// borrows that field's storage through the reference-formation path.
    fn projected_value_origins(&mut self, projection: &Expr) -> ProjectionOrigins {
        let receiver = match &unparen(projection).kind {
            ExprKind::Field { expr, field } => {
                if let Some((mut place, owner)) = self.call_input_place(expr)
                    .or_else(|| self.exact_record_field_referent(expr))
                    && let Some(ty) = self.lookup_field_type(&self.record_conversion_head(&owner), &field.name)
                {
                    // Copying a scalar field observes no stored references, even
                    // if a sibling field in the same record can carry one.
                    let Ok(ty) = self.unifier.try_apply(&ty, field.span) else { return ProjectionOrigins::Unknown };
                    if !self.carries_stored_loan(&ty) { return ProjectionOrigins::Known(List::new()); }
                    place.fields.push(field.name.clone());
                    if !self.check_payload_origin_observation(&place, projection.span) {
                        return ProjectionOrigins::Invalidated;
                    }
                    if !self.payload_loops.is_empty() && self.reference_mode(&ty, projection.span).ok().flatten().is_some() {
                        self.observe_loop_payload(&place, projection.span, true);
                    }
                    // An exclusive input with just one potentially lending field has
                    // no sibling field through which the same external loan can be read.
                    // Keep the address of that slot distinct from unrelated inline data.
                    let exclusive_field = place.fields.len() == 1
                        && self.ctx.env.is_incoming_referent(place.binding)
                        && matches!(self.place_reference_head(&owner, expr.span),
                            Ok(Type::Reference { mutable: true, .. } | Type::CheckedReference { mutable: true, .. }))
                        && self.extract_record_fields(&self.record_conversion_head(&owner)).is_ok_and(|fields|
                            fields.contains_key(&field.name) && fields.iter().all(|(name, ty)|
                                name == &field.name || !self.may_supply_call_borrow(ty)));
                    return self.ctx.env.inline_field_value_origins(&place, exclusive_field)
                        .map_or(ProjectionOrigins::Unknown, ProjectionOrigins::Known);
                }
                expr.as_ref()
            }
            ExprKind::TupleIndex { expr, .. } => expr.as_ref(),
            _ => return ProjectionOrigins::Unknown,
        };
        let receiver = unparen(receiver);
        let Some(ty) = self.observed_operand_type(receiver).or_else(|| {
            self.type_registry.lookup_expr(receiver.span).cloned()
        }) else { return ProjectionOrigins::Unknown; };
        let mut origins = List::new();
        self.collect_reference_candidates(receiver, &mut origins);
        self.projected_origins_for_type(ty, origins, receiver.span)
            .map_or(ProjectionOrigins::Unknown, |(_, origins)| ProjectionOrigins::Known(origins))
    }

    pub(super) fn projected_origins_for_type(
        &mut self,
        ty: Type,
        origins: List<RecordReceiver>,
        span: verum_ast::Span,
    ) -> Option<(Type, List<RecordReceiver>)> {
        self.read_value_origins(ty, origins, span, false)
    }

    pub(super) fn read_value_origins(
        &mut self,
        mut ty: Type,
        mut origins: List<RecordReceiver>,
        span: verum_ast::Span,
        single_dereference: bool,
    ) -> Option<(Type, List<RecordReceiver>)> {
        let mut expanded = List::new();
        loop {
            let inner = match ty {
                Type::Reference { inner, .. }
                | Type::CheckedReference { inner, .. }
                | Type::UnsafeReference { inner, .. } => inner,
                Type::Refined { base, .. } | Type::CapabilityRestricted { base, .. } => {
                    ty = *base;
                    continue;
                }
                _ => {
                    if expanded.contains(&ty) {
                        return None;
                    }
                    let head = self.place_reference_head(&ty, span).ok()?;
                    if head == ty {
                        return Some((ty, origins));
                    }
                    expanded.push(ty);
                    ty = head;
                    continue;
                }
            };
            let mut payloads = List::new();
            for origin in origins {
                if !self.check_payload_origin_observation(&origin, span) { return None; }
                let stored = self.ctx.env.referent_value_origins(&origin)?;
                for source in stored {
                    if !payloads.contains(&source) {
                        payloads.push(source);
                    }
                }
            }
            origins = payloads;
            ty = *inner;
            if single_dereference { return Some((ty, origins)); }
        }
    }

    fn collect_block_candidates(
        &mut self,
        block: &verum_ast::Block,
        found: &mut List<RecordReceiver>,
    ) {
        // Only the tail reaches the join. Its evaluated origins already
        // include loans carried through local bindings and nested calls.
        if let Some(origins) = block.expr.as_deref().and_then(|tail| self.evaluated_result_origins(tail)) {
            for origin in origins {
                if !found.contains(origin) { found.push(origin.clone()); }
            }
            return;
        }
        // The block's local names have gone out of scope. Include inputs of
        // local initializers rather than treating a local tail name as evidence.
        for stmt in &block.stmts {
            match &stmt.kind {
                StmtKind::Let {
                    value: Some(expr), ..
                }
                | StmtKind::Expr { expr, .. } => {
                    self.collect_reference_candidates(expr, found);
                }
                _ => {}
            }
        }
        if let Some(tail) = &block.expr {
            self.collect_reference_candidates(tail, found);
        }
    }

    /// The storage addressed by an explicit borrow or a `ref` pattern.
    /// This is separate from references already stored inside the value.
    pub(super) fn collect_borrowed_place_candidates(
        &mut self, expr: &Expr, found: &mut List<RecordReceiver>,
    ) {
        if let Some(origins) = self.stored_slice_borrow_origins(expr) {
            for origin in origins {
                if !found.contains(&origin) { found.push(origin); }
            }
        } else if let Some(storage) = self.interior_storage_of_place(expr) {
            if !found.contains(&storage) { found.push(storage); }
        } else if let Some((root, path)) = self.borrow_place(expr) {
            let referents = self.ctx.env.reference_candidates(&root);
            let slot = if !referents.is_empty() && self.projected_referent_mode(expr).is_some() {
                None
            } else {
                self.ctx.env.record_source(&root, false)
            };
            for mut source in slot.into_iter().chain(referents) {
                if let Some(path) = &path {
                    source.fields.extend(path.split('.').map(Into::into));
                }
                if !found.contains(&source) { found.push(source); }
            }
        } else if let Some(sources) = self.computed_field_borrow_origins(expr)
            .or_else(|| self.borrowed_call_input_origins(expr, AutoBorrowRoot::IncludeExclusive))
        {
            for source in sources {
                if !found.contains(&source) { found.push(source); }
            }
        }
    }

    pub(super) fn retain_origin(
        &mut self,
        origin: &RecordReceiver,
        holder: Option<&str>,
        span: verum_ast::Span,
    ) -> crate::Result<()> {
        let (root, slot) = self.ctx.env.record_loan_target(origin.binding)
            .ok_or(crate::TypeError::UnknownRecordOrigin { span })?;
        let field = (!origin.fields.is_empty()).then(|| origin.fields.join("."));
        let loan = self.borrow_tracker.borrow_place(root, Some(slot), field.as_deref(), false, span)?;
        self.borrow_tracker.clear_last_borrow();
        if let Some(holder) = holder {
            self.borrow_tracker.register_holder(holder, loan);
        }
        Ok(())
    }

    pub(super) fn reference_result_origin(&mut self, expr: &Expr) -> Option<RecordReceiver> {
        let mut expr = unparen(expr);
        // Built-in &*r and &mut *r reborrow the address already held by r.
        // A user-defined Deref can select a different object.
        while let ExprKind::Unary {
            op: op @ (UnOp::Ref | UnOp::RefMut | UnOp::RefChecked | UnOp::RefCheckedMut),
            expr: place,
        } = &expr.kind {
            let ExprKind::Unary { op: UnOp::Deref, expr: source } = &unparen(place).kind
                else { break; };
            let source = unparen(source);
            let ty = self.type_registry.lookup_expr(source.span)?;
            let head = self.place_reference_head(ty, source.span).ok()?;
            let (Type::Reference { mutable, .. } | Type::CheckedReference { mutable, .. }) = head
                else { return None; };
            if !mutable && matches!(op, UnOp::RefMut | UnOp::RefCheckedMut) { return None; }
            expr = source;
        }
        match &expr.kind {
            ExprKind::Path(_) => self.ctx.env.record_source(lexical_place_root(expr)?, true),
            ExprKind::Unary {
                op: op @ (UnOp::Ref | UnOp::RefMut | UnOp::RefChecked | UnOp::RefCheckedMut),
                expr,
            } => {
                let (origin, ty) = self.borrowed_record_place(expr).or_else(|| {
                    // An ordinary field of the incoming shared receiver has a
                    // stable address. Do not cross another reference or Deref.
                    if *op != UnOp::Ref { return None; }
                    let ExprKind::Field { expr: root, .. } = &unparen(expr).kind else { return None };
                    let ExprKind::Path(path) = &unparen(root).kind else { return None };
                    if !matches!(path.segments.as_slice(), [verum_ast::PathSegment::SelfValue])
                        || self.deref_adjustments.contains_key(&root.span)
                        || self.deref_adjustments.contains_key(&expr.span)
                        || !matches!(&self.ctx.env.lookup("self")?.ty, Type::Reference { mutable: false, .. })
                    { return None; }
                    let (place, ty) = self.call_input_place(expr)?;
                    (place.fields.len() == 1 && self.ctx.env.is_incoming_referent(place.binding))
                        .then_some((place, ty))
                })?;
                // &r borrows the slot holding r. Reusing r's referent as the
                // identity of that slot would lose one level of indirection.
                self.reference_mode(&ty, expr.span)
                    .ok()?
                    .is_none()
                    .then_some(origin)
            }
            ExprKind::Call { args, .. } | ExprKind::MethodCall { args, .. } => {
                if let ExprKind::MethodCall { receiver, .. } = &unparen(expr).kind
                    && let Some(place) = self.forwarded_receiver_place(expr.span, receiver)
                {
                    return Some(place);
                }
                let body = self.type_registry.returned_value(expr.span)?;
                if matches!(body.nodes.get(body.result)?, crate::context::ReturnedValueNode::BorrowedField { .. }) {
                    let origins = self.returned_value_origins(unparen(expr))?;
                    let [place] = origins.as_slice() else { return None; };
                    return Some(place.clone());
                }
                let index = body.forwarded_parameter()?;
                let Type::Function { params, return_type, .. } =
                    self.type_registry.lookup_call_target(expr.span)? else { return None };
                if self.unifier.apply(params.get(index)?) != self.unifier.apply(return_type) {
                    return None;
                }
                self.reference_result_origin(args.get(index)?)
            }
            _ => None,
        }
    }

    /// The call owns every argument loan until invocation. In particular a
    /// nested call returning a reference keeps its source borrowed alongside
    /// its siblings. Scalar-returning calls do not extend their input loans.
    pub(super) fn check_call_loans(
        &mut self,
        args: &[Expr],
        params: Option<&[Type]>,
        receiver: Option<(&Expr, bool, Option<&Type>)>,
    ) -> crate::Result<()> {
        struct Loan {
            root: verum_common::Text,
            binding: Option<u64>,
            field: Option<Text>,
            mutable: bool,
            span: verum_ast::Span,
            split_half: Option<(u64, u64)>,
        }
        fn overlaps(a: Option<&str>, b: Option<&str>) -> bool {
            match (a, b) {
                (Some(a), Some(b)) => {
                    a == b
                        || a.strip_prefix(b).is_some_and(|s| s.starts_with('.'))
                        || b.strip_prefix(a).is_some_and(|s| s.starts_with('.'))
                }
                _ => true,
            }
        }
        let mut loans = List::<Loan>::new();
        for (arg, receiver_mode, ty) in receiver
            .into_iter()
            .map(|(r, mode, ty)| (r, Some(mode), ty))
            .chain(
                args.iter()
                    .enumerate()
                    .map(|(i, arg)| (arg, None, params.and_then(|p| p.get(i)))),
            )
        {
            let observed = self.observed_operand_type(arg);
            let mode = ty
                .or(observed.as_ref())
                .map(|ty| self.reference_mode(ty, arg.span))
                .transpose()?
                .flatten();
            let earlier = loans.len();
            let mut add = |next: Loan| {
                if let Some(other) = loans.as_slice()[..earlier].iter().find(|loan| {
                    loan.root == next.root
                        && loan.binding.zip(next.binding).is_none_or(|(a, b)| a == b)
                        && (next.mutable || loan.mutable)
                        && overlaps(next.field.as_deref(), loan.field.as_deref())
                        && !next.split_half.is_some_and(|(own, sibling)| loan.split_half == Some((sibling, own)))
                }) {
                    return Err(crate::TypeError::BorrowConflict {
                        var: next.root,
                        existing_borrow_span: other.span,
                        existing_is_mut: other.mutable,
                        new_borrow_span: next.span,
                        new_is_mut: next.mutable,
                    });
                }
                loans.push(next);
                Ok(())
            };
            // An owned temporary is a new place, but its stored references
            // still coexist with earlier arguments and implicit reborrows.
            // Check actual acquisitions, never every field of an &mut self.
            if self.borrow_tracker.has_live_loans() && mode.is_none()
                && let Some(payload) = self.payload_loans(arg)
            {
                for (origin, id) in payload.iter() {
                    let Some(span) = self.borrow_tracker.unheld_exclusive_site(*id) else { continue; };
                    let (root, slot) = self.ctx.env.record_loan_target(origin.binding)
                        .ok_or(crate::TypeError::UnknownRecordOrigin { span: arg.span })?;
                    add(Loan {
                        root, binding: Some(slot),
                        field: (!origin.fields.is_empty()).then(|| origin.fields.join(".")),
                        mutable: true, span, split_half: None,
                    })?;
                }
            }
            // A copied pointee is a shared read. Keep it in the overlap
            // check against exclusive siblings, but allow another read.
            let read = if receiver_mode.is_none() && mode.is_none()
                && let Some(parameter) = ty
                && let Some(root) = super::write_places::lexical_place_root(arg)
            {
                self.reads_named_referent(root, parameter, arg.span)?
            } else {
                false
            };
            let Some(mutable) = receiver_mode
                .or(mode)
                .or_else(|| read.then_some(false))
                .or_else(|| self.argument_reference_mutability(arg))
            else {
                continue;
            };
            let mut origins = List::new();
            if receiver_mode.is_none() || mode.is_some() {
                self.collect_evaluated_operand_origins(arg, &mut origins);
            }
            let split_half = self.split_slice_operand(arg, ty, observed.as_ref());
            if origins.is_empty() {
                let place = match &unparen(arg).kind {
                    ExprKind::Unary {
                        op:
                            UnOp::Ref
                            | UnOp::RefMut
                            | UnOp::RefChecked
                            | UnOp::RefCheckedMut
                            | UnOp::RefUnsafe
                            | UnOp::RefUnsafeMut,
                        expr,
                    } => expr.as_ref(),
                    _ => arg,
                };
                if let Some((root, field)) = self.borrow_place(place) {
                    add(Loan {
                        binding: self.ctx.env.flow_binding(&root), root,
                        field: field.map(Text::from), mutable, span: arg.span, split_half,
                    })?;
                }
            }
            for origin in origins {
                let (root, slot) = self.ctx.env.record_loan_target(origin.binding)
                    .ok_or(crate::TypeError::UnknownRecordOrigin { span: arg.span })?;
                add(Loan {
                    root, binding: Some(slot),
                    field: (!origin.fields.is_empty()).then(|| origin.fields.join(".")),
                    mutable, span: arg.span, split_half,
                })?;
            }
        }
        Ok(())
    }

    pub(super) fn check_payload_origin_observation(&mut self, source: &RecordReceiver, read_span: verum_ast::Span) -> bool {
        let Some(write_span) = self.ctx.env.unverified_payload_write(source) else {
            return true;
        };
        if self.condition_copied_argument_read(source, write_span) { return true; }
        let mut place = self.ctx.env.record_storage_name(source.binding).unwrap_or_else(|| "value".into());
        for field in &source.fields {
            place.push('.');
            place.push_str(field);
        }
        if !matches!(self.diagnostic_sources().last(),
            Some(crate::TypeError::UnverifiedPayloadLoan { place: p, read_span: r, write_span: w })
                if p == &place && *r == read_span && *w == write_span)
        {
            self.push_diagnostic_for(crate::TypeError::UnverifiedPayloadLoan {
                place, read_span, write_span,
            });
        }
        false
    }

    /// A single registry operation selected from its actual declaration may
    /// publish its operand roles across an import. Retain their order even
    /// when the wrapper has renamed or reordered its formal parameters.
    fn direct_slot_operation(
        &self,
        span: verum_ast::Span,
        arity: usize,
    ) -> Option<(
        &'static verum_vbc::intrinsics::registry::Intrinsic,
        List<usize>,
    )> {
        let (_, source) = self.type_registry.callable_declaration(span)?;
        if !source.contexts.is_empty()
            || source.is_async
            || source.is_generator
            || source.is_meta
            || source.extern_abi.is_some()
            || source.is_variadic
            || !source.attributes.is_empty()
            || source.std_attr.is_some()
            || source.throws_clause.is_some()
            || !source.requires.is_empty()
            || !source.ensures.is_empty()
            || source.params.len() != arity
        {
            return None;
        }
        let (operation, args) = super::callable_properties::direct_intrinsic_body(source)?;
        if args.len() != arity || (!source.is_unsafe
            && !matches!(operation.storage_layout_operation(), Some((_, StorageLayoutOp::Stride)))) {
            return None;
        }
        let mut positions = List::new();
        for arg in args {
            let position = super::callable_properties::forwarded_parameter_index(source, arg)?;
            if positions.contains(&position) {
                return None;
            }
            positions.push(position);
        }
        Some((operation, positions))
    }

    /// Keep a destructive read distinct from an observation of the same slot.
    pub(super) fn selected_owned_slot_read(
        &self,
        span: verum_ast::Span,
    ) -> Option<(verum_common::well_known_types::WellKnownType, bool, [usize; 2])> {
        let Type::Function { params, return_type, .. } = self.type_registry.lookup_call_target(span)?
        else { return None };
        let (carrier, take, positions, _) = self.slot_read_signature(span, params, return_type)?;
        Some((carrier, take, positions))
    }

    pub(super) fn direct_owned_slot_write(
        &self,
        span: verum_ast::Span,
        params: &[Type],
    ) -> Option<[usize; 2]> {
        let (operation, positions) = self.direct_slot_operation(span, 3)?;
        let [owner, index, payload] = positions.as_slice() else {
            return None;
        };
        let Type::Function { return_type, .. } = self.type_registry.lookup_call_target(span)?
        else {
            return None;
        };
        if self.unifier.apply(return_type) != Type::Unit {
            return None;
        }
        let element = self.owned_slot_element(
            params.get(*owner)?,
            operation.owned_slot_write_carrier()?,
            true,
            span,
        )?;
        (self.types_equivalent(&element, params.get(*payload)?)
            && self.types_equivalent(params.get(*index)?, &Type::Int))
        .then_some([*owner, *payload])
    }

    fn owned_slot_element(
        &self,
        ty: &Type,
        carrier: verum_common::well_known_types::WellKnownType,
        exclusive: bool,
        span: verum_ast::Span,
    ) -> Option<Type> {
        let Type::Reference { mutable, inner } = self.place_reference_head(ty, span).ok()? else {
            return None;
        };
        if exclusive && !mutable {
            return None;
        }
        let (name, args) = self.conversion_nominal_head(&inner)?;
        if self.declared_runtime_storage_carrier(&name)? != carrier {
            return None;
        }
        if carrier == verum_common::well_known_types::WellKnownType::Map {
            let [key, value] = args else { return None };
            let pointer = self.lookup_field_type(&inner, "entries")?;
            let Type::Pointer {
                mutable: true,
                inner: slot,
            } = self.place_reference_head(&pointer, span).ok()?
            else {
                return None;
            };
            let (slot_name, [stored_key, stored_value]) = self.conversion_nominal_head(&slot)?
            else {
                return None;
            };
            return (slot_name.as_str() == "core.collections.map.Slot"
                && self.types_equivalent(key, stored_key)
                && self.types_equivalent(value, stored_value))
            .then_some(*slot);
        }
        let [element] = args else { return None };
        Some(element.clone())
    }

    /// Return the actual backing argument only for a complete forwarding
    /// declaration with the primitive's operand and result types.
    pub(super) fn declared_storage_layout_operand(
        &self, span: verum_ast::Span, args: &[Expr], params: &[Type], result: &Type,
    ) -> Option<(usize, StorageLayoutOp)> {
        if !matches!(args.len(), 1 | 2 | 4) || args.iter().any(|arg| self.deref_adjustments.contains_key(&arg.span)) {
            return None;
        }
        let (operation, positions) = self.direct_slot_operation(span, args.len())?;
        let (carrier, layout) = operation.storage_layout_operation()?;
        let owner = match (layout, positions.as_slice()) {
            (StorageLayoutOp::Stride, [owner]) if self.types_equivalent(result, &Type::Int) => *owner,
            (StorageLayoutOp::Resize, [owner, capacity]) if self.types_equivalent(result, &Type::Bool)
                && self.types_equivalent(params.get(*capacity)?, &Type::Int) => *owner,
            (StorageLayoutOp::MoveWithin, [owner, from, to, count])
                if self.types_equivalent(result, &Type::Unit)
                    && [from, to, count].into_iter().all(|i| {
                        params.get(*i).is_some_and(|ty| self.types_equivalent(ty, &Type::Int))
                    }) => *owner,
            _ => return None,
        };
        self.owned_slot_element(params.get(owner)?, carrier, layout != StorageLayoutOp::Stride, span)?;
        Some((owner, layout))
    }

    pub(super) fn observe_storage_layout(&mut self, owner: &Expr, layout: StorageLayoutOp) {
        // A resize can relocate the allocation. A move can change which
        // element occupies a slot. Neither supplies a loan from outside this
        // owner, and neither makes an earlier unverified write safe.
        if layout != StorageLayoutOp::Stride {
            self.invalidate_input_referent_refinements(std::iter::once(owner));
        }
    }

    pub(super) fn check_storage_layout(
        &mut self, operation: &'static verum_vbc::intrinsics::registry::Intrinsic,
        carrier: verum_common::well_known_types::WellKnownType, layout: StorageLayoutOp,
        args: &[Expr], expression: &Expr,
    ) -> crate::Result<Type> {
        let span = expression.span;
        let operands = &args[1..]; // the caller resolved the first operand to this operation
        if operands.len() != usize::from(operation.param_count) {
            return Err(crate::TypeError::wrong_arg_count(operation.name.into(),
                usize::from(operation.param_count), operands.len(), span));
        }
        let exclusive = layout != StorageLayoutOp::Stride;
        if exclusive {
            self.require_slot_access(operation.name, span)?;
        }
        self.with_call_place_types(expression, operands, |checker| {
            let owner = &operands[0];
            let owner_type = checker.synth_expr(owner)?.ty;
            let Some(owner_elem) = checker.owned_slot_element(&owner_type, carrier, exclusive, owner.span) else {
                return Err(crate::TypeError::OtherWithCodeSpanned {
                    code: "E0444".into(),
                    msg: format!("{} requires {}reference to its declared {} storage", operation.name,
                        if exclusive { "an exclusive " } else { "a " }, carrier.as_str()).into(),
                    span: owner.span,
                });
            };
            let mut params = List::with_capacity(operands.len());
            params.push(owner_type);
            if layout == StorageLayoutOp::TransferBetween {
                // Operands: (dst: &mut List<T>, dst_offset: Int, src: &List<T>, src_offset: Int, count: Int)
                checker.check_expr(&operands[1], &Type::Int)?;
                params.push(Type::Int);
                let src_type = checker.synth_expr(&operands[2])?.ty;
                let Some(src_elem) = checker.owned_slot_element(&src_type, carrier, false, operands[2].span) else {
                    return Err(crate::TypeError::OtherWithCodeSpanned {
                        code: "E0444".into(),
                        msg: format!(
                            "{} requires a readable reference to its source {} storage",
                            operation.name,
                            carrier.as_str()
                        )
                        .into(),
                        span: operands[2].span,
                    });
                };
                if !checker.types_equivalent(&owner_elem, &src_elem) {
                    return Err(crate::TypeError::OtherWithCodeSpanned {
                        code: "E0444".into(),
                        msg: format!(
                            "{} requires matching element types between destination and source {}",
                            operation.name,
                            carrier.as_str()
                        )
                        .into(),
                        span: operands[2].span,
                    });
                }
                params.push(src_type);
                checker.check_expr(&operands[3], &Type::Int)?;
                params.push(Type::Int);
                checker.check_expr(&operands[4], &Type::Int)?;
                params.push(Type::Int);
            } else {
                for index in &operands[1..] {
                    checker.check_expr(index, &Type::Int)?;
                    params.push(Type::Int);
                }
            }
            checker.check_call_loans(operands, Some(&params), None)?;
            checker.observe_storage_layout(owner, layout);
            if layout == StorageLayoutOp::TransferBetween
                && !checker.retain_slot_transfer(owner, &operands[2], &owner_elem, span)?
            {
                checker.retain_possible_call_writes(
                    span,
                    operands,
                    Some(&params),
                    None,
                    None,
                    &Default::default(),
                )?;
            }
            Ok(match layout {
                StorageLayoutOp::Stride => Type::Int,
                StorageLayoutOp::Resize => Type::Bool,
                StorageLayoutOp::MoveWithin | StorageLayoutOp::TransferBetween => Type::Unit,
            })
        })
    }

    fn require_slot_access(&self, operation: &str, span: verum_ast::Span) -> crate::Result<()> {
        if self.allows_unsafe_operation() {
            Ok(())
        } else {
            Err(crate::TypeError::OtherWithCodeSpanned {
                code: "E0444".into(),
                msg: format!("{operation} requires unsafe access to storage").into(),
                span,
            })
        }
    }

    pub(super) fn slot_backing_place(&mut self, owner: &Expr) -> Option<RecordReceiver> {
        self.reference_result_origin(owner).or_else(|| self.call_input_place(owner).map(|place| place.0))
    }

    pub(super) fn index_slot_snapshot(
        &mut self, backing: &RecordReceiver, element: &Type, span: verum_ast::Span,
    ) -> Option<(RecordReceiver, List<RecordReceiver>)> {
        let origins = self.stored_slot_origins(backing, element, span)?;
        Some((backing.clone(), origins))
    }

    /// Owning a sequence moves its stored values. Borrowing the same sequence
    /// lends an element of its backing storage for the lifetime of the input.
    pub(super) fn sequence_iteration_origins(
        &mut self, source: &Expr, iterable: &Type, item: &Type,
    ) -> Option<List<RecordReceiver>> {
        use verum_common::well_known_types::{WellKnownProtocol, WellKnownType};
        let iterable = self.unifier.apply(iterable);
        let (sequence, borrowed) = match &iterable {
            Type::Reference { inner, mutable } => (inner.as_ref(), Some(*mutable)),
            _ => (&iterable, None),
        };
        let element = match sequence {
            Type::Array { element, .. } => element.as_ref(),
            _ => {
                let (owner, [element]) = self.conversion_nominal_head(sequence)? else { return None };
                if self.declared_runtime_storage_carrier(&owner) != Some(WellKnownType::List) {
                    return None;
                }
                // A structural iterator or a specialized implementation with
                // the same concrete Item can yield a loan of its own cursor.
                let protocol = Self::text_to_path(&self.source_operator_name(WellKnownProtocol::IntoIterator)?);
                let checker = self.protocol_checker.read();
                let (implementation, _) = checker.find_impl_with_substitution(sequence, &protocol)?;
                let (module, _, _) = checker.method_source_for_implementation(implementation, &"into_iter".into())?;
                let (_, [Type::Var(parameter)]) = self.conversion_nominal_head(&implementation.for_type)? else { return None };
                if owner.rsplit_once('.')?.0 != module.as_str()
                    || !implementation.parameters.contains(&crate::context::GenericBinder::Type(*parameter))
                    || implementation.ordinary_associated_type(&"Item".into()).ok()?? != &Type::Var(*parameter)
                {
                    return None;
                }
                element
            }
        };
        if let Some(mutable) = borrowed {
            let Type::Reference { inner, mutable: item_mutable } = item else { return None };
            if *item_mutable != mutable || !self.types_equivalent(element, inner) || self.carries_stored_loan(element) {
                return None;
            }
            // A pattern may also expose a reference already stored inside an
            // element. Its referent needs separate payload evidence.
            let origin = match &unparen(source).kind {
                ExprKind::Unary { op: UnOp::Ref | UnOp::RefMut, expr } => self.call_input_place(expr)?.0,
                _ => self.reference_result_origin(source)?,
            };
            return Some(List::from_single(origin));
        }
        if !self.types_equivalent(element, item) || !self.complete_slot_value_origins(source) {
            return None;
        }
        Some(self.aggregate_origins(source, &iterable))
    }

    pub(super) fn observe_indexed_slot(
        &mut self,
        span: verum_ast::Span,
        element: &Type,
        snapshot: Option<(RecordReceiver, List<RecordReceiver>)>,
        backing: Option<&RecordReceiver>,
        fallback: Option<(List<RecordReceiver>, bool)>,
    ) {
        let Some((backing, mut origins)) = snapshot else {
            if let Some((mut candidates, complete)) = fallback {
                if let Some(place) = backing
                    && let Some(after) = self.ctx.env.collection_element_origins(place)
                {
                    for origin in after {
                        if !candidates.contains(&origin) {
                            candidates.push(origin);
                        }
                    }
                }
                if complete || !candidates.is_empty() {
                    self.record_owned_value_origins(span, Some(candidates), complete);
                } else {
                    self.record_owned_value_origins(span, None, false);
                }
            } else {
                self.record_owned_value_origins(span, None, false);
            }
            return;
        };
        // The pre-key snapshot and the post-key check are one source read.
        self.observe_loop_slot(&backing, span, element, &origins);
        // Include loans a checked write installed in the same storage while
        // evaluating the key.
        let after = self.stored_slot_origins(&backing, element, span);
        if let Some(after) = &after {
            for origin in after {
                if !origins.contains(origin) { origins.push(origin.clone()); }
            }
        }
        self.record_owned_value_origins(span, Some(origins), after.is_some());
    }

    /// Read a stored value, independently of how long the reference to its
    /// backing owner lives. An unknown prior mutation keeps the observed
    /// contents unproved. Taking a slot also invalidates structural facts.
    pub(super) fn slot_value_origins(
        &mut self,
        owner: &Expr,
        element: &Type,
        take: bool,
    ) -> Option<List<RecordReceiver>> {
        if let Some(backing) = self.slot_backing_place(owner) {
            if take {
                self.refinement_evidence.invalidate_write(std::slice::from_ref(&backing));
            }
            let stored = self.stored_slot_origins(&backing, element, owner.span)?;
            if !self.payload_loops.is_empty() && self.carries_stored_loan(element) {
                self.observe_loop_slot(&backing, owner.span, element, &stored);
            }
            return Some(stored);
        }

        let (backing, collection) = self.exclusive_interior_field(owner).ok()??;
        let (carrier, [item]) = self.conversion_nominal_head(&collection)? else { return None };
        self.declared_runtime_storage_carrier(&carrier)?;
        if !self.types_equivalent(item, element) { return None; }
        if take { self.refinement_evidence.invalidate_write(std::slice::from_ref(&backing)); }
        if !self.carries_stored_loan(element) { return Some(List::new()); }
        if !self.check_payload_origin_observation(&backing, owner.span)
            || !self.ctx.env.storage_has_payload_origins(backing.binding)
        {
            return None;
        }
        // An element moved out of a nested owning collection can carry any
        // loan in its backing allocation, including a previous insertion.
        let origins = self.ctx.env.collection_element_origins(&backing)?;
        self.observe_loop_slot(&backing, owner.span, element, &origins);
        Some(origins)
    }

    pub(super) fn stored_slot_origins(&mut self, backing: &RecordReceiver, element: &Type, span: verum_ast::Span) -> Option<List<RecordReceiver>> {
        if !self.carries_stored_loan(element) {
            return Some(List::new());
        }
        if !self.check_payload_origin_observation(backing, span)
            || !self.ctx.env.storage_has_payload_origins(backing.binding)
        {
            return None;
        }
        if !backing.fields.is_empty() {
            // An inline collection owns its elements. A field containing a
            // reference to some other collection needs that referent's facts.
            let name = self.ctx.env.record_storage_name(backing.binding)?;
            if self.ctx.env.record_source(&name, false)?.binding != backing.binding { return None; }
            let mut stored = self.record_conversion_head(&self.ctx.env.lookup(&name)?.ty);
            for field in &backing.fields {
                stored = self.lookup_field_type(&stored, field)?;
                if self.reference_mode(&stored, span).ok()?.is_some() { return None; }
            }
            let (carrier, [item]) = self.conversion_nominal_head(&stored)? else { return None; };
            self.declared_runtime_storage_carrier(&carrier)?;
            if !self.types_equivalent(item, element) { return None; }
        }
        self.ctx.env.collection_element_origins(backing)
    }

    fn slot_read_signature(
        &self,
        span: verum_ast::Span,
        params: &[Type],
        result: &Type,
    ) -> Option<(verum_common::well_known_types::WellKnownType, bool, [usize; 2], Type)> {
        let (operation, positions) = self.direct_slot_operation(span, 2)?;
        let (carrier, take) = operation.owned_slot_read_carrier()?;
        let [owner, index] = positions.as_slice() else { return None };
        let element = self.owned_slot_element(params.get(*owner)?, carrier, take, span)?;
        (self.types_equivalent(&element, result)
            && self.types_equivalent(params.get(*index)?, &Type::Int))
            .then_some((carrier, take, [*owner, *index], element))
    }

    pub(super) fn imported_slot_read_origins(
        &mut self,
        span: verum_ast::Span,
        args: &[Expr],
        params: &[Type],
        result: &Type,
    ) -> Option<List<RecordReceiver>> {
        if args.iter().any(|argument| self.deref_adjustments.contains_key(&argument.span)) {
            return None;
        }
        let (_, take, [owner, _], element) = self.slot_read_signature(span, params, result)?;
        self.slot_value_origins(args.get(owner)?, &element, take)
    }

    /// An exchange into an inline field of a List element can displace any
    /// loan already held by the element. References and user-defined indexers
    /// need evidence for the separate storage they select.
    fn indexed_exchange(&mut self, place: &Expr, result: &Type) -> Option<ExchangeDestination> {
        let (indexed, field) = match &place.kind {
            ExprKind::Field { expr, field } => (unparen(expr), Some(field)),
            _ => (place, None),
        };
        let ExprKind::Index { expr: owner, index } = &indexed.kind else { return None };
        if !matches!(unparen(index).kind, ExprKind::Path(_) | ExprKind::Literal(_))
            || [owner.span, indexed.span, place.span].iter().any(|span| self.deref_adjustments.contains_key(span))
            || !self.types_equivalent(self.type_registry.lookup_expr(index.span)?, &Type::Int)
        {
            return None;
        }
        let owner_ty = self.type_registry.lookup_expr(owner.span)?;
        let head = self.place_reference_head(owner_ty, owner.span).ok()?;
        let storage = match head.reference_parts() {
            Some((referent, true, _)) => self.place_reference_head(referent, owner.span).ok()?,
            Some(_) => return None,
            None => head,
        };
        let item = self.declared_list_element(&storage)?;
        let slot = if let Some(field) = field {
            self.lookup_field_type(&item, &field.name)?
        } else {
            item.clone()
        };
        if !self.types_equivalent(&slot, result) { return None; }
        Some(ExchangeDestination::ListElement { backing: self.slot_backing_place(owner)?, item })
    }

    /// The invocation bounds an exclusive reborrow of a moved capture. A
    /// registered exchange only borrows that reference while moving contents
    /// through the material slot which the capture was observed to designate.
    fn exchange_referent(&mut self, reference: &Expr) -> Option<RecordReceiver> {
        self.reference_result_origin(reference).or_else(|| {
            let ExprKind::Path(path) = &unparen(reference).kind else { return None };
            let capture = self.ctx.env.record_source(path.as_ident()?.as_str(), false)?;
            self.closure_return_scope.as_ref()?.exclusive_targets.get(&capture.binding).cloned()
        })
    }

    /// A registered exchange returns the old value already present in its
    /// destination. A reference in that value keeps its original referent.
    /// The mutable borrow of the slot itself lasts only through the call.
    fn exchanged_slot(
        &mut self,
        span: verum_ast::Span,
        args: &[Expr],
        params: &[Type],
        result: &Type,
    ) -> Option<(ExchangeDestination, Type, Option<usize>)> {
        let (slot, replacement) = self.exchange_parameters(span)?;
        self.exchanged_slot_for(span, slot, replacement, args, params, result)
    }

    fn exchanged_slot_for(
        &mut self,
        span: verum_ast::Span,
        slot: usize,
        replacement: Option<usize>,
        args: &[Expr],
        params: &[Type],
        result: &Type,
    ) -> Option<(ExchangeDestination, Type, Option<usize>)> {
        if args.len() != params.len() || args.iter().any(|arg| self.deref_adjustments.contains_key(&arg.span)) {
            return None;
        }
        let Type::Reference { mutable: true, inner } = self.place_reference_head(params.get(slot)?, span).ok()?
            else { return None; };
        if !self.types_equivalent(&inner, result) || inner.contains_type(|ty|
            matches!(ty, Type::Unknown | Type::Placeholder { .. }))
        {
            return None;
        }
        let argument = unparen(args.get(slot)?);
        let mut sole_input_field = false;
        let origin = if let ExprKind::Unary { op: UnOp::RefMut, expr } = &argument.kind {
            let place = unparen(expr);
            if let Some(destination) = self.indexed_exchange(place, &inner) {
                return Some((destination, *inner, replacement));
            }
            match &place.kind {
                ExprKind::Path(path) => self.ctx.env.record_source(path.as_ident()?.as_str(), false)?,
                ExprKind::Unary { op: UnOp::Deref, expr: reference } => {
                    // A built-in exclusive reborrow designates the same slot.
                    // A user-defined DerefMut can select different storage.
                    let reference = unparen(reference);
                    let ty = self.type_registry.lookup_expr(reference.span)?;
                    let Type::Reference { mutable: true, inner: pointee } =
                        self.place_reference_head(ty, reference.span).ok()? else { return None; };
                    if !self.types_equivalent(&pointee, &inner) { return None; }
                    self.exchange_referent(reference)?
                }
                ExprKind::Field { expr: owner, field } => {
                    let (mut origin, ty) = self.call_input_place(owner)?;
                    let head = self.record_conversion_head(&ty);
                    let field_ty = self.lookup_field_type(&head, &field.name)?;
                    let field_ty = self.unifier.try_apply(&field_ty, field.span).ok()?;
                    if !self.types_equivalent(&field_ty, &inner) { return None; }
                    // Moving the only direct field of an incoming record transfers its
                    // entire contents. A nested projection or a second field can
                    // still contain storage borrowed by the old value.
                    sole_input_field = origin.fields.is_empty()
                        && lexical_place_root(unparen(owner)).is_some()
                        && !self.deref_adjustments.contains_key(&owner.span)
                        && !self.deref_adjustments.contains_key(&place.span)
                        && matches!(self.place_reference_head(&ty, owner.span).ok()?,
                            Type::Reference { mutable: true, .. })
                        && self.resolve_to_record_type(&head).is_some_and(|fields|
                            fields.len() == 1 && fields.contains_key(&field.name));
                    origin.fields.push(field.name.clone());
                    origin
                }
                _ => return None,
            }
        } else {
            self.exchange_referent(argument)?
        };
        if !self.ctx.env.storage_has_payload_origins(origin.binding)
            || !self.check_payload_origin_observation(&origin, argument.span)
        {
            return None;
        }
        let complete_input = origin.fields.is_empty() || sole_input_field;
        Some((ExchangeDestination::Place { location: origin, complete_input }, *inner, replacement))
    }

    /// Attribute the old payload to the returned value before recording the
    /// closed store. An earlier unknown write still invalidates this proof.
    pub(super) fn observe_closed_receiver_exchange(
        &mut self,
        span: verum_ast::Span,
        receiver: &Expr,
        result: &Type,
    ) -> crate::Result<Option<bool>> {
        if !self.carries_stored_loan(result)
            || self.deref_adjustments.contains_key(&receiver.span)
        {
            return Ok(None);
        }
        // A local payload can be exchanged with the result. Through a
        // reference the binding denotes a loan, not the owned payload slot.
        // Keep the ordinary call and reborrow analysis for that case.
        let Some((place, owned)) = self.record_place_for_auto_borrow(receiver, AutoBorrowRoot::OwnedOnly)
            else { return Ok(None); };
        let Some(place) = self.closed_receiver_exchange(span, result, &owned, place) else {
            return Ok(None);
        };
        if !self.check_payload_origin_observation(&place, receiver.span) {
            return Ok(None);
        }
        // When the receiver has conservative bounds only, preserve ordinary
        // call-result inference. The write proof does not make them complete.
        let origins = if self.ctx.env.storage_has_payload_origins(place.binding) {
            self.ctx.env.exchanged_value_origins(&place)
        } else {
            None
        };
        let complete = origins.is_some();
        if complete {
            self.record_owned_value_origins(span, origins, true);
        }
        self.retain_addressed_store(
            Some(List::from_single(place.clone())), Some(&place), &[], true, span,
        )?;
        Ok(Some(complete))
    }

    pub(super) fn observe_value_exchange(
        &mut self, span: verum_ast::Span, args: &[Expr], params: &[Type], result: &Type,
    ) -> crate::Result<Option<bool>> {
        let Some((slot, replacement)) = self.exchange_parameters(span) else {
            return Ok(None);
        };
        self.observe_value_exchange_for(span, slot, replacement, args, params, result)
    }

    fn observe_value_exchange_for(
        &mut self,
        span: verum_ast::Span,
        slot: usize,
        replacement: Option<usize>,
        args: &[Expr],
        params: &[Type],
        result: &Type,
    ) -> crate::Result<Option<bool>> {
        let Some((destination, element, replacement)) =
            self.exchanged_slot_for(span, slot, replacement, args, params, result)
        else {
            return Ok(None);
        };
        // Capture the old contents before retaining any loan in the new value.
        let (destination, old) = match destination {
            ExchangeDestination::ListElement { backing, item } => {
                let old = if self.carries_stored_loan(&element) {
                    let Some(old) = self.stored_slot_origins(&backing, &item, span) else { return Ok(None) };
                    old
                } else {
                    List::new()
                };
                (backing, old)
            }
            ExchangeDestination::Place { location: place, complete_input } => {
                let old = if self.carries_stored_loan(&element) {
                    let Some(old) = self.ctx.env.exchanged_place_origins(&place, complete_input) else { return Ok(None) };
                    old
                } else {
                    List::new()
                };
                (place, old)
            }
        };
        self.record_owned_value_origins(span, Some(old), true);
        let accounted_for = match replacement.and_then(|index| args.get(index)) {
            Some(value) => self.retain_slot_payload_at(destination, value, &element, span)?,
            None => false,
        };
        Ok(Some(accounted_for))
    }

    pub(super) fn check_slot_read(
        &mut self,
        operation: &'static verum_vbc::intrinsics::registry::Intrinsic,
        carrier: verum_common::well_known_types::WellKnownType,
        take: bool,
        args: &[Expr],
        expression: &Expr,
    ) -> crate::Result<Type> {
        let span = expression.span;
        let expected_arity = usize::from(operation.param_count);
        if args.len() != expected_arity + 1 {
            return Err(crate::TypeError::wrong_arg_count(
                operation.name.into(),
                expected_arity,
                args.len().saturating_sub(1),
                span,
            ));
        }
        let owner = &args[1];
        let index = &args[2];
        self.require_slot_access(operation.name, span)?;
        self.with_call_place_types(expression, &args[1..], |checker| {
            let owner_type = checker.synth_expr(owner)?.ty;
            let element = checker
                .owned_slot_element(&owner_type, carrier, take, owner.span)
                .ok_or_else(|| crate::TypeError::OtherWithCodeSpanned {
                    code: "E0444".into(),
                    msg: format!(
                        "{} requires {}reference to its declared {} storage",
                        operation.name,
                        if take { "an exclusive " } else { "a " },
                        carrier.as_str()
                    )
                    .into(),
                    span: owner.span,
                })?;
            checker.check_expr(index, &Type::Int)?;
            let mut parameters = List::from_iter([owner_type, Type::Int]);
            if expected_arity == 3 {
                checker.check_expr(&args[3], &Type::Int)?;
                parameters.push(Type::Int);
            }
            checker.check_call_loans(&args[1..], Some(&parameters), None)?;
            if let Some(origins) = checker.slot_value_origins(owner, &element, take) {
                checker.record_owned_value_origins(span, Some(origins), true);
            } else {
                checker.observe_call_result_origins(
                    span,
                    &element,
                    &args[1..],
                    Some(&parameters),
                    None,
                    None,
                    None,
                )?;
            }
            Ok(element)
        })
    }

    pub(super) fn check_map_replace_value(
        &mut self,
        operation: &'static verum_vbc::intrinsics::registry::Intrinsic,
        args: &[Expr],
        expression: &Expr,
    ) -> crate::Result<Type> {
        let span = expression.span;
        let [_, owner, index, replacement] = args else {
            return Err(crate::TypeError::wrong_arg_count(
                operation.name.into(),
                3,
                args.len().saturating_sub(1),
                span,
            ));
        };
        self.require_slot_access(operation.name, span)?;
        let operands = &args[1..];
        self.with_call_place_types(expression, operands, |checker| {
            let owner_type = checker.synth_expr(owner)?.ty;
            let slot_type = checker
                .owned_slot_element(
                    &owner_type,
                    verum_common::well_known_types::WellKnownType::Map,
                    true,
                    owner.span,
                )
                .ok_or_else(|| crate::TypeError::OtherWithCodeSpanned {
                    code: "E0444".into(),
                    msg: format!(
                        "{} requires an exclusive reference to its declared Map storage",
                        operation.name
                    )
                    .into(),
                    span: owner.span,
                })?;
            let Some((_, [_, stored_value])) = checker.conversion_nominal_head(&slot_type) else {
                return Err(crate::TypeError::OtherWithCodeSpanned {
                    code: "E0444".into(),
                    msg: format!(
                        "{} requires a canonical Map<K, V> slot layout",
                        operation.name
                    )
                    .into(),
                    span: owner.span,
                });
            };
            let value_ty = stored_value.clone();
            checker.check_expr(index, &Type::Int)?;
            checker.check_expr(replacement, &value_ty)?;
            let value_ty = checker.unifier.try_apply(&value_ty, span)?;
            let owner_type = checker.unifier.try_apply(&owner_type, owner.span)?;
            let parameters = [owner_type, Type::Int, value_ty.clone()];
            checker.check_call_loans(operands, Some(&parameters), None)?;
            checker.consume_affine_call_args(operands, &parameters)?;
            if let Some(origins) = checker.slot_value_origins(owner, &value_ty, true) {
                checker.record_owned_value_origins(span, Some(origins), true);
            } else {
                checker.observe_call_result_origins(
                    span,
                    &value_ty,
                    operands,
                    Some(&parameters),
                    None,
                    None,
                    None,
                )?;
            }
            if !checker.retain_slot_payload(owner, replacement, &value_ty, span)? {
                checker.retain_possible_call_writes(
                    span,
                    operands,
                    Some(&parameters),
                    None,
                    None,
                    &Default::default(),
                )?;
            }
            Ok(value_ty)
        })
    }

    pub(super) fn check_map_control_clear(
        &mut self,
        operation: &'static verum_vbc::intrinsics::registry::Intrinsic,
        args: &[Expr],
        expression: &Expr,
    ) -> crate::Result<Type> {
        let span = expression.span;
        let [_, owner, index, next_hash] = args else {
            return Err(crate::TypeError::wrong_arg_count(
                operation.name.into(),
                3,
                args.len().saturating_sub(1),
                span,
            ));
        };
        self.require_slot_access(operation.name, span)?;
        self.with_call_place_types(expression, &args[1..], |checker| {
            let owner_type = checker.synth_expr(owner)?.ty;
            checker
                .owned_slot_element(&owner_type, verum_common::well_known_types::WellKnownType::Map, true, owner.span)
                .ok_or_else(|| crate::TypeError::OtherWithCodeSpanned {
                    code: "E0444".into(),
                    msg: format!("{} requires an exclusive reference to its declared Map storage", operation.name).into(),
                    span: owner.span,
                })?;
            checker.check_expr(index, &Type::Int)?;
            checker.check_expr(next_hash, &Type::Int)?;
            let parameters = [owner_type, Type::Int, Type::Int];
            checker.check_call_loans(&args[1..], Some(&parameters), None)?;
            Ok(Type::Unit)
        })
    }

    pub(super) fn check_map_probe_hash(
        &mut self,
        operation: &'static verum_vbc::intrinsics::registry::Intrinsic,
        args: &[Expr],
        expression: &Expr,
    ) -> crate::Result<Type> {
        let span = expression.span;
        let [_, owner, start_probed, target_hash] = args else {
            return Err(crate::TypeError::wrong_arg_count(
                operation.name.into(),
                3,
                args.len().saturating_sub(1),
                span,
            ));
        };
        self.with_call_place_types(expression, &args[1..], |checker| {
            let owner_type = checker.synth_expr(owner)?.ty;
            checker
                .owned_slot_element(&owner_type, verum_common::well_known_types::WellKnownType::Map, false, owner.span)
                .ok_or_else(|| crate::TypeError::OtherWithCodeSpanned {
                    code: "E0444".into(),
                    msg: format!("{} requires a reference to its declared Map storage", operation.name).into(),
                    span: owner.span,
                })?;
            checker.check_expr(start_probed, &Type::Int)?;
            checker.check_expr(target_hash, &Type::Int)?;
            let parameters = [owner_type, Type::Int, Type::Int];
            checker.check_call_loans(&args[1..], Some(&parameters), None)?;
            Ok(Type::Int)
        })
    }

    pub(super) fn check_map_probe_key(
        &mut self,
        operation: &'static verum_vbc::intrinsics::registry::Intrinsic,
        args: &[Expr],
        expression: &Expr,
    ) -> crate::Result<Type> {
        let span = expression.span;
        let [_, owner, start_probed, target_hash, key_ref] = args else {
            return Err(crate::TypeError::wrong_arg_count(
                operation.name.into(),
                4,
                args.len().saturating_sub(1),
                span,
            ));
        };
        self.with_call_place_types(expression, &args[1..], |checker| {
            let owner_type = checker.synth_expr(owner)?.ty;
            let slot_type = checker
                .owned_slot_element(
                    &owner_type,
                    verum_common::well_known_types::WellKnownType::Map,
                    false,
                    owner.span,
                )
                .ok_or_else(|| crate::TypeError::OtherWithCodeSpanned {
                    code: "E0444".into(),
                    msg: format!(
                        "{} requires a reference to its declared Map storage",
                        operation.name
                    )
                    .into(),
                    span: owner.span,
                })?;
            let Some((_, [stored_key, _])) = checker.conversion_nominal_head(&slot_type) else {
                return Err(crate::TypeError::OtherWithCodeSpanned {
                    code: "E0444".into(),
                    msg: format!(
                        "{} requires a canonical Map<K, V> slot layout",
                        operation.name
                    )
                    .into(),
                    span: owner.span,
                });
            };
            let key_ref_ty = Type::Reference {
                mutable: false,
                inner: Box::new(stored_key.clone()),
            };
            checker.check_expr(start_probed, &Type::Int)?;
            checker.check_expr(target_hash, &Type::Int)?;
            checker.check_expr(key_ref, &key_ref_ty)?;
            let owner_type = checker.unifier.try_apply(&owner_type, owner.span)?;
            let key_ref_ty = checker.unifier.try_apply(&key_ref_ty, key_ref.span)?;
            let parameters = [owner_type, Type::Int, Type::Int, key_ref_ty];
            checker.check_call_loans(&args[1..], Some(&parameters), None)?;
            Ok(Type::Int)
        })
    }

    pub(super) fn check_map_read_value(
        &mut self,
        operation: &'static verum_vbc::intrinsics::registry::Intrinsic,
        args: &[Expr],
        expression: &Expr,
    ) -> crate::Result<Type> {
        let span = expression.span;
        let [_, owner, index] = args else {
            return Err(crate::TypeError::wrong_arg_count(
                operation.name.into(),
                2,
                args.len().saturating_sub(1),
                span,
            ));
        };
        self.require_slot_access(operation.name, span)?;
        self.with_call_place_types(expression, &args[1..], |checker| {
            let owner_type = checker.synth_expr(owner)?.ty;
            let slot_type = checker
                .owned_slot_element(
                    &owner_type,
                    verum_common::well_known_types::WellKnownType::Map,
                    false,
                    owner.span,
                )
                .ok_or_else(|| crate::TypeError::OtherWithCodeSpanned {
                    code: "E0444".into(),
                    msg: format!(
                        "{} requires a reference to its declared Map storage",
                        operation.name
                    )
                    .into(),
                    span: owner.span,
                })?;
            let Some((_, [_, stored_value])) = checker.conversion_nominal_head(&slot_type) else {
                return Err(crate::TypeError::OtherWithCodeSpanned {
                    code: "E0444".into(),
                    msg: format!(
                        "{} requires a canonical Map<K, V> slot layout",
                        operation.name
                    )
                    .into(),
                    span: owner.span,
                });
            };
            let value_ty = stored_value.clone();
            checker.check_expr(index, &Type::Int)?;
            let value_ty = checker.unifier.try_apply(&value_ty, span)?;
            let owner_type = checker.unifier.try_apply(&owner_type, owner.span)?;
            let parameters = [owner_type, Type::Int];
            checker.check_call_loans(&args[1..], Some(&parameters), None)?;
            Ok(value_ty)
        })
    }

    pub(super) fn check_replace_intrinsic(
        &mut self,
        operation: &'static verum_vbc::intrinsics::registry::Intrinsic,
        args: &[Expr],
        expression: &Expr,
    ) -> crate::Result<Type> {
        let span = expression.span;
        let [_, slot, replacement] = args else {
            return Err(crate::TypeError::wrong_arg_count(
                operation.name.into(),
                2,
                args.len().saturating_sub(1),
                span,
            ));
        };
        let operands = &args[1..];
        self.with_call_place_types(expression, operands, |checker| {
            let slot_type = checker
                .with_call_argument_context(|checker| checker.synth_expr(slot))?
                .ty;
            let element = match checker.place_reference_head(&slot_type, slot.span)? {
                Type::Reference {
                    mutable: true,
                    inner,
                } => (*inner).clone(),
                _ => {
                    return Err(crate::TypeError::OtherWithCodeSpanned {
                        code: "E0444".into(),
                        msg: format!(
                            "{} requires an exclusive reference to its target slot",
                            operation.name
                        )
                        .into(),
                        span: slot.span,
                    });
                }
            };
            checker.with_call_argument_context(|checker| checker.check_expr(replacement, &element))?;
            let element = checker.unifier.try_apply(&element, span)?;
            let slot_type = checker.unifier.try_apply(&slot_type, slot.span)?;
            let parameters = [slot_type, element.clone()];
            checker.check_call_loans(operands, Some(&parameters), None)?;
            checker.consume_affine_call_args(operands, &parameters)?;
            if checker.is_reference_type(&element) {
                for arg in operands {
                    if let Some(local_var) = checker.get_checked_ref_to_local(arg) {
                        return Err(crate::TypeError::CheckedRefEscape {
                            var: local_var,
                            span: arg.span,
                        });
                    }
                }
            }
            let known = match checker.observe_value_exchange_for(
                span,
                0,
                Some(1),
                operands,
                &parameters,
                &element,
            )? {
                Some(accounted_for) => accounted_for,
                None => {
                    checker.observe_call_result_origins(
                        span,
                        &element,
                        operands,
                        Some(&parameters),
                        None,
                        None,
                        None,
                    )?;
                    false
                }
            };
            if !known {
                checker.retain_possible_call_writes(
                    span,
                    operands,
                    Some(&parameters),
                    None,
                    None,
                    &Default::default(),
                )?;
            }
            Ok(element)
        })
    }

    pub(super) fn check_slot_intrinsic(
        &mut self,
        operation: &'static verum_vbc::intrinsics::registry::Intrinsic,
        carrier: verum_common::well_known_types::WellKnownType,
        args: &[Expr],
        expression: &Expr,
    ) -> crate::Result<Type> {
        let span = expression.span;
        let [_, owner, index, value] = args else {
            return Err(crate::TypeError::wrong_arg_count(
                operation.name.into(),
                3,
                args.len().saturating_sub(1),
                span,
            ));
        };
        self.require_slot_access(operation.name, span)?;
        let operands = &args[1..];
        self.with_call_place_types(expression, operands, |checker| {
            let owner_type = checker.synth_expr(owner)?.ty;
            let element = checker
                .owned_slot_element(&owner_type, carrier, true, owner.span)
                .ok_or_else(|| crate::TypeError::OtherWithCodeSpanned {
                    code: "E0444".into(),
                    msg: format!(
                        "{} requires an exclusive reference to its declared {} storage",
                        operation.name,
                        carrier.as_str()
                    )
                    .into(),
                    span: owner.span,
                })?;
            checker.check_expr(index, &Type::Int)?;
            checker.check_expr(value, &element)?;
            let parameters = [owner_type, Type::Int, element];
            checker.check_call_loans(operands, Some(&parameters), None)?;
            checker.consume_affine_call_args(operands, &parameters)?;
            if !checker.retain_slot_payload(owner, value, &parameters[2], span)? {
                checker.retain_possible_call_writes(span, operands, Some(&parameters), None, None, &Default::default())?;
            }
            Ok(Type::Unit)
        })
    }

    pub(super) fn retain_known_slot_write(
        &mut self,
        span: verum_ast::Span,
        args: &[Expr],
        parameters: &[Type],
    ) -> crate::Result<bool> {
        let Some([owner, payload]) = self.direct_owned_slot_write(span, parameters) else {
            return Ok(false);
        };
        if args
            .iter()
            .any(|argument| self.deref_adjustments.contains_key(&argument.span))
        {
            return Ok(false);
        }
        let [Some(owner), Some(value)] = [args.get(owner), args.get(payload)] else {
            return Ok(false);
        };
        self.retain_slot_payload(owner, value, &parameters[payload], span)
    }

    /// Recognize a direct forwarding call to `list_storage_transfer(dst, dst_off, src, src_off, count)`
    /// and propagate ONLY the stored element origins from `src` into `dst` (never
    /// retaining a borrow of `src` itself and never downgrading `dst` to an
    /// unknown possible write).
    fn direct_owned_slot_transfer(
        &self,
        span: verum_ast::Span,
        parameters: &[Type],
    ) -> Option<([usize; 2], Type)> {
        if parameters.len() != 5 {
            return None;
        }
        let (operation, positions) = self.direct_slot_operation(span, parameters.len())?;
        let (carrier, StorageLayoutOp::TransferBetween) = operation.storage_layout_operation()?
        else {
            return None;
        };
        let [dst, dst_off, src, src_off, count] = positions.as_slice() else {
            return None;
        };
        if ![dst_off, src_off, count]
            .into_iter()
            .all(|i| parameters.get(*i).is_some_and(|ty| self.types_equivalent(ty, &Type::Int)))
        {
            return None;
        }
        let dst_elem = self.owned_slot_element(parameters.get(*dst)?, carrier, true, span)?;
        let src_elem = self.owned_slot_element(parameters.get(*src)?, carrier, false, span)?;
        self.types_equivalent(&dst_elem, &src_elem)
            .then_some(([*dst, *src], dst_elem))
    }

    pub(super) fn retain_known_slot_transfer(
        &mut self,
        span: verum_ast::Span,
        args: &[Expr],
        parameters: &[Type],
    ) -> crate::Result<bool> {
        let Some(([dst_idx, src_idx], element)) = self.direct_owned_slot_transfer(span, parameters)
        else {
            return Ok(false);
        };
        if args
            .iter()
            .any(|argument| self.deref_adjustments.contains_key(&argument.span))
        {
            return Ok(false);
        }
        let [Some(dst), Some(src)] = [args.get(dst_idx), args.get(src_idx)] else {
            return Ok(false);
        };
        self.retain_slot_transfer(dst, src, &element, span)
    }

    /// Transfer stored element loan origins from `src`'s backing slots into
    /// `dst`'s backing slots without retaining any borrow on the `src` container
    /// reference itself.
    pub(super) fn retain_slot_transfer(
        &mut self,
        dst: &Expr,
        src: &Expr,
        element: &Type,
        span: verum_ast::Span,
    ) -> crate::Result<bool> {
        let destination = if let Some(dest) = self
            .reference_result_origin(dst)
            .or_else(|| self.call_input_place(dst).map(|place| place.0))
        {
            dest
        } else if let Some((carrier, _)) = self.exclusive_interior_field(dst)? {
            carrier
        } else {
            return Ok(false);
        };
        let carries = self.carries_stored_loan(element);
        let (incoming, complete) = if carries {
            match self.slot_value_origins(src, element, false) {
                Some(origins) => (origins, true),
                None => (List::new(), false),
            }
        } else {
            (List::new(), true)
        };
        self.retain_addressed_store(
            Some(List::from_iter([destination.clone()])),
            Some(&destination),
            &incoming,
            complete,
            span,
        )?;
        Ok(true)
    }

    /// Report whether the chosen indexed storage operation accounted for its
    /// result. A removal always preserves the other elements' loans, even
    /// when a prior write prevents an exact bound on the removed value.
    pub(super) fn observe_indexed_list_transfer(
        &mut self,
        span: verum_ast::Span,
        receiver: &Expr,
        member: &verum_ast::Ident,
        args: &[Expr],
    ) -> crate::Result<Option<bool>> {
        use verum_vbc::intrinsics::registry::IndexedListOperation;
        let Some((operation, element)) = self.selected_indexed_list_operation(span, member, args.len()) else {
            return Ok(None);
        };
        let Some(Type::Function {
            params,
            return_type,
            ..
        }) = self.type_registry.lookup_call_target(span)
        else {
            return Ok(None);
        };
        if params.first() != Some(&Type::Int)
            || params.len() != args.len()
            || args
                .iter()
                .any(|arg| self.deref_adjustments.contains_key(&arg.span))
        {
            return Ok(None);
        }
        match operation {
            IndexedListOperation::Insert
                if self.types_equivalent(&element, &params[1])
                    && self.unifier.apply(return_type) == Type::Unit =>
            {
                Ok(self
                    .retain_slot_payload(receiver, &args[1], &element, span)?
                    .then_some(true))
            }
            IndexedListOperation::Remove if self.types_equivalent(&element, return_type) => {
                let origins = self.slot_value_origins(receiver, &element, true);
                let complete = origins.is_some();
                if complete {
                    self.record_owned_value_origins(span, origins, true);
                }
                Ok(Some(complete))
            }
            _ => Ok(None),
        }
    }

    /// A dynamically intercepted method is selected by its nominal runtime
    /// owner. A source extension, protocol member, or signature without the
    /// declared element operand cannot grant the same write contract.
    pub(super) fn retain_runtime_append(
        &mut self,
        span: verum_ast::Span,
        receiver: &Expr,
        method: &verum_ast::Ident,
        args: &[Expr],
    ) -> crate::Result<bool> {
        let [value] = args else { return Ok(false) };
        if self.deref_adjustments.contains_key(&value.span) {
            return Ok(false);
        }
        let Some(Type::Reference { mutable: true, inner: declared_receiver }) =
            self.type_registry.declared_receiver(span)
        else { return Ok(false) };
        let Some((owner, [element])) = self.conversion_nominal_head(declared_receiver) else { return Ok(false) };
        let Some(carrier) = self.declared_runtime_storage_carrier(&owner) else { return Ok(false) };
        if !verum_vbc::intrinsics::registry::appends_owned_element(carrier, method.as_str(), args.len()) {
            return Ok(false);
        }
        let Some((module, source)) = self.type_registry.callable_declaration(span) else { return Ok(false) };
        let Some((type_module, _)) = owner.rsplit_once('.') else { return Ok(false) };
        let Some(verum_ast::expr::ResolvedCallTarget::StaticCall {
            source_method: Some((selected_owner, selected_span)), ..
        }) = self.resolved_call_targets.get(&span) else { return Ok(false) };
        if selected_owner != module || *selected_span != source.span
            || module.as_str() != type_module || source.name.name != method.name
            || source.is_async || source.is_generator || source.is_meta
            || !source.attributes.is_empty() || source.std_attr.is_some() || source.throws_clause.is_some()
            || !source.requires.is_empty() || !source.ensures.is_empty() || !source.generics.is_empty()
            || !matches!(source.params.as_slice(), [first, second]
                if matches!(first.kind, verum_ast::FunctionParamKind::SelfRefMut)
                    && first.attributes.is_empty() && second.attributes.is_empty()
                    && matches!(second.kind, verum_ast::FunctionParamKind::Regular { default_value: None, .. }))
        {
            return Ok(false);
        }
        let Some(Type::Function { params, return_type, .. }) = self.type_registry.lookup_call_target(span) else { return Ok(false) };
        let [parameter] = params.as_slice() else { return Ok(false) };
        if !self.types_equivalent(element, parameter) || self.unifier.apply(return_type) != Type::Unit {
            return Ok(false);
        }
        let element = element.clone();
        self.retain_slot_payload(receiver, value, &element, span)
    }

    pub(super) fn retain_slot_payload(
        &mut self,
        owner: &Expr,
        value: &Expr,
        element: &Type,
        span: verum_ast::Span,
    ) -> crate::Result<bool> {
        if let Some(destination) = self
            .reference_result_origin(owner)
            .or_else(|| self.call_input_place(owner).map(|place| place.0))
        {
            return self.retain_slot_payload_at(destination, value, element, span);
        }

        let Some((carrier, _)) = self.exclusive_interior_field(owner)? else { return Ok(false) };
        self.retain_slot_payload_at(carrier, value, element, span)
    }

    /// An inline field reached through a proven interior borrow is bounded
    /// by the backing allocation. Its dynamic element has no exact identity.
    fn exclusive_interior_field(&mut self, owner: &Expr) -> crate::Result<Option<(RecordReceiver, Type)>> {
        let (root, fields) = field_root(owner);
        let Some(name) = lexical_place_root(root) else { return Ok(None) };
        let Some(scheme) = self.ctx.env.lookup(name) else { return Ok(None) };
        let head = self.place_reference_head(&scheme.ty, root.span)?;
        let Type::Reference { mutable: true, inner } = head else { return Ok(None) };
        if fields.is_empty() { return Ok(None); }
        let field = self.project_inline_fields(*inner, fields, &mut [], FieldProjection::Value);
        Ok(self.ctx.env.interior_borrow_storage(name).zip(field))
    }

    pub(super) fn retain_field_inputs(
        &mut self,
        owner: &Expr,
        args: &[Expr],
        params: &[Type],
        transfers: &[super::callable_properties::ReceiverFieldInput],
        span: verum_ast::Span,
    ) -> crate::Result<bool> {
        let Some(Type::Reference { mutable: true, inner }) = self.type_registry.declared_receiver(span) else {
            return Ok(false);
        };
        if args.len() != params.len() || args.iter().zip(params).any(|(arg, param)| {
            !matches!(param, Type::Reference { mutable: false, .. })
                || self.deref_adjustments.contains_key(&arg.span)
                || !self.type_registry.lookup_expr(arg.span)
                    .is_some_and(|ty| self.types_equivalent(ty, param))
        }) || transfers.iter().any(|transfer| {
            let Some(parameter) = params.get(transfer.input) else { return true };
            let Some(field) = self.lookup_field_type(inner, &transfer.field) else { return true };
            match &transfer.construction {
                None => !self.types_equivalent(parameter, &field),
                Some((payload, result)) => !self.types_equivalent(parameter, payload)
                    || !self.types_equivalent(&field, result),
            }
        }) {
            return Ok(false);
        }
        let Some(place) = self.reference_result_origin(owner)
            .or_else(|| self.call_input_place(owner).map(|p| p.0))
        else { return Ok(false) };
        for transfer in transfers {
            let mut slot = place.clone();
            slot.fields.push(transfer.field.clone());
            self.retain_slot_payload_at(slot, &args[transfer.input], &params[transfer.input], span)?;
        }
        Ok(true)
    }

    fn retain_slot_payload_at(
        &mut self, destination: RecordReceiver, value: &Expr, element: &Type, span: verum_ast::Span,
    ) -> crate::Result<bool> {
        // Appending has a proven write destination even when the incoming
        // value's loans are incomplete. The uncertainty belongs to that slot,
        // just as for a checked store. It cannot turn the argument into an
        // arbitrary callback that may rewrite the caller's other bindings.
        let carries = self.carries_stored_loan(element);
        let mut incoming = List::new();
        if carries { self.collect_evaluated_operand_origins(value, &mut incoming); }
        let complete = !carries || self.observed_known_owned_payload(value);
        self.retain_addressed_store(
            Some(List::from_iter([destination.clone()])), Some(&destination),
            &incoming, complete, span,
        )?;
        Ok(true)
    }

    pub(super) fn is_callable_value(&self, ty: &Type) -> bool {
        match ty {
            Type::Function { .. } => true,
            Type::Var(var) => self.unifier.rigid_fn_bound_ref(*var).is_some(),
            _ => false,
        }
    }

    /// The caller may lend a closure its mutable slot even when the slot's
    /// declared payload cannot store any loans. Check the original binding,
    /// since a later operand can shadow its name before call checking.
    /// A record may carry both a writable loan and a shared scalar input.
    /// The latter remains a source for every possible write, but its own
    /// referent cannot store any loan. A shadowed name is insufficient.
    fn shared_scalar_input(&mut self, origin: &RecordReceiver) -> bool {
        if !origin.fields.is_empty() || !self.ctx.env.is_incoming_referent(origin.binding) {
            return false;
        }
        let Some(name) = self.ctx.env.record_storage_name(origin.binding) else { return false };
        if self.ctx.env.record_source(&name, false).as_ref() != Some(origin) {
            return false;
        }
        self.ctx.env.lookup(&name).is_some_and(|scheme| {
            scheme.ty.reference_parts().is_some_and(|(inner, mutable, _)| {
                !mutable && self.forwarding_scalar(inner)
            })
        })
    }

    fn capture_slot_cannot_retain_loan(&mut self, origin: &RecordReceiver) -> bool {
        if !origin.fields.is_empty() { return false; }
        let Some(name) = self.ctx.env.record_storage_name(origin.binding) else { return false };
        self.ctx.env.binding_place_is_mutable(&name)
            && self.ctx.env.record_source(&name, false).as_ref() == Some(origin)
            && self.ctx.env.lookup(&name).is_some_and(|scheme| !self.carries_stored_loan(&scheme.ty))
    }

    pub(super) fn callable_has_readonly_captures(&mut self, value: &Expr) -> bool {
        let value = unparen(value);
        match &value.kind {
            ExprKind::Closure { move_: true, .. } => self.source_type_registration.callable_inputs
                .get(&value.span).and_then(Option::as_ref).is_some_and(|owners|
                    !owners.is_empty() && owners.iter().all(|ty| matches!(ty,
                        Type::Reference { mutable: false, inner } if !self.carries_stored_loan(inner)))),
            ExprKind::Path(path) => path.as_ident().is_some_and(|entry|
                !self.ctx.env.binding_place_is_mutable(&entry.name)
                    && self.ctx.env.lookup(&entry.name).is_some_and(|scheme| scheme.readonly_callback_captures)),
            _ => false,
        }
    }

    /// True when the callee type's declared computational contract excludes
    /// mutating caller or captured storage (e.g., `pure fn` with empty contexts).
    pub(super) fn callable_excludes_mutation(&self, ty: &Type) -> bool {
        let applied = self.unifier.apply(ty);
        let signature = match &applied {
            Type::Var(variable) => self.unifier.rigid_fn_bound_ref(*variable),
            other => Some(other),
        };
        matches!(
            signature,
            Some(Type::Function {
                contexts,
                property_requirement,
                ..
            }) if contexts.as_ref().is_none_or(|cs| cs.is_empty())
                && property_requirement.excludes_mutation()
        )
    }

    /// An unknown callee can store an incoming loan in each writable carrier.
    /// Retain that loan in the carrier's region before allowing later reads to
    /// reuse its payload facts. Scalar-only destinations cannot retain loans.
    pub(super) fn retain_possible_call_writes(
        &mut self,
        span: verum_ast::Span,
        args: &[Expr],
        params: Option<&[Type]>,
        callable: Option<&Expr>,
        receiver: Option<(&Expr, bool, Option<&Type>, Option<&[Text]>, bool)>,
        scoped: &verum_ast::source_signature::ScopedBorrowOperands,
    ) -> crate::Result<()> {
        let bounds = callable.zip(params).and_then(|(operation, parameters)|
            self.callback_shared_write_bounds(operation, args, parameters));
        let bounded = if receiver.is_none() {
            self.scoped_static_mutable_input(span, args, params.unwrap_or_default(), scoped)?
        } else {
            None
        };
        self.retain_input_writes(args, params, callable, receiver, bounded, bounds.as_deref().map(IndirectWriteBounds::Shared), scoped)
    }

    /// Consuming the inputs can mutate their shared backing, but a safe
    /// synchronous member with no context receives no other local capability.
    /// Keep all reachable writes and retain their observed incoming loan bounds.
    pub(super) fn retain_consumed_parameter_writes(
        &mut self, call: verum_ast::Span, receiver: &Expr, args: &[Expr], params: Option<&[Type]>,
    ) -> crate::Result<()> {
        // An open protocol selects a declaration without selecting a concrete body.
        // Bound members already require safe, non-variadic context-free inputs.
        let safe = self.type_registry.bound_member(call).is_some_and(|selected| {
            selected.kind == crate::core_metadata::ReceiverKind::SelfValue
                && self.protocol_checker.read().get_protocol_definition(&selected.protocol)
                    .and_then(|protocol| protocol.methods.get(&selected.name))
                    .is_some_and(|method| method.scope.as_ref().is_some_and(|scope| !scope.is_generator))
        }) || self.type_registry.callable_declaration(call).is_some_and(|(_, source)|
            !source.is_unsafe && !source.is_async && !source.is_generator && !source.is_meta
                && source.extern_abi.is_none() && !source.is_variadic && source.body.is_some()
                && source.contexts.is_empty());
        let bounds = self.evaluated_value_origins.get(&call)
            .filter(|value| safe && value.complete)
            .and_then(|value| value.origins.as_ref())
            .filter(|origins| origins.iter().all(|origin| self.ctx.env.is_incoming_referent(origin.binding)))
            .cloned();
        let scoped = self.selected_scoped_inputs(call)?;
        self.retain_input_writes(args, params, Some(receiver), None, None, bounds.as_deref().map(IndirectWriteBounds::Consumed), &scoped)
    }

    /// If a checked element transfer fails before installing the value, its
    /// destructor receives only that value and may write through its contents.
    pub(super) fn retain_element_cleanup_writes(&mut self, input: &Expr, element: &Type) -> crate::Result<()> {
        let bounds = self.owned_generic_bounds(input, element).filter(|origins|
            origins.iter().all(|origin| self.ctx.env.is_incoming_referent(origin.binding)));
        self.retain_input_writes(std::slice::from_ref(input), Some(std::slice::from_ref(element)),
            None, None, None, bounds.as_deref().map(IndirectWriteBounds::Shared), &Default::default())
    }

    /// Account for writes that a returned value's selected destructor may
    /// perform through any carried writable borrow when that returned value
    /// retires in the caller's scope (T4327).
    pub(super) fn retain_returned_cleanup_writes(
        &mut self,
        result_ty: &Type,
        args: &[Expr],
        params: Option<&[Type]>,
        borrowed_receiver: Option<(&Expr, bool, Option<&Type>)>,
        consumed_receiver: Option<(&Expr, Option<&Type>)>,
        precise_inputs_complete: bool,
        span: verum_ast::Span,
    ) -> crate::Result<()> {
        if !self.drop_may_write_loans(result_ty, span) {
            return Ok(());
        }
        if precise_inputs_complete {
            let mut targets = List::new();
            let mut incoming = List::new();
            let mut all_known = true;
            let mut inspect_operand = |checker: &mut Self,
                                       expr: &Expr,
                                       mode: Option<bool>,
                                       declared: Option<&Type>|
             -> crate::Result<()> {
                let observed = checker
                    .observed_operand_type(expr)
                    .or_else(|| checker.type_registry.lookup_expr(expr.span).cloned());
                let Some(actual) = observed.as_ref().or(declared) else {
                    all_known = false;
                    return Ok(());
                };
                let selected = declared.unwrap_or(actual);
                let head = checker.place_reference_head(selected, expr.span)?;
                let (effective_mode, payload) = match &head {
                    Type::Reference { mutable, inner }
                    | Type::CheckedReference { mutable, inner }
                    | Type::UnsafeReference { mutable, inner } => {
                        (mode.or(Some(*mutable)), inner.as_ref())
                    }
                    _ => (mode, &head),
                };
                if effective_mode.is_none() && !checker.carries_stored_loan(&head) {
                    return Ok(());
                }
                let mut origins = List::new();
                if effective_mode.is_some() && checker.reference_mode(actual, expr.span)?.is_none()
                {
                    if let Some((source, _)) =
                        checker.record_place_for_auto_borrow(expr, AutoBorrowRoot::IncludeExclusive)
                    {
                        origins.push(source);
                    } else if let Some(storage) = checker.interior_storage_of_place(expr) {
                        origins.push(storage);
                    } else {
                        all_known = false;
                        return Ok(());
                    }
                } else {
                    if !checker.operand_has_complete_payload(expr) {
                        all_known = false;
                    }
                    checker.collect_evaluated_operand_origins(expr, &mut origins);
                }
                let is_writable_dest = (effective_mode == Some(true)
                    && checker.carries_stored_loan(payload))
                    || (effective_mode.is_none() && checker.may_store_writable_reference(&head));
                if is_writable_dest {
                    if origins.is_empty() {
                        all_known = false;
                    }
                    for origin in &origins {
                        if effective_mode == Some(true)
                            || checker
                                .ctx
                                .env
                                .storage_binding_type(origin.binding)
                                .is_none_or(|t| checker.carries_stored_loan(&t))
                        {
                            if !targets.contains(origin) {
                                targets.push(origin.clone());
                            }
                        }
                    }
                }
                for origin in origins {
                    if !incoming.contains(&origin) {
                        incoming.push(origin);
                    }
                }
                Ok(())
            };
            if let Some((recv_expr, mutable, recv_ty)) = borrowed_receiver {
                inspect_operand(self, recv_expr, Some(mutable), recv_ty)?;
            } else if let Some((recv_expr, recv_ty)) = consumed_receiver {
                inspect_operand(self, recv_expr, None, recv_ty)?;
            }
            for (idx, arg) in args.iter().enumerate() {
                let param = params.and_then(|ps| ps.get(idx));
                inspect_operand(self, arg, None, param)?;
            }
            if all_known {
                for target in &targets {
                    let loans: List<RecordReceiver> = incoming
                        .iter()
                        .filter(|origin| *origin != target)
                        .cloned()
                        .collect();
                    self.retain_addressed_store(
                        Some(List::from_single(target.clone())),
                        None,
                        &loans,
                        true,
                        span,
                    )?;
                }
                return Ok(());
            }
        }
        if let Some((recv_expr, recv_ty)) = consumed_receiver {
            let mut all_args = Vec::with_capacity(args.len() + 1);
            all_args.push(recv_expr.clone());
            all_args.extend(args.iter().cloned());
            let all_params = params.and_then(|ps| {
                let mut combined = Vec::with_capacity(ps.len() + 1);
                combined.push(recv_ty?.clone());
                combined.extend(ps.iter().cloned());
                Some(combined)
            });
            return self.retain_input_writes(
                &all_args,
                all_params.as_deref(),
                None,
                None,
                None,
                None,
                &Default::default(),
            );
        }
        let receiver_writes =
            borrowed_receiver.map(|(expr, mutable, ty)| (expr, mutable, ty, None, false));
        self.retain_input_writes(
            args,
            params,
            None,
            receiver_writes,
            None,
            None,
            &Default::default(),
        )
    }

    fn retain_input_writes(
        &mut self, args: &[Expr], params: Option<&[Type]>, callable: Option<&Expr>,
        receiver: Option<(&Expr, bool, Option<&Type>, Option<&[Text]>, bool)>,
        bounded_parameter: Option<usize>, bounds: Option<IndirectWriteBounds<'_>>,
        scoped: &verum_ast::source_signature::ScopedBorrowOperands,
    ) -> crate::Result<()> {
        let shared_bounds = bounds.map(IndirectWriteBounds::origins);
        let mut sources = List::new();
        let mut destinations = List::new();
        let mut unknown_write = None;
        let mut unknown_raw_write = None;
        let mut unknown_write_can_alias_local = false;
        let mut missing_scoped_source = None;
        let bounded_call = bounded_parameter.is_some() || receiver.is_some_and(|(_, _, _, _, bounded)| bounded);
        let pure_callee = callable.is_some_and(|callee| {
            self.observed_operand_type(callee)
                .or_else(|| self.type_registry.lookup_expr(callee.span).cloned())
                .is_some_and(|ty| self.callable_excludes_mutation(&ty))
        });
        let mut bounded_place = None;
        for (argument, receiver_mode, declared, is_callee, fields, scoped_input, bounded_input) in receiver.into_iter()
            .map(|(value, mode, ty, fields, bounded)| (value, Some(mode), ty, false, fields, scoped.receiver, bounded))
            .chain(callable.into_iter().map(|value| (value, None, None, true, None, false, false)))
            .chain(args.iter().enumerate().map(|(index, value)|
                (value, None, params.and_then(|params| params.get(index)), false, None,
                 scoped.arguments.contains(&index), bounded_parameter == Some(index))))
        {
            let observed = self.observed_operand_type(argument)
                .or_else(|| self.type_registry.lookup_expr(argument.span).cloned());
            let Some(actual) = observed.as_ref().or(declared) else {
                if receiver_mode == Some(true) {
                    return Err(crate::TypeError::UnknownRecordOrigin { span: argument.span });
                }
                continue;
            };
            let selected = declared.unwrap_or(actual);
            let head = self.place_reference_head(selected, argument.span)?;
            if let Type::Pointer { mutable: true, inner: element }
                | Type::VolatilePointer { mutable: true, inner: element } = &head
            {
                let targets = self.observed_raw_address(argument);
                if !self.refinement_evidence.is_empty() {
                    self.refinement_evidence.invalidate_write(targets.as_deref().unwrap_or(&[]));
                }
                let carries = self.carries_stored_loan(element);
                if let Some(targets) = targets {
                    let retains_shared = carries && self.may_retain_shared_loan(element);
                    for target in targets {
                        if !sources.contains(&(target.clone(), true)) { sources.push((target.clone(), true)); }
                        if carries { destinations.push((target, argument.span, retains_shared, false)); }
                    }
                } else if carries {
                    unknown_raw_write = Some(argument.span);
                }
                continue;
            }
            let (mode, payload) = match &head {
                Type::Reference { mutable, inner }
                | Type::CheckedReference { mutable, inner }
                | Type::UnsafeReference { mutable, inner } => {
                    // A selected &self method reborrows an exclusive receiver
                    // as shared. The actual variable's stronger permission is
                    // not permission exercised by this invocation.
                    (receiver_mode.or(Some(*mutable)), inner.as_ref())
                }
                _ => (receiver_mode, &head),
            };
            if mode.is_none() && !self.carries_stored_loan(&head) { continue; }
            let mut origins = List::new();
            if mode.is_some() && self.reference_mode(actual, argument.span)?.is_none() {
                if let Some((source, _)) = self.record_place_for_auto_borrow(argument, AutoBorrowRoot::IncludeExclusive) {
                    origins.push(source);
                } else if let Some(storage) = self.interior_storage_of_place(argument) {
                    origins.push(storage);
                } else if let Some(candidates) = self.computed_field_borrow_origins(argument) {
                    origins = candidates;
                } else {
                    self.collect_evaluated_operand_origins(argument, &mut origins);
                }
            } else {
                self.collect_evaluated_operand_origins(argument, &mut origins);
                if mode.is_none() && self.reference_mode(actual, argument.span)?.is_some() {
                    if let Some((_, payloads)) = self.projected_origins_for_type(
                        actual.clone(), origins.clone(), argument.span,
                    ) {
                        origins = payloads;
                    }
                }
            }
            // Classify the permission once per operand, not once per origin
            // pair. A shared reborrow never grants exclusive retention.
            let writable_source = mode.unwrap_or_else(|| self.may_store_writable_reference(&head));
            // The reference to the input cannot escape a scoped call. A value
            // copied from the referent can carry other, independently borrowed
            // storage. Keep those lifetime bounds in every writable destination.
            let payload_origins;
            let retained = if scoped_input {
                if origins.is_empty() && self.carries_stored_loan(payload) {
                    if missing_scoped_source.is_none() {
                        missing_scoped_source = Some(argument.span);
                    }
                    payload_origins = List::new();
                } else {
                    payload_origins = self.scoped_argument_loans(&origins, payload, argument.span)?;
                }
                &payload_origins
            } else {
                &origins
            };
            let writable = writable_source || (scoped_input && !retained.is_empty() && self.may_store_writable_reference(payload));
            // Calling an owned function reads its handle. Its local slot bounds a
            // lending result but is not an ordinary input that the call may store.
            // Keep every other observed loan, including captures of the function.
            let called_slot = if is_callee && mode.is_none()
                && let ExprKind::Path(path) = &unparen(argument).kind
                && let Some(name) = path.as_ident()
            {
                self.ctx.env.record_source(&name.name, false)
                    .filter(|slot| self.ctx.env.is_copied_callable_slot(slot.binding))
            } else {
                None
            };
            for origin in retained {
                if called_slot.as_ref() == Some(origin) { continue; }
                let source = (origin.clone(), writable);
                if !sources.contains(&source) { sources.push(source); }
            }
            // Coercing &mut T to &mut dyn Protocol changes dispatch, while the
            // borrow still addresses T. Inspect that concrete storage when
            // deciding which other arguments the call could retain in it.
            let concrete = if matches!(payload, Type::DynProtocol { .. })
                && !self.deref_adjustments.contains_key(&argument.span)
            {
                match &unparen(argument).kind {
                    ExprKind::Unary { op: UnOp::RefMut | UnOp::RefCheckedMut | UnOp::RefUnsafeMut, expr } =>
                        self.call_input_place(expr).map(|(_, ty)| ty),
                    _ => self.call_input_place(argument).and_then(|(_, ty)| {
                        let head = self.place_reference_head(&ty, argument.span).ok()?;
                        let (referent, true, _) = head.reference_parts()? else { return None };
                        Some(referent.clone())
                    }),
                }
            } else { None };
            let storage = concrete.as_ref().unwrap_or(payload);
            let writes_payload = mode == Some(true) && self.carries_stored_loan(storage);
            let writes_through_value = mode.is_none() && writable_source
                && !pure_callee
                && !self.callable_has_closed_environment(argument)
                && !self.callable_has_readonly_captures(argument)
                && !(is_callee && self.callable_excludes_mutation(&head));
            if is_callee && writes_through_value {
                // A copied callable's slot limits the lifetime of its lending
                // result. Its hidden environment can still mutate caller storage.
                let count = origins.len();
                origins.retain(|origin| !origin.fields.is_empty()
                    || !self.ctx.env.is_copied_callable_slot(origin.binding));
                if origins.len() != count {
                    unknown_write = Some(argument.span);
                    unknown_write_can_alias_local = true;
                    self.refinement_evidence.invalidate_write(&[]);
                }
            }
            // Even a scalar referent can change value, although it cannot
            // retain a loan. An opaque closure may mutate captured storage.
            if (mode == Some(true) || writes_through_value) && !self.refinement_evidence.is_empty() {
                if fields.is_some() {
                    self.invalidate_input_referent_refinements(std::iter::once(argument));
                } else if origins.iter().any(|source| self.ctx.env.record_storage_name(source.binding).is_none()) {
                    self.refinement_evidence.invalidate_write(&[]);
                } else {
                    self.refinement_evidence.invalidate_write(&origins);
                }
            }
            if writes_payload || writes_through_value {
                if fields.is_some_and(|fields| fields.is_empty()) { continue; }
                // A known destination needs one bounded layout traversal.
                // An opaque captured destination remains conservative.
                let retains_shared = !writes_payload || self.may_retain_shared_loan(storage);
                if origins.is_empty() {
                    unknown_write = Some(argument.span);
                    // An owned generic input can mutate caller storage. With an
                    // empty observed bound it cannot reach an inline local being
                    // initialized in this activation.
                    let independent = bounded_call && mode.is_none() && !is_callee
                        && self.owned_generic_bounds(argument, &head).is_some_and(|loans| loans.is_empty());
                    unknown_write_can_alias_local |= !independent;
                    // The argument's own opaque payload was actually passed.
                    // It may share writable backing storage after ordinary
                    // value-copy. A callable's environment is separate from
                    // the slot holding the callable value, though: invoking or
                    // passing it does not rewrite that producer binding.
                    if !is_callee && !self.is_callable_value(payload) && !self.is_callable_value(actual)
                        && let Some((source, _)) = self.call_input_place(argument)
                    {
                        if let Some(bounds) = shared_bounds && mode.is_none()
                            && self.rigid_owned_input(&head)
                            && self.ctx.env.storage_has_payload_origins(source.binding)
                        {
                            // A write through the owned input can add only the
                            // observed incoming loans to its shared backing.
                            self.ctx.env.insert_owned_slot_origins(&source, bounds);
                        } else {
                            self.ctx.env.invalidate_payload_origins(&source, &[], argument.span);
                        }
                    }
                }
                // Only a typed, inline place proves that sibling fields do not
                // overlap this write. Dynamic indexing, raw pointers and unknown
                // captured or reachable storage keep their enclosing write set.
                let inline = if writes_payload {
                    let value = match &unparen(argument).kind {
                        ExprKind::Unary { op: UnOp::RefMut | UnOp::RefCheckedMut, expr } => expr,
                        _ => argument,
                    };
                    let value = unparen(value);
                    self.call_input_place(value).map(|(place, _)| place).or_else(|| {
                        let ExprKind::MethodCall { receiver, .. } = &value.kind else {
                            return None;
                        };
                        self.forwarded_receiver_place(value.span, receiver)
                    })
                } else { None };
                if bounded_input && mode == Some(true)
                    && let [origin] = origins.as_slice()
                    && (inline.as_ref() == Some(origin)
                        || inline.is_none() && self.bounded_heap_owner(argument).as_ref() == Some(origin))
                    && self.ctx.env.storage_has_payload_origins(origin.binding)
                    && self.ctx.env.unverified_payload_write(origin).is_none()
                {
                    bounded_place = Some((origin.clone(), inline.is_none()));
                }
                // A capture remains a source of loans and mutation still
                // invalidates refinements above. Only its ability to retain
                // another argument is constrained by its own storage type.
                let direct_closure = writes_through_value
                    && matches!(&unparen(argument).kind, ExprKind::Closure { async_: false, contexts, .. } if contexts.is_empty());
                for origin in origins {
                    if direct_closure && self.capture_slot_cannot_retain_loan(&origin) { continue; }
                    if writes_through_value && self.shared_scalar_input(&origin) { continue; }
                    let exact = inline.as_ref() == Some(&origin);
                    if exact && let Some(fields) = fields {
                        for field in fields {
                            let mut target = origin.clone();
                            target.fields.push(field.clone());
                            destinations.push((target, argument.span, retains_shared, true));
                        }
                    } else {
                        destinations.push((origin, argument.span, retains_shared, exact));
                    }
                }
            }
        }
        if let Some(span) = missing_scoped_source
            && (!destinations.is_empty() || unknown_write.is_some() || unknown_raw_write.is_some())
        {
            return Err(crate::TypeError::UnknownRecordOrigin { span });
        }
        if let Some(span) = unknown_write {
            if bounds.is_none()
                && let Some(var) = sources.iter().find_map(|(source, _)| self.ctx.env.scoped_input_address(source.binding))
            {
                return Err(crate::TypeError::DanglingReference { var: var.clone(), ref_span: span, drop_span: None });
            }
            self.ctx.env.invalidate_unknown_referent_write(span, bounds);
        }
        if let Some(span) = unknown_raw_write {
            for (origin, _) in &sources {
                if let Some(var) = self.ctx.env.dropping_loan_storage(origin.binding, true, self.closure_return_depth()) {
                    return Err(crate::TypeError::DanglingReference { var, ref_span: span, drop_span: None });
                }
            }
            self.ctx.env.invalidate_unknown_raw_write(span);
        }
        // Even when only particular fields are written, the method can copy a
        // loan from a sibling. Preserve the whole receiver's old payload once.
        let bounded_place = bounded_place.filter(|(owner, allocation)| {
            (unknown_write.is_none() || !unknown_write_can_alias_local && !self.ctx.env.is_incoming_referent(owner.binding))
                && unknown_raw_write.is_none()
                && destinations.iter().any(|(target, _, _, exact)|
                    *allocation && target == owner
                        || *exact && target.binding == owner.binding && target.fields.starts_with(&owner.fields))
                && self.ctx.env.preserve_scoped_receiver_bounds(owner)
        });
        let mut pending_updates = List::new();
        for (destination, span, retains_shared, inline) in destinations {
            let bounded = bounded_place.as_ref().is_some_and(|(place, allocation)|
                *allocation && place == &destination
                    || inline && place.binding == destination.binding && destination.fields.starts_with(&place.fields));
            let incoming: List<_> = sources.iter()
                .filter(|(source, writable)| (source.binding != destination.binding
                    || self.ctx.env.scoped_input_address(source.binding).is_some())
                    && (*writable || retains_shared))
                .map(|(source, _)| source.clone()).collect();
            if !incoming.is_empty() {
                self.check_input_storage_retention(&incoming, &destination, span)?;
                let region = self.ctx.env.storage_loan_region(destination.binding)
                    .ok_or(crate::TypeError::UnknownRecordOrigin { span })?;
                self.retain_origins_in_region(&incoming, region, span)?;
            }
            pending_updates.push((destination, span, inline, bounded, incoming));
        }
        for (destination, span, inline, bounded, incoming) in pending_updates {
            let fields = if inline { destination.fields.as_slice() } else { &[] };
            if !bounded { self.ctx.env.invalidate_payload_origins(&destination, fields, span); }
            if bounded && !incoming.is_empty() {
                self.ctx.env.insert_owned_slot_origins(&destination, &incoming);
            }
        }
        Ok(())
    }

    fn argument_reference_mutability(&mut self, expr: &Expr) -> Option<bool> {
        match &unparen(expr).kind {
            ExprKind::Unary {
                op: UnOp::Ref | UnOp::RefChecked | UnOp::RefUnsafe,
                ..
            } => Some(false),
            ExprKind::Unary {
                op: UnOp::RefMut | UnOp::RefCheckedMut | UnOp::RefUnsafeMut,
                ..
            } => Some(true),
            ExprKind::Path(path) => {
                reference_mutability(&self.ctx.env.lookup(&path.as_ident()?.name)?.ty)
            }
            ExprKind::NamedArg { value, .. } => self.argument_reference_mutability(value),
            ExprKind::Call { func, args, .. } => {
                let ExprKind::Path(path) = &unparen(func).kind else {
                    return None;
                };
                let scheme = self.callee_scheme_with_mount_authority(&self.path_to_string(path))?;
                let Type::Function { return_type, .. } = &scheme.ty else {
                    return None;
                };
                reference_mutability(return_type).or_else(|| {
                    self.argument_reference_mutability(args.get(scheme.returned_value.as_ref()?.forwarded_parameter()?)?)
                })
            }
            _ => None,
        }
    }

    pub(super) fn borrowed_record_place(&mut self, expr: &Expr) -> Option<(RecordReceiver, Type)> {
        self.record_place_for_auto_borrow(expr, AutoBorrowRoot::SharedOnly)
    }

    pub(super) fn call_input_place(&mut self, expr: &Expr) -> Option<(RecordReceiver, Type)> {
        self.record_place_for_auto_borrow(expr, AutoBorrowRoot::IncludeExclusive)
    }

    fn interior_storage_of_reference(&mut self, value: &Expr) -> Option<RecordReceiver> {
        let value = unparen(value);
        match &value.kind {
            ExprKind::Unary { op: UnOp::Ref | UnOp::RefChecked, expr } => self.interior_storage_of_place(expr),
            ExprKind::Path(_) => self.ctx.env.interior_borrow_storage(lexical_place_root(value)?),
            ExprKind::Unary { op: UnOp::Deref, expr } => {
                let call = unparen(expr);
                let ExprKind::MethodCall { receiver, args, .. } = &call.kind else { return None; };
                if !args.is_empty() || self.deref_adjustments.contains_key(&receiver.span)
                    || self.type_registry.explicit_input_target(call.span).is_some()
                {
                    return None;
                }
                self.shared_reference_slot(call.span, receiver)
            }
            _ => None,
        }
    }

    fn interior_storage_origins_of_reference(&mut self, value: &Expr) -> Option<List<RecordReceiver>> {
        let value = unparen(value);
        match &value.kind {
            ExprKind::Unary { op: UnOp::Ref | UnOp::RefChecked, expr } => {
                self.interior_storage_origins_of_place(expr)
            }
            _ => self.interior_storage_of_reference(value).map(List::from_single),
        }
    }

    /// Follow a built-in element borrow and its inline fields, including through
    /// a local shared slice binding (`let handles = self.handles.as_slice();
    /// &handles[i].state`). Loading a stored reference changes referent and
    /// needs separate payload evidence.
    fn interior_storage_origins_of_place(&mut self, place: &Expr) -> Option<List<RecordReceiver>> {
        let (root, fields) = field_root(place);
        let (storages, element) = match &root.kind {
            ExprKind::Index { expr: owner, index } if !matches!(unparen(index).kind, ExprKind::Range { .. }) => {
                let (mut storages, ty) = if let Some((storage, ty)) = self.call_input_place(owner) {
                    (List::from_single(storage), ty)
                } else {
                    let name = lexical_place_root(unparen(owner))?;
                    let ty = self.ctx.env.lookup(name)?.ty.clone();
                    let head = self.place_reference_head(&ty, owner.span).ok()?;
                    let Type::Reference { mutable: false, .. } = head else { return None };
                    let origins = if let Some(storage) = self.ctx.env.interior_borrow_storage(name) {
                        List::from_single(storage)
                    } else if self.ctx.env.binding_has_payload_origins(name) {
                        let candidates = self.ctx.env.reference_candidates(name);
                        if candidates.is_empty() { return None; }
                        candidates
                    } else {
                        return None;
                    };
                    (origins, ty)
                };
                let head = self.place_reference_head(&ty, owner.span).ok()?;
                let container = head.reference_parts().map_or(&head, |(inner, _, _)| inner);
                // The retained loan must cover the same place as the
                // acquisition. A dynamic key still borrows the container.
                if let Some(index) = self.type_registry.array_element(root.span) {
                    let key: verum_common::Text = format!("[{index}]").into();
                    for storage in &mut storages {
                        storage.fields.push(key.clone());
                    }
                }
                (storages, self.inline_sequence_element(container)?)
            }
            ExprKind::Path(_) if !fields.is_empty() => {
                let name = lexical_place_root(root)?;
                let storage = self.ctx.env.interior_borrow_storage(name)?;
                let head = self.place_reference_head(&self.ctx.env.lookup(name)?.ty, root.span).ok()?;
                let (element, _, _) = head.reference_parts()?;
                (List::from_single(storage), element.clone())
            }
            _ => return None,
        };
        if self.reference_mode(&element, root.span).ok()?.is_some() { return None; }
        self.project_inline_fields(element, fields, &mut [], FieldProjection::Value)?;
        Some(storages)
    }

    /// Follow a built-in element borrow and its inline fields. Loading a
    /// stored reference changes referent and needs separate payload evidence.
    fn interior_storage_of_place(&mut self, place: &Expr) -> Option<RecordReceiver> {
        let mut origins = self.interior_storage_origins_of_place(place)?;
        (origins.len() == 1).then(|| origins.pop()).flatten()
    }

    fn inline_sequence_element(&self, storage: &Type) -> Option<Type> {
        storage.sequence_domain().map(|(element, _)| element.clone())
            .or_else(|| self.declared_list_element(storage))
    }

    /// A call borrowing an indexed element can return a reference into its
    /// container. The container is a lifetime bound even when the selected
    /// index is dynamic; it does not identify an exact field for a later write.
    fn borrowed_call_input_origins(&mut self, expr: &Expr, access: AutoBorrowRoot) -> Option<List<RecordReceiver>> {
        self.record_place_for_auto_borrow(expr, access).map(|(place, _)| List::from_single(place))
            .or_else(|| self.observed_indexed_owners(expr))
            .or_else(|| self.indexed_container_origins(expr))
            .or_else(|| self.borrowed_value_temporary(expr).map(List::from_single))
    }

    pub(super) fn borrowed_value_temporary(&mut self, expr: &Expr) -> Option<RecordReceiver> {
        let (root, _) = field_root(expr);
        // A path, indexed place or explicit dereference has its own address.
        // Borrowing a computed value instead needs storage until this expression ends.
        if matches!(root.kind, ExprKind::Path(_) | ExprKind::Index { .. }
            | ExprKind::Unary { op: UnOp::Deref, .. }) { return None; }
        let actual = self.observed_operand_type(root)
            .or_else(|| self.type_registry.lookup_expr(root.span).cloned())?;
        if self.reference_mode(&actual, root.span).ok()?.is_some() { return None; }
        let observed = self.evaluated_value_origins.get(&unparen(expr).span);
        let payload = if let Some(origins) = observed.and_then(|value| value.origins.as_ref()) {
            Some(ReferenceOrigin::Candidates(origins.clone().into_boxed_slice()))
        } else if !self.carries_stored_loan(&actual) {
            Some(ReferenceOrigin::OwnedPayload(Box::new([])))
        } else {
            None
        };
        self.ctx.env.borrowed_temporary(self.borrow_tracker.scope_depth() + 1, payload)
    }

    /// Indexing through a stored slice takes an address in its backing
    /// allocation. Borrowing the descriptor field itself still refers to
    /// the record. The index must leave the observed descriptor intact.
    fn stored_slice_borrow_origins(&mut self, place: &Expr) -> Option<List<RecordReceiver>> {
        let (indexed, fields) = field_root(place);
        let ExprKind::Index { expr: owner, index } = &indexed.kind else { return None; };
        let simple = |value: &Expr| match &unparen(value).kind {
            ExprKind::Literal(_) => true,
            ExprKind::Path(path) => path.as_ident().is_some(),
            _ => false,
        };
        match &unparen(index).kind {
            ExprKind::Range { start, end, .. } if fields.is_empty() && start.as_deref().is_none_or(simple)
                && end.as_deref().is_none_or(simple) => (),
            _ if simple(index) => (),
            _ => return None,
        }
        let ExprKind::Field { expr: record, field } = &unparen(owner).kind else { return None; };
        let (_, record_ty) = self.call_input_place(record)?;
        let declared = self.lookup_field_type(&self.record_conversion_head(&record_ty), &field.name)?;
        let ty = self.place_reference_head(&declared, field.span).ok()?;
        let referent = match ty {
            Type::Reference { inner, .. } | Type::CheckedReference { inner, .. } => inner,
            _ => return None,
        };
        let (element, _) = referent.sequence_domain()?;
        if !fields.is_empty() && self.reference_mode(element, field.span).ok()?.is_some() { return None; }
        self.project_inline_fields(element.clone(), fields, &mut [], FieldProjection::Value)?;
        if !self.complete_slot_value_origins(owner) { return None; }
        match self.projected_value_origins(owner) {
            ProjectionOrigins::Known(origins) => Some(origins),
            ProjectionOrigins::Unknown | ProjectionOrigins::Invalidated => None,
        }
    }

    pub(super) fn indexed_container_origins(&mut self, expr: &Expr) -> Option<List<RecordReceiver>> {
        if let Some(origins) = self.stored_slice_borrow_origins(expr) { return Some(origins); }
        let (indexed, fields) = field_root(expr);
        let ExprKind::Index { expr: owner, index } = &indexed.kind else { return None };
        if matches!(unparen(index).kind, ExprKind::Range { .. }) { return None; }
        let place = self.call_input_place(owner);
        let ty = place.as_ref().map(|(_, ty)| ty.clone())
            .or_else(|| self.type_registry.lookup_expr(owner.span).cloned())?;
        let head = self.place_reference_head(&ty, owner.span).ok()?;
        let storage = head.reference_parts().map_or(&head, |(inner, _, _)| inner);
        let element = self.inline_sequence_element(storage)?;
        self.project_inline_fields(element, fields, &mut [], FieldProjection::Value)?;
        if let Some((place, _)) = place { return Some(List::from_single(place)); }
        if head.reference_parts().is_some() {
            let origins = self.aggregate_origins(owner, &ty);
            if !origins.is_empty() { return Some(origins); }
        } else if let Some(origins) = self.observed_indexed_owners(owner) {
            return Some(origins);
        }
        // An owned computed container is live while its element is inspected.
        // No caller storage can extend the lifetime of that temporary.
        self.ctx.env.borrowed_temporary(self.borrow_tracker.scope_depth() + 1, None).map(List::from_single)
    }

    fn check_temporary_binding(&mut self, sources: &[RecordReceiver], span: verum_ast::Span) -> crate::Result<()> {
        let region = self.borrow_tracker.scope_depth();
        for source in sources {
            if self.ctx.env.storage_loan_region(source.binding).is_some_and(|origin| origin > region)
                && self.ctx.env.is_expression_temporary(source.binding, false)
            {
                return Err(crate::TypeError::DanglingReference { var: "<temporary value>".into(), ref_span: span, drop_span: None });
            }
        }
        Ok(())
    }

    pub(super) fn check_temporary_result(&mut self, expr: &Expr, ty: &Type) -> crate::Result<()> {
        if self.ctx.env.has_expression_temporaries()
            && let Some(temporary) = self.aggregate_origins(expr, ty).into_iter()
                .find(|source| self.ctx.env.is_expression_temporary(source.binding, true))
        {
            return Err(crate::TypeError::DanglingReference {
                var: "<temporary value>".into(), ref_span: self.escaping_operand_span(expr, &temporary), drop_span: None,
            });
        }
        Ok(())
    }

    /// A computed reference can designate several callers' places. A write
    /// through an inline field can reach any of them. Keep each candidate
    /// without promoting the set to a unique storage identity.
    fn computed_field_borrow_origins(&mut self, place: &Expr) -> Option<List<RecordReceiver>> {
        let (root, fields) = field_root(place);
        if fields.is_empty() { return None; }
        let actual = self.observed_operand_type(root)
            .or_else(|| self.type_registry.lookup_expr(root.span).cloned())?;
        let ty = match self.place_reference_head(&actual, root.span).ok()? {
            Type::Reference { inner, .. } | Type::CheckedReference { inner, .. }
            | Type::UnsafeReference { inner, .. } => *inner,
            _ => return None,
        };
        if self.reference_mode(&ty, root.span).ok()?.is_some() { return None; }
        let mut origins = self.evaluated_result_origins(root)?.clone();
        self.project_inline_fields(ty, fields, &mut origins, FieldProjection::Value)?;
        Some(origins)
    }

    /// An implicit borrow of an inline field names its original storage even
    /// when the root is an exclusive reference. This is location evidence,
    /// not write permission; the caller still checks the selected receiver.
    /// Reference-valued fields and computed roots need their own derivation.
    fn record_place_for_auto_borrow(
        &mut self,
        expr: &Expr,
        access: AutoBorrowRoot,
    ) -> Option<(RecordReceiver, Type)> {
        let (root, fields) = field_root(expr);
        let name = lexical_place_root(root)?;
        let ty = self.ctx.env.lookup(name)?.ty.clone();
        let head = self.place_reference_head(&ty, root.span).ok()?;
        if head.reference_parts().is_some()
            && (access == AutoBorrowRoot::OwnedOnly
                || access == AutoBorrowRoot::SharedOnly && name == "self")
        {
            return None;
        }
        let reference = match &head {
            Type::Reference { mutable: false, .. } => true,
            Type::Reference { mutable: true, inner }
            | Type::CheckedReference { mutable: true, inner }
            | Type::UnsafeReference { mutable: true, inner }
                if access == AutoBorrowRoot::IncludeExclusive =>
            {
                // The reference slot is not the storage behind another
                // reference. Do not invent the second indirection's identity.
                if self.reference_mode(inner, root.span).ok()?.is_some() {
                    return None;
                }
                true
            }
            Type::Reference { .. }
            | Type::CheckedReference { .. }
            | Type::UnsafeReference { .. } => return None,
            _ => false,
        };
        let mut owner = self.ctx.env.record_source(name, reference)?;
        let ty = self.project_inline_fields(ty, fields, std::slice::from_mut(&mut owner), FieldProjection::Value)?;
        Some((owner, ty))
    }

    fn project_inline_fields(
        &self,
        mut ty: Type,
        fields: List<InlineField<'_>>,
        origins: &mut [RecordReceiver],
        projection: FieldProjection,
    ) -> Option<Type> {
        let mut fields = fields.into_iter().rev().peekable();
        while let Some(field) = fields.next() {
            let head = self.record_conversion_head(&ty);
            let (name, span) = match field {
                InlineField::Named(field) => {
                    ty = self.lookup_field_type(&head, &field.name)?;
                    (field.name.clone(), field.span)
                }
                InlineField::Tuple(index, span) => {
                    let Type::Tuple(slots) = head else { return None };
                    ty = slots.get(index as usize)?.clone();
                    (verum_common::Text::from(index.to_string()), span)
                }
            };
            // A final reference field is an inline slot when replacing it. Projecting
            // into its referent would require separate evidence about that storage.
            if (projection == FieldProjection::Value || fields.peek().is_some())
                && self.reference_mode(&ty, span).ok()?.is_some() { return None; }
            for origin in &mut *origins { origin.fields.push(name.clone()); }
        }
        Some(ty)
    }
}


#[cfg(test)]
#[path = "../../tests/unit/reference_origin.rs"]
mod tests;
