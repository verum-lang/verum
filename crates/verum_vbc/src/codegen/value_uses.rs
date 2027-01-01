//! Declaration facts and emission observations shared by both source producers.
//! Observations do not grant cleanup authority. A consuming source context may
//! use an exact active declaration fact to select its explicit value handoff.
use super::CodegenOptionExt;
use crate::{
    Instruction,
    instruction::Reg,
    types::TypeRef,
    value_use::{MAX_VALUE_USES, ValueUseReceipt},
};
use verum_common::value_use::{
    BindingId, DuplicationOperation, ValueUseEvent, ValueUseId, ValueUseOperation, ValueUseSite,
};
use verum_common::{List, Map, Maybe, ResourceDiscipline};

#[cfg(test)]
#[path = "../../tests/codegen/parameter_aliases.rs"]
mod parameter_aliases;

/// The source operand installed in an owning aggregate by this instruction.
pub(super) fn owning_store_source(instruction: &Instruction) -> Maybe<Reg> {
    match instruction {
        Instruction::SetF { value, .. } | Instruction::SetVariantData { value, .. } => Some(*value),
        Instruction::ListPush { val, .. } => Some(*val),
        _ => None,
    }
}

/// Parameter obligations come from the selected declaration, never its ABI ID.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum ParameterOwnership {
    Value,
    Borrowed,
    /// Immutable graph ticket, owned by the runtime, never by an argument slot.
    GraphHandle,
    RawAddress,
}

pub(super) struct LocalUnwind {
    entry: usize,
    initialized: verum_common::Set<Reg>,
    pub(super) nursery: Option<(Reg, Reg)>,
}

/// Only evaluated operands belong to this full expression. Nested blocks and
/// callable bodies establish their own temporary lifetimes when compiled.
#[derive(Default)]
pub(super) struct BorrowedCallableScan {
    found: bool,
    depth: usize,
}

impl BorrowedCallableScan {
    pub(super) fn operand(op: verum_ast::UnOp, expr: &verum_ast::Expr) -> bool {
        use verum_ast::{ExprKind, UnOp};
        matches!(op, UnOp::Ref | UnOp::RefMut | UnOp::RefChecked | UnOp::RefCheckedMut
            | UnOp::RefUnsafe | UnOp::RefUnsafeMut)
            && matches!(super::VbcCodegen::normalized_place(expr).kind, ExprKind::Closure { .. })
    }

    pub(super) fn expression(expr: &verum_ast::Expr) -> bool {
        let mut scan = Self::default();
        verum_ast::Visitor::visit_expr(&mut scan, expr);
        scan.found
    }

    pub(super) fn statement(stmt: &verum_ast::Stmt) -> bool {
        if matches!(stmt.kind, verum_ast::StmtKind::Defer(_) | verum_ast::StmtKind::Errdefer(_)) {
            return false;
        }
        let mut scan = Self::default();
        verum_ast::Visitor::visit_stmt(&mut scan, stmt);
        scan.found
    }
}

impl verum_ast::Visitor for BorrowedCallableScan {
    fn visit_expr(&mut self, expr: &verum_ast::Expr) {
        use verum_ast::ExprKind;
        if self.found || matches!(expr.kind, ExprKind::Closure { .. }) { return; }
        // At the bound reserve a guard conservatively. Only emitted owned
        // closure environments can actually be registered for destruction.
        if self.depth >= 24 || matches!(&expr.kind, ExprKind::Unary { op, expr } if Self::operand(*op, expr)) {
            self.found = true;
            return;
        }
        self.depth += 1;
        verum_ast::walk_expr(self, expr);
        self.depth -= 1;
    }

    fn visit_block(&mut self, _: &verum_ast::Block) {}
    fn visit_item(&mut self, _: &verum_ast::Item) {}
    fn visit_pattern(&mut self, _: &verum_ast::Pattern) {}
    fn visit_type(&mut self, _: &verum_ast::Type) {}
}

#[derive(Debug, Clone, Copy)]
pub(super) enum PatternProjection {
    Variant(u32),
    Field(u32),
}

impl PatternProjection {
    pub(super) fn read(self, owner: Reg, dst: Reg) -> Instruction {
        match self {
            Self::Variant(field) => Instruction::GetVariantData { dst, variant: owner, field },
            Self::Field(field_idx) => Instruction::GetF { dst, obj: owner, field_idx },
        }
    }

    pub(super) fn clear(self, owner: Reg, value: Reg) -> Instruction {
        match self {
            Self::Variant(field) => Instruction::SetVariantData { variant: owner, field, value },
            Self::Field(field_idx) => Instruction::SetF { obj: owner, field_idx, value },
        }
    }
}

#[derive(Debug, Clone)]
pub(super) struct RetiringVariantField {
    pub owner: Reg,
    pub projections: List<PatternProjection>,
    /// The selected arm evaluates exactly one occurrence and cannot revisit it.
    pub final_use: bool,
}

#[derive(Debug, Clone)]
pub(super) struct BindingFact {
    pub id: BindingId,
    pub declaration_type: Maybe<TypeRef>,
    /// The emitter projected a slot from a resolved variant declaration.
    /// A type reconstructed from a display hint cannot establish this fact.
    pub(super) declared_variant_slot: bool,
    /// Physical access to a refinement's base does not establish its predicate.
    pub(super) refinement_storage: Maybe<verum_common::Shared<TypeRef>>,
    pub discipline: ResourceDiscipline,
    /// An exclusive pattern binding can take this field of an owned, temporary
    /// sum on a consuming edge. Until that edge the shell keeps its drop obligation.
    pub(super) retiring_variant_field: Option<RetiringVariantField>,
}

impl BindingFact {
    /// Storage carrier for ownership cleanup/copying without exposing refined
    /// values as unrefined generic type arguments (`declaration_type`).
    pub(super) fn ownership_storage(&self) -> Option<&TypeRef> {
        self.declaration_type
            .as_ref()
            .or(self.refinement_storage.as_deref())
    }
}
/// Information established at the emitting instruction, independent of the
/// optional bounded report of earlier value uses.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum OperandRole {
    Ordinary,
    Transfer(Reg),
    BorrowedProjection,
}

#[derive(Debug, Clone, Copy, Default)]
pub(super) struct ReturnUseCapture {
    /// A receiver borrow keeps the owner's cleanup live on the exit edge.
    /// It cannot serve as evidence of ownership of an affine result.
    borrowed_projection: bool,
    pub unhandled: bool,
    pub transferred: bool,
    pub call_transferred: bool,
    /// The typed invocation must itself produce the returned slot. Operand
    /// transfers, including those of nested calls, cannot certify the result.
    typed_call: Maybe<usize>,
}

#[derive(Debug, Clone, Default)]
pub(super) struct ValueUseRecorder {
    pub(super) cursor_sites: List<super::iteration_cursor_cleanup::CursorSite>,
    pub(super) temporary_loans: List<super::temporary_receiver::LoanSite>,
    pub(super) conversions: List<super::signed_float::Site>,
    next_binding: u32,
    pub active: Map<Reg, BindingFact>,
    // Only an uninterrupted sequence of emitted Mov operations forwards this
    // source identity. Any other opcode clears it; this is not CFG inference.
    forwarded: Map<Reg, BindingFact>,
    /// Success fields explicitly moved out of their owning carrier by `?`.
    detached_payloads: verum_common::Set<Reg>,
    pub uses: List<ValueUseReceipt>,
    exhausted: bool,
    // Scoped guards observe actual source identities while their bindings are
    // live. They are independent of the optional receipt budget and never
    // grant ownership permission. Nested functions reset/restore this recorder.
    return_use_capture: List<ReturnUseCapture>,
    /// Ordered owners established while evaluating each active full expression.
    pub(super) borrowed_callables: List<List<(Reg, TypeRef)>>,
}
impl ValueUseRecorder {
    pub(super) fn captured_ownership_storage(&self, binding: &super::RegisterInfo) -> Maybe<TypeRef> {
        self.active.get(&binding.reg)
            .filter(|fact| fact.id == binding.binding_id)
            .and_then(|fact| fact.ownership_storage().cloned())
    }

    pub(super) fn set_refinement_storage(&mut self, reg: Reg, storage: TypeRef, discipline: ResourceDiscipline) {
        if let Some(fact) = self.active.get_mut(&reg) {
            fact.declaration_type = None;
            fact.declared_variant_slot = false;
            fact.refinement_storage = Some(verum_common::Shared::new(storage));
            fact.discipline = discipline;
        }
    }

    pub(super) fn captured_declaration(&self, binding: &super::RegisterInfo) -> Maybe<TypeRef> {
        self.active.get(&binding.reg)
            .filter(|fact| fact.id == binding.binding_id)
            .and_then(|fact| fact.declaration_type.clone())
    }

    pub fn allocate(&mut self, reg: Reg) -> BindingId {
        let id = BindingId(self.next_binding);
        self.next_binding = self.next_binding.saturating_add(1);
        self.active.insert(
            reg,
            BindingFact {
                id,
                declaration_type: None,
                declared_variant_slot: false,
                refinement_storage: None,
                discipline: ResourceDiscipline::Unknown,
                retiring_variant_field: None,
            },
        );
        id
    }
    pub(super) fn forget(&mut self, reg: Reg) -> Option<BindingFact> {
        self.forwarded.remove(&reg);
        self.detached_payloads.remove(&reg);
        self.active.remove(&reg)
    }
    pub fn set_type(&mut self, reg: Reg, ty: TypeRef, discipline: ResourceDiscipline) {
        if let Some(fact) = self.active.get_mut(&reg) {
            fact.declaration_type = Some(ty);
            fact.declared_variant_slot = false;
            fact.refinement_storage = None;
            fact.discipline = discipline;
        }
    }
    pub fn fact(&self, reg: Reg) -> Maybe<BindingFact> {
        self.active
            .get(&reg)
            .or_else(|| self.forwarded.get(&reg))
            .cloned()
    }
    pub fn forward_result(&mut self, reg: Reg, fact: BindingFact) {
        self.forwarded.insert(reg, fact);
    }
    pub fn begin_return_use_capture(&mut self) -> bool {
        if self.return_use_capture.len() >= 128 {
            return false;
        }
        self.return_use_capture.push(ReturnUseCapture::default());
        true
    }
    pub fn finish_return_use_capture(&mut self) -> ReturnUseCapture {
        self.return_use_capture.pop().unwrap_or(ReturnUseCapture {
            unhandled: true,
            ..Default::default()
        })
    }
    fn capture_owned_call_argument(&mut self) {
        // The parameter declaration authorizes the argument handoff only.
        // It supplies no producer evidence for the call's result, even when
        // that result has the same type or is stored into a fresh aggregate.
        for captured in &mut self.return_use_capture {
            captured.call_transferred = true;
        }
    }
    fn affine_return_input(&self, reg: Reg) -> bool {
        !self.return_use_capture.is_empty()
            && self
                .active
                .get(&reg)
                .or_else(|| self.forwarded.get(&reg))
                .is_some_and(|fact| {
                    matches!(
                        fact.discipline,
                        ResourceDiscipline::Affine | ResourceDiscipline::Linear
                    )
                })
    }
    fn capture_affine_operand(&mut self, reg: Reg) {
        if self.affine_return_input(reg) {
            for captured in &mut self.return_use_capture {
                captured.unhandled = true;
            }
        }
    }
    fn capture_return_inputs(&mut self, instruction: &Instruction, role: OperandRole) {
        if self.return_use_capture.is_empty() {
            return;
        }
        if let Some(value) = owning_store_source(instruction) {
            // A selected aggregate store installs the value before clearing its source.
            if role == OperandRole::Transfer(value) {
                for captured in &mut self.return_use_capture {
                    captured.transferred = true;
                }
            } else {
                self.capture_affine_operand(value);
            }
            return;
        }
        match instruction {
            Instruction::Mov { src, .. } if role == OperandRole::Transfer(*src) => {
                for captured in &mut self.return_use_capture { captured.transferred = true; }
            }
            // A named destination is handled by the existing local producer.
            // A temporary can feed a selected result, aggregate or call instead.
            Instruction::Mov { dst, src } if !self.active.contains_key(dst) => {
                self.capture_affine_operand(*src);
            }
            Instruction::Clone { src, .. } | Instruction::CloneTyped { src, .. } => self.capture_affine_operand(*src),

            Instruction::Call { args, .. }
            | Instruction::CallG { args, .. }
            | Instruction::CallClosure { args, .. } | Instruction::CallClosureTyped { args, .. } => {
                for i in 0..args.count {
                    self.capture_affine_operand(Reg(args.start.0 + u16::from(i)));
                }
            }
            Instruction::CallM { receiver, args, .. } => {
                if role == OperandRole::BorrowedProjection {
                    if self.affine_return_input(*receiver) {
                        for captured in &mut self.return_use_capture {
                            captured.borrowed_projection = true;
                        }
                    }
                } else {
                    self.capture_affine_operand(*receiver);
                }
                for i in 0..args.count {
                    self.capture_affine_operand(Reg(args.start.0 + u16::from(i)));
                }
            }
            Instruction::Pack {
                src_start, count, ..
            } => {
                for i in 0..*count {
                    self.capture_affine_operand(Reg(src_start.0 + u16::from(i)));
                }
            }
            _ => {}
        }
    }
    fn record(
        &mut self,
        index: usize,
        operand: Reg,
        fact: BindingFact,
        destination: Maybe<BindingId>,
        site: ValueUseSite,
        clone: bool,
    ) {
        if self.exhausted {
            return;
        }
        if self.uses.len() == MAX_VALUE_USES {
            self.uses.clear();
            self.exhausted = true;
            return;
        }
        let operation = if fact.discipline != ResourceDiscipline::Unrestricted {
            ValueUseOperation::Unknown
        } else if matches!(fact.declaration_type, Some(TypeRef::Reference { .. })) {
            ValueUseOperation::Borrow
        } else if clone {
            ValueUseOperation::Copy(DuplicationOperation::ValueCopy)
        } else {
            // Mov, arguments and returns do not establish an ownership handoff.
            ValueUseOperation::Unknown
        };
        self.uses.push(ValueUseReceipt {
            event: ValueUseEvent {
                id: ValueUseId(self.uses.len() as u32),
                binding: fact.id,
                destination,
                site,
                operation,
            },
            instruction: index as u32,
            operand,
            declaration_type: fact.declaration_type,
        });
    }
    pub(super) fn observe_with_role(
        &mut self, instruction: &Instruction, index: usize, role: OperandRole,
    ) {
        if let Instruction::CallClosureTyped { .. } = instruction
            && let Some(capture) = self.return_use_capture.last_mut()
        {
            capture.typed_call = Some(index);
        }
        self.capture_return_inputs(instruction, role);
        match instruction {
            Instruction::Mov { dst, src } => {
                let fact = self.fact(*src);
                self.forwarded.remove(dst);
                if let Some(fact) = fact {
                    if let Some(destination) = self.active.get(dst).map(|f| f.id) {
                        self.record(
                            index,
                            *src,
                            fact.clone(),
                            Some(destination),
                            ValueUseSite::Local,
                            false,
                        );
                    }
                    self.forwarded.insert(*dst, fact);
                }
                return;
            }
            Instruction::Clone { dst, src } | Instruction::CloneTyped { dst, src, .. } => {
                if let Some(fact) = self.fact(*src) {
                    let destination = self.active.get(dst).map(|f| f.id);
                    self.record(index, *src, fact, destination, ValueUseSite::Local, true);
                }
            }
            Instruction::Call { args, .. } | Instruction::CallG { args, .. } => {
                for i in 0..args.count {
                    let reg = Reg(args.start.0 + u16::from(i));
                    if let Some(fact) = self.fact(reg) {
                        self.record(
                            index,
                            reg,
                            fact,
                            None,
                            ValueUseSite::Argument(u16::from(i)),
                            false,
                        );
                    }
                }
            }
            Instruction::Ret { value } => {
                if let Some(fact) = self.fact(*value) {
                    self.record(index, *value, fact, None, ValueUseSite::Return, false);
                }
            }
            _ => {}
        }
        self.forwarded.clear();
    }
}

impl crate::associated_types::DeclarationLookup for super::VbcCodegen {
    fn descriptor(&self, id: crate::types::TypeId) -> Option<&crate::types::TypeDescriptor> {
        self.type_by_id(id)
    }
    fn spelling(&self, id: crate::types::StringId) -> Option<&str> {
        self.ctx.strings.get(id.0 as usize).map(|name| name.as_str())
    }
    fn closed_nominal(&self, owner: &str, path: &str) -> Option<crate::types::TypeId> {
        let id = self.nominal_type_id_in_scope(path, owner).or_else(|| {
            self.source_type_binding(owner, path).is_none()
                .then(|| crate::types::TypeId::from_well_known_scalar_name(path)).flatten()
        })?;
        let Some(ty) = self.type_by_id(id) else { return Some(id); };
        let name = self.ctx.strings.get(ty.name.0 as usize)?;
        let origin = ty.origin_module.and_then(|sid| self.ctx.strings.get(sid.0 as usize)).map(String::as_str);
        Some(ty.canonical_record_type_id(name, origin).or_else(|| ty.canonical_scalar_type_id(name)).unwrap_or(id))
    }
}

impl super::VbcCodegen {
    pub(super) fn value_resource_discipline(&self, ty: &TypeRef) -> ResourceDiscipline {
        crate::resource_discipline::resource_discipline_with(
            self, ty, |id| self.declared_runtime_carrier(id),
        )
    }

    fn is_canonical_copy_protocol(&self, application: &TypeRef) -> bool {
        let TypeRef::Concrete(id) = application else { return false; };
        let Some(descriptor) = self.type_by_id(*id) else { return false; };
        if descriptor.kind != crate::types::TypeKind::Protocol
            || !descriptor.type_params.is_empty()
        {
            return false;
        }
        let owner = match descriptor.origin_module {
            Some(sid) => match self.ctx.strings.get(sid.0 as usize) {
                Some(name) => name.as_str(),
                None => return false,
            },
            None => self.config.module_name.as_str(),
        };
        if owner != "core.base.protocols" {
            return false;
        }
        matches!(
            self.ctx.strings.get(descriptor.name.0 as usize).map(String::as_str),
            Some("Copy" | "core.base.protocols.Copy" | "Integer" | "core.base.protocols.Integer")
        )
    }

    /// A generic parameter bounded by canonical `core.base.protocols.Copy`
    /// (directly or via superprotocols such as `Numeric` / `Integer` / `Atomic`)
    /// is guaranteed unrestricted by `TypeChecker::check_copy_witness`.
    pub(super) fn has_unrestricted_copy_bound(&self, target: &TypeRef) -> bool {
        let Some(premises) = self.current_protocol_bounds.get(target) else {
            return false;
        };
        premises.iter().any(|bound| self.is_canonical_copy_protocol(&bound.application))
            || self
                .protocol_hierarchy(premises.clone(), Some(target))
                .is_some_and(|ancestors| {
                    ancestors
                        .iter()
                        .any(|bound| self.is_canonical_copy_protocol(&bound.application))
                })
    }

    /// Declared result discipline for the return-handoff check only. Keeps
    /// `value_resource_discipline` and sealed `ValueUseReceipt`s aligned with
    /// parameter-free `VbcModule::resource_discipline`.
    fn return_result_resource_discipline(&self, ty: &TypeRef) -> ResourceDiscipline {
        crate::resource_discipline::resource_discipline_with_unrestricted_params(
            self,
            ty,
            |id| self.declared_runtime_carrier(id),
            |param| self.has_unrestricted_copy_bound(&TypeRef::Generic(param)),
        )
    }

    pub(super) fn bind_capture_declarations(
        &mut self,
        captures: &[(String, bool)],
        declarations: &[Maybe<TypeRef>],
    ) {
        for ((name, _), declaration) in captures.iter().zip(declarations) {
            if let (Some(binding), Some(ty)) = (self.ctx.lookup_var(name), declaration) {
                let reg = binding.reg;
                let discipline = self.value_resource_discipline(ty);
                self.ctx.registers.value_uses.set_type(reg, ty.clone(), discipline);
            }
        }
    }

    /// A consuming local use selects transfer from the exact source binding's
    /// resolved declaration. This reads declaration facts, not the optional
    /// observation plan; budget exhaustion may discard receipts but cannot
    /// change program semantics. Captured cells and unknown/generic carriers
    /// need their own producer contract and are deliberately excluded.
    pub(super) fn consumes_named_place(&self, expr: &verum_ast::Expr, reg: Reg) -> bool {
        Self::named_place_binding(expr).is_some_and(|name| self.consumes_named_binding(name, reg))
    }

    /// Both an immediate value and an owned handle occupy the binding's slot.
    /// Taking its mutable address must preserve that slot across calls.
    pub(super) fn borrows_local_binding(&self, expr: &verum_ast::Expr, reg: Reg) -> bool {
        Self::named_place_binding(expr)
            .and_then(|name| self.named_ownership_carrier(name, reg))
            .and_then(|(ty, _)| ty.base_type_id())
            .is_some_and(|id| {
                id.builtin_value_storage().is_some()
                    || self.type_by_id(id).is_some_and(|decl| {
                        matches!(decl.kind, crate::types::TypeKind::Record | crate::types::TypeKind::Sum)
                    })
            })
    }

    /// A local variable or parameter storing a raw pointer (`*const T`, `*mut T`,
    /// `&unsafe T`, or an alias such as `PthreadT`) owns its register slot.
    /// Taking `&mut local` addresses that slot, never the pointer value inside it.
    pub(super) fn borrows_local_pointer_binding(&self, expr: &verum_ast::Expr, reg: Reg) -> bool {
        let Some(name) = Self::named_place_binding(expr) else { return false };
        let Some(binding) = self.ctx.lookup_var(name) else { return false };
        if binding.reg != reg
            || binding.is_cell
            || !matches!(binding.kind, super::RegisterKind::Local | super::RegisterKind::Parameter)
            || binding.pattern_alias.is_some()
        {
            return false;
        }
        if self.ctx.is_raw_pointer(reg) {
            return true;
        }
        self.declared_named_binding_type(name, reg)
            .and_then(|ty| self.expand_declared_alias(ty))
            .is_some_and(|ty| matches!(
                ty,
                TypeRef::Concrete(crate::types::TypeId::PTR)
                    | TypeRef::Reference { tier: crate::types::CbgrTier::Tier2, .. }
            ))
    }

    /// A generic source retains its exact declared parameter identity.
    /// The frame witness selects copy or transfer; missing witnesses grant neither.
    pub(super) fn generic_named_place(&self, expr: &verum_ast::Expr, reg: Reg) -> Maybe<TypeRef> {
        self.generic_named_binding(Self::named_place_binding(expr)?, reg)
    }
    pub(super) fn generic_named_binding(&self, name: &str, reg: Reg) -> Maybe<TypeRef> {
        let (ty, _) = self.named_ownership_carrier(name, reg)?;
        ty.is_generic().then(|| ty.clone())
    }

    pub(super) fn declared_named_binding_type(&self, name: &str, reg: Reg) -> Maybe<TypeRef> {
        let binding = self.ctx.lookup_var(name)?;
        if binding.reg != reg || binding.is_cell { return None; }
        let ty = self.ctx.registers.value_uses.captured_declaration(binding)?;
        // An observed slot carries its own declaration without transferring
        // the scrutinee. An explicit alias needs evidence of a reference.
        (binding.pattern_alias != Some(super::registers::PatternAlias::Explicit)
            || matches!(ty, TypeRef::Reference { .. })).then_some(ty)
    }

    /// An exact type witness, not an object header, decides the generic branch.
    /// Unknown is refused before either a copy or an ownership handoff occurs.
    fn resource_is_unrestricted(&mut self, ty: TypeRef) -> Reg {
        use crate::instruction::CompareOp;
        let mode = self.ctx.registers.alloc_fresh();
        self.ctx.emit(Instruction::TypeResource { dst: mode, type_ref: ty });
        let constant = self.ctx.registers.alloc_fresh();
        let predicate = self.ctx.registers.alloc_fresh();
        self.ctx.emit(Instruction::LoadI { dst: constant, value: ResourceDiscipline::Unknown as u8 as i64 });
        self.ctx.emit(Instruction::CmpI { dst: predicate, op: CompareOp::Ne, a: mode, b: constant });
        let message_id = self.intern_string("generic ownership requires a resolved declaration witness");
        self.ctx.emit(Instruction::Assert { cond: predicate, message_id });
        self.ctx.emit(Instruction::LoadI { dst: constant, value: ResourceDiscipline::Unrestricted as u8 as i64 });
        self.ctx.emit(Instruction::CmpI { dst: predicate, op: CompareOp::Eq, a: mode, b: constant });
        self.ctx.free_temp(mode);
        self.ctx.free_temp(constant);
        predicate
    }

    /// Establish a receiving value before clearing an affine source. The shared
    /// VBC producer emits the same branch for interpretation and specialization.
    pub(super) fn emit_generic_value_handoff(&mut self, source: Reg, ty: TypeRef, copy: bool) -> Reg {
        let ty = self.runtime_member_witness(ty);
        let result = self.ctx.registers.alloc_fresh();
        let unrestricted = self.resource_is_unrestricted(ty.clone());
        if self.takes_final_variant_field(source) {
            self.ctx.free_temp(unrestricted);
            self.ctx.emit_transferring_value(result, source);
            return result;
        }
        let copy_label = self.ctx.new_label("resource_copy");
        let done = self.ctx.new_label("resource_received");
        self.ctx.emit_forward_jump(&copy_label, |offset| Instruction::JmpIf { cond: unrestricted, offset });
        self.ctx.emit_transferring_value(result, source);
        self.ctx.emit_forward_jump(&done, |offset| Instruction::Jmp { offset });
        self.ctx.define_label(&copy_label);
        self.ctx.emit(if copy { Instruction::CloneTyped { dst: result, src: source, type_ref: ty } }
            else { Instruction::Mov { dst: result, src: source } });
        self.ctx.define_label(&done);
        self.ctx.free_temp(unrestricted);
        result
    }

    /// One declaration-owned classifier for callee inventory and outgoing
    /// handoffs. A complete semantic slot is authoritative. Only an explicitly
    /// written raw type can explain an absent full semantic pointer witness.
    /// Aliases follow exact declaration IDs, never names in the caller scope.
    pub(super) fn parameter_ownership(
        &self,
        semantic: Option<&TypeRef>,
        written: Option<&verum_ast::Type>,
    ) -> super::CodegenResult<ParameterOwnership> {
        use verum_ast::ty::TypeKind;
        let raw_mutability = |ty: &verum_ast::Type| match ty.kind {
            TypeKind::Pointer { mutable, .. } | TypeKind::VolatilePointer { mutable, .. } => Some(mutable),
            _ => None,
        };
        let Some(mut witness) = semantic.cloned() else {
            return if written.and_then(raw_mutability).is_some() { Ok(ParameterOwnership::RawAddress) }
                else { Err(super::CodegenError::unsupported_expr(
                    "owned parameter requires a complete declaration and binding inventory")) };
        };
        let mut seen = verum_common::Set::new();
        for _ in 0..crate::types::MAX_TYPE_REF_DEPTH {
            let (id, arguments) = match &witness {
                TypeRef::Reference { .. } => return Ok(ParameterOwnership::Borrowed),
                TypeRef::Concrete(crate::types::TypeId::RESERVED) => return Err(
                    super::CodegenError::unsupported_expr("parameter ownership requires a declared type")),
                TypeRef::Concrete(id) => (*id, &[][..]),
                TypeRef::Instantiated { base, args } => (*base, args.as_slice()),
                _ => return Ok(ParameterOwnership::Value),
            };
            let Some(declaration) = self.type_by_id(id)
                .filter(|declaration| declaration.kind == crate::types::TypeKind::Alias)
                else { return Ok(ParameterOwnership::Value) };
            if !seen.insert(id) || arguments.len() != declaration.type_params.len() {
                return Err(super::CodegenError::unsupported_expr(
                    "parameter ownership requires a complete acyclic alias declaration"));
            }
            // A graph parameter carries the right to project its base. The
            // ticket is neither a source reference nor an owned copy of A.
            // Keep the opaque declaration for dispatch and the checked read.
            if declaration.is_glue_family() && arguments.len() == 1 {
                return Ok(ParameterOwnership::GraphHandle);
            }
            let raw = match declaration.source_declaration.as_ref() {
                Some(source) => match &source.body {
                    verum_ast::TypeDeclBody::Alias(target) => raw_mutability(target),
                    _ => None,
                },
                None => declaration.alias_target_name
                    .and_then(|id| self.ctx.strings.get(id.0 as usize))
                    .and_then(|source| verum_fast_parser::Parser::new(source).parse_type().ok())
                    .and_then(|target| raw_mutability(&target)),
            };
            if let Some(mutable) = raw {
                // Raw pointers retain their pointee and permission in the
                // shared Tier2 reference representation. A present target is
                // required evidence, not a contradiction or an owning value.
                let permission = if mutable { crate::types::Mutability::Mutable }
                    else { crate::types::Mutability::Immutable };
                if !matches!(declaration.alias_target.as_ref(),
                    Some(TypeRef::Reference { tier: crate::types::CbgrTier::Tier2, mutability, .. })
                        if *mutability == permission)
                {
                    return Err(super::CodegenError::unsupported_expr(
                        "raw address alias contradicts its semantic target"));
                }
                return Ok(ParameterOwnership::RawAddress);
            }
            let target = declaration.alias_storage_target()
                .or_internal("parameter ownership requires its resolved alias declaration")?;
            witness = crate::mono::TypeSubstitution::new(&declaration.type_params, arguments)
                .apply(target).map_err(|error| super::CodegenError::unsupported_expr(error.to_string()))?;
        }
        Err(super::CodegenError::unsupported_expr("parameter ownership alias depth exceeds the type limit"))
    }

    /// Only concrete scalar declarations authorize a scalar handoff. The
    /// load uses the source representation, the resulting copy the target.
    pub(super) fn scalar_read_target<'a>(
        source: &TypeRef, destination: &'a TypeRef, span: verum_ast::Span,
    ) -> super::CodegenResult<Option<&'a TypeRef>> {
        let TypeRef::Reference { inner, tier, .. } = source else { return Ok(None); };
        let (TypeRef::Concrete(from), TypeRef::Concrete(to)) = (inner.as_ref(), destination)
            else { return Ok(None); };
        if from.builtin_value_storage().is_none() || to.builtin_value_storage().is_none() {
            return Ok(None);
        }
        if from == to || (*tier != crate::types::CbgrTier::Tier2 && inner.lossless_integer_read_into(destination)) {
            return Ok(Some(destination));
        }
        Err(super::CodegenError::with_span(super::CodegenErrorKind::TypeInference(format!(
            "cannot implicitly store borrowed {} as {}",
            from.well_known_name().unwrap_or("<scalar>"), to.well_known_name().unwrap_or("<scalar>"),
        )), span))
    }

    /// A typed local or record field can consume a scalar read. Other
    /// destinations retain their existing aggregate and loan discipline.
    pub(super) fn receive_scalar_storage(
        &mut self, source: Reg, actual: Option<&TypeRef>, destination: Option<&TypeRef>,
        span: verum_ast::Span,
    ) -> super::CodegenResult<Option<Reg>> {
        let (Some(actual), Some(destination)) = (actual, destination) else { return Ok(None); };
        if self.ctx.is_raw_pointer(source) || Self::scalar_read_target(actual, destination, span)?.is_none() {
            return Ok(None);
        }
        self.receive_borrowed_pointee(source, Some(actual), Some(destination), span)
    }

    /// The argument witness and its emitted loads must agree on the exact
    /// pointee. An unbound formal can itself stand for a reference.
    pub(super) fn borrowed_pointee_for<'a>(actual: &TypeRef, destination: &'a TypeRef) -> Option<&'a TypeRef> {
        if matches!(destination, TypeRef::Reference { .. }) { return None; }
        let TypeRef::Reference { inner, tier, .. } = actual else { return None; };
        if inner.as_ref() == destination
            || (*tier != crate::types::CbgrTier::Tier2 && inner.lossless_integer_read_into(destination))
        {
            return Some(destination);
        }
        let mut pointee = inner.as_ref();
        for _ in 0..crate::types::MAX_TYPE_REF_DEPTH {
            match pointee {
                TypeRef::Reference { inner, .. } => pointee = inner,
                _ => return (pointee == destination).then_some(destination),
            }
        }
        None
    }

    /// A concrete parameter skips generic argument binding. Check its
    /// declared access against the evaluated operand before the borrow is
    /// forwarded unchanged. A shared outer slot cannot authorize a write
    /// just because its payload is itself an exclusive reference.
    fn check_reference_argument_access(
        &self, source: Reg, actual: Option<&TypeRef>, parameter: Option<&TypeRef>,
        span: verum_ast::Span,
    ) -> super::CodegenResult<()> {
        use crate::types::{Mutability, TypeKind};
        let (Some(actual @ TypeRef::Reference { .. }), Some(parameter)) = (actual, parameter)
            else { return Ok(()); };
        if self.ctx.is_raw_pointer(source) { return Ok(()); }
        // copy_source_type has normalized the actual with the caller's
        // equalities. The selected parameter has its own declaration scope.
        let expanded = crate::receiver_methods::pointee(parameter).base_type_id()
            .and_then(|id| self.type_by_id(id))
            .filter(|declaration| declaration.kind == TypeKind::Alias)
            .and_then(|_| self.expand_signature_aliases(parameter));
        let mut required = expanded.as_ref().unwrap_or(parameter);
        let mut supplied = actual;
        while let (
            TypeRef::Reference { inner: destination, mutability: wanted, .. },
            TypeRef::Reference { inner: source, mutability: given, .. },
        ) = (required, supplied) {
            if *wanted == Mutability::Mutable && *given != Mutability::Mutable {
                return Err(super::CodegenError::with_span(
                    super::CodegenErrorKind::InvalidSourceSignature(
                        "a mutable reference parameter requires a mutable source borrow".into(),
                    ),
                    span,
                ));
            }
            required = destination;
            supplied = source;
        }
        Ok(())
    }

    /// Evaluate the operand once. Intermediate reference reads remain borrows
    /// and only the final value can acquire a new ownership obligation.
    pub(super) fn receive_borrowed_pointee(
        &mut self, source: Reg, actual: Option<&TypeRef>, destination: Option<&TypeRef>,
        span: verum_ast::Span,
    ) -> super::CodegenResult<Option<Reg>> {
        let (Some(actual), Some(destination)) = (actual, destination) else { return Ok(None); };
        if self.ctx.is_raw_pointer(source) { return Ok(None); }
        let Some(pointee) = Self::borrowed_pointee_for(actual, destination) else {
            Self::scalar_read_target(actual, destination, span)?;
            return Ok(None);
        };
        if self.parameter_ownership(Some(destination), None)? != ParameterOwnership::Value {
            return Ok(None);
        }
        let copy = self.borrowed_value_needs_copy(pointee, span)?;
        let mut value = source;
        let mut layer = actual;
        while let TypeRef::Reference { inner, tier, .. } = layer {
            let next = self.ctx.alloc_temp();
            self.emit_declared_reference_load(next, value, inner, *tier);
            if value != source { self.ctx.free_temp(value); }
            value = next;
            layer = inner;
        }
        if copy {
            let owned = self.copy_place_storage(value, Some(pointee), None, span)?;
            self.ctx.free_temp(value);
            value = owned;
        }
        Ok(Some(value))
    }

    /// The selected callable owns this semantic slot. No ABI carrier, method
    /// spelling or destructor lookup can authorize argument ownership.
    pub(super) fn emit_owned_call_argument(
        &mut self,
        callable: &super::FunctionInfo,
        index: usize,
        argument: &verum_ast::Expr,
        source: Reg,
        actual: Option<&TypeRef>,
        instantiated: Option<&TypeRef>,
    ) -> super::CodegenResult<Reg> {
        if callable.is_generator || callable.external_intrinsic().is_some()
            || callable.foreign_declaration.is_some() {
            return Ok(source);
        }
        let parameter = self.ctx.semantic_fn_params.get(&callable.id)
            .and_then(|params| params.get(index)).cloned().flatten()
            .or_else(|| self.refined_parameter_carrier(callable, index));
        let destination = instantiated.or_else(|| parameter.as_ref().filter(|ty| !ty.is_generic()));
        // The source body still owns dispatch. Its integer address slots
        // observe the Tier-2 address exactly as an explicit cast to Int
        // would, never the byte stored there. A typed intrinsic overload
        // retains its reference parameters and ordinary borrow checking.
        if let Some(TypeRef::Reference { inner, tier, mutability }) = actual
            && matches!(destination, Some(TypeRef::Concrete(crate::types::TypeId::INT)))
            && let Some(operation) = callable.intrinsic_name.as_deref()
                .and_then(crate::intrinsics::lookup_intrinsic)
            && let Some(access) = operation.intrinsic.byte_address_operand(index)
            // A wrapper's body may invoke an intrinsic with rearranged
            // operands. Only its retained, body-free declaration can
            // assign address permissions to its own parameter positions.
            && self.declared_callable_descriptors.get(&callable.id)
                .and_then(|descriptor| descriptor.source_signature.as_ref())
                .is_some_and(|declaration| declaration.generics.is_empty()
                    && !declaration.is_async && declaration.extern_abi.is_none()
                    && self.extract_intrinsic_name(declaration) == callable.intrinsic_name)
            && callable.param_count == usize::from(operation.intrinsic.param_count)
            && callable.return_type.as_ref() == destination
            && self.ctx.semantic_fn_params.get(&callable.id).is_some_and(|params|
                params.len() == callable.param_count && params.iter().all(|p| p.as_ref() == destination))
        {
            use crate::types::{CbgrTier, Mutability, TypeId};
            if *tier != CbgrTier::Tier2 || **inner != TypeRef::Concrete(TypeId::U8)
                || (access == Mutability::Mutable && *mutability != Mutability::Mutable)
            {
                return Err(super::CodegenError::with_span(
                    super::CodegenErrorKind::InvalidSourceSignature(
                        "a byte address requires an unsafe byte reference with sufficient access".into(),
                    ),
                    argument.span,
                ));
            }
            let address = self.ctx.alloc_temp();
            self.ctx.emit(Instruction::CvtToI { dst: address, src: source });
            self.ctx.free_temp(source);
            return Ok(address);
        }
        self.check_reference_argument_access(source, actual, destination, argument.span)?;
        if let Some(value) = self.receive_borrowed_pointee(source, actual, destination, argument.span)? {
            return Ok(value);
        }
        // The name registry may contain a forward declaration or a flattened
        // overload key. Only the selected callable's retained source signature
        // can establish a raw parameter when no semantic TypeRef exists.
        let written = self.declared_callable_descriptors.get(&callable.id)
            .and_then(|declaration| declaration.source_signature.as_ref())
            .and_then(|signature| signature.params.get(index))
            .and_then(|parameter| match &parameter.kind {
                verum_ast::FunctionParamKind::Regular { ty, .. } => Some(ty),
                _ => None,
            });
        if !self.ctx.registers.emits_owned_parameter_calls {
            // Synthetic and generator bodies keep their existing handoff. A new
            // argument copy would silently change an unflagged caller's ABI.
            let owns = (callable.has_source_body || self.functions.iter().any(|function|
                function.descriptor.id == callable.id && function.descriptor.has_source_body))
                && self.parameter_ownership(parameter.as_ref(), written)
                    .is_ok_and(|ownership| ownership == ParameterOwnership::Value);
            if !owns { return Ok(source); }
            if let Some(ty) = self.generic_named_place(argument, source) {
                self.ctx.registers.value_uses.capture_owned_call_argument();
                return Ok(self.emit_generic_value_handoff(source, ty, false));
            }
            if self.consumes_named_place(argument, source) {
                self.ctx.registers.value_uses.capture_owned_call_argument();
                let received = self.ctx.registers.alloc_fresh();
                self.ctx.emit_transferring_value(received, source);
                return Ok(received);
            }
            return Ok(source);
        }
        let convention = self.parameter_ownership(parameter.as_ref(), written).map_err(|cause| {
            let name = self.declared_callable_descriptors.get(&callable.id)
                .and_then(|declaration| self.ctx.strings.get(declaration.name.0 as usize))
                .map(String::as_str).unwrap_or("<unknown>");
            super::CodegenError::with_span(super::CodegenErrorKind::InvalidSourceSignature(format!(
                "{name} parameter {} of {}: {cause}", index + 1, callable.param_count,
            )), argument.span)
        })?;
        if convention != ParameterOwnership::Value {
            return Ok(source);
        }
        self.transfer_value_call_argument(argument, source, actual)
    }

    /// The one argument boundary used by direct, method and callable-value
    /// dispatch. A place keeps its owner only after a declared value copy;
    /// a temporary or an exclusive named value transfers exactly once.
    pub(super) fn emit_declared_call_argument(
        &mut self,
        parameter: Option<&TypeRef>,
        argument: &verum_ast::Expr,
        source: Reg,
        actual: Option<&TypeRef>,
    ) -> super::CodegenResult<Reg> {
        self.check_reference_argument_access(source, actual, parameter, argument.span)?;
        if let Some(value) = self.receive_borrowed_pointee(source, actual, parameter, argument.span)? {
            return Ok(value);
        }
        if !self.ctx.registers.emits_owned_parameter_calls { return Ok(source); }
        if self.parameter_ownership(parameter, None)? != ParameterOwnership::Value { return Ok(source); }
        self.transfer_value_call_argument(argument, source, actual)
    }

    /// A transparent constructor returns its operand's carrier. Receiving it
    /// still transfers an exclusive place or copies a live structural place.
    pub(super) fn compile_transparent_operand(
        &mut self, operand: &verum_ast::Expr,
    ) -> super::CodegenResult<Maybe<Reg>> {
        let start = self.ctx.instructions.len();
        let Some(source) = self.compile_expr(operand)? else { return Ok(None); };
        let actual = self.copy_source_type(operand, source, start, self.ctx.instructions.len());
        let (received, _) = self.receive_owned_operand(operand, source, actual.as_ref())?;
        if source != received { self.ctx.free_temp(source); }
        Ok(Some(received))
    }

    fn transfer_value_call_argument(
        &mut self, argument: &verum_ast::Expr, source: Reg, actual: Option<&TypeRef>,
    ) -> super::CodegenResult<Reg> {
        let (received, transferred) = self.receive_owned_operand(argument, source, actual)?;
        if transferred { self.ctx.registers.value_uses.capture_owned_call_argument(); }
        Ok(received)
    }

    fn receive_owned_operand(
        &mut self, argument: &verum_ast::Expr, source: Reg, actual: Option<&TypeRef>,
    ) -> super::CodegenResult<(Reg, bool)> {
        // A refined named place can supply its storage for this copy while
        // its full semantic domain remains absent from the callable metadata.
        let storage = actual.is_none().then(|| {
            let name = Self::named_place_binding(argument)?;
            self.named_ownership_carrier(name, source).map(|(ty, _)| ty.clone())
        }).flatten();
        let actual = actual.or(storage.as_ref());
        if actual.is_some_and(|ty| self.parameter_ownership(Some(ty), None)
            .is_ok_and(|ownership| ownership != ParameterOwnership::Value)) || self.ctx.is_raw_pointer(source) {
            return Ok((source, false));
        }
        if let Some(ty) = self.generic_named_place(argument, source) {
            return Ok((self.emit_generic_value_handoff(source, ty, true), true));
        }
        if self.consumes_named_place(argument, source) {
            let received = self.ctx.registers.alloc_fresh();
            self.ctx.emit_transferring_value(received, source);
            return Ok((received, true));
        }
        let copy = self.binds_a_copy_of_a_place(argument, source, actual)?;
        if copy {
            let type_ref = actual.cloned().ok_or_else(|| super::CodegenError::with_span(
                super::CodegenErrorKind::Internal(format!(
                    "call argument `{}` requires its retained source type for value copying",
                    Self::named_place_binding(argument).unwrap_or("<projection>"),
                )), argument.span,
            ))?;
            let received = self.ctx.registers.alloc_fresh();
            self.ctx.emit(Instruction::CloneTyped { dst: received, src: source,
                type_ref });
            return Ok((received, false));
        }
        Ok((source, false))
    }

    /// Callee inventory is derived from exactly the semantic parameter which
    /// the argument boundary uses, independently of mutability and use count.
    pub(super) fn establish_parameter_owner(&mut self, reg: Reg, ty: &TypeRef) -> super::CodegenResult<()> {
        if self.parameter_ownership(Some(ty), None)? == ParameterOwnership::Value {
            let fact = self.ctx.registers.value_uses.active.get(&reg)
                .or_internal("parameter ownership requires its active binding")?;
            self.ctx.registers.parameter_owners.insert(reg, (fact.id, ty.clone()));
        }
        Ok(())
    }

    pub(super) fn can_extract_sum_field(&self, ty: &TypeRef) -> bool {
        ty.base_type_id().and_then(|id| self.type_by_id(id)).is_some_and(|sum|
            sum.kind == crate::types::TypeKind::Sum && sum.drop_fn.is_none() && !sum.is_transparent_wrapper)
    }

    pub(super) fn can_extract_record_field(&self, ty: &TypeRef) -> bool {
        let Some(record) = ty.base_type_id().and_then(|id| self.type_by_id(id)) else { return false };
        record.kind == crate::types::TypeKind::Record
            && record.drop_fn.is_none()
            && !record.is_transparent_wrapper
            && !self.ffi_record_layouts.get(&record.id).is_some_and(|layout| layout.declared_repr_c)
    }

    pub(super) fn can_extract_pattern_field(&self, ty: &TypeRef) -> bool {
        self.can_extract_sum_field(ty)
            || self.can_extract_record_field(ty)
            || matches!(ty, TypeRef::Tuple(parts) if !parts.is_empty())
    }

    pub(super) fn owns_pattern_temporary(&self, expr: &verum_ast::Expr, reg: Reg) -> bool {
        use verum_ast::ExprKind;
        let value = Self::normalized_place(expr);
        match &value.kind {
            ExprKind::Call { .. } | ExprKind::MethodCall { .. } | ExprKind::Record { base: None, .. } => true,
            ExprKind::Tuple(elements) => !elements.is_empty(),
            ExprKind::Block(_) | ExprKind::Unsafe(_) => self.observation_owns_temporary(value, reg),
            ExprKind::Await(_) => self.ctx.declared_result_types.get(&value.span)
                .and_then(Option::as_ref)
                .is_some_and(|output| self.can_extract_pattern_field(output)),
            ExprKind::Try(_) => self.ctx.registers.value_uses.detached_payloads.contains(&reg),
            _ => false,
        }
    }

    pub(super) fn retire_variant_field(&mut self, owner: Reg, field: u32) {
        let empty = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::LoadUnit { dst: empty });
        self.ctx.emit(PatternProjection::Variant(field).clear(owner, empty));
        self.ctx.free_temp(empty);
    }

    pub(super) fn owns_detached_tuple_member(&self, expr: &verum_ast::Expr, reg: Reg) -> bool {
        matches!(Self::normalized_place(expr).kind, verum_ast::ExprKind::TupleIndex { .. })
            && self.ctx.registers.value_uses.detached_payloads.contains(&reg)
    }

    pub(super) fn record_detached_payload(&mut self, reg: Reg) {
        self.ctx.registers.value_uses.detached_payloads.insert(reg);
    }

    /// The same input registers own the parameters on a caught unwind. A
    /// transfer clears its register before issuing the receiving instruction.
    pub(super) fn begin_parameter_unwind(&mut self) -> Option<(String, verum_common::List<(Reg, TypeRef)>)> {
        let mut inputs: List<_> = self.ctx.registers.parameter_owners.iter()
            .filter(|(_, (_, ty))| self.declaration_requires_drop(ty))
            .map(|(&reg, (binding, ty))| (*binding, reg, ty.clone()))
            .collect();
        if inputs.is_empty() { return None; }
        inputs.sort_by_key(|(id, _, _)| std::cmp::Reverse(id.0));
        let owners = inputs.into_iter()
            .map(|(_, reg, ty)| (reg, self.runtime_member_witness(ty)))
            .collect();
        let handler = self.ctx.new_label("unwind_parameters");
        self.ctx.emit_forward_jump(&handler, |handler_offset| Instruction::TryBegin { handler_offset });
        self.ctx.unwind_cleanup_depth += 1;
        Some((handler, owners))
    }

    fn unwind_local(&self, name: &str, binding: &super::RegisterInfo) -> Option<(Reg, TypeRef)> {
        if binding.kind != super::RegisterKind::Local || (binding.is_cell && binding.unboxed_home.is_none())
            || binding.pattern_alias.is_some() || self.ctx.is_raw_pointer(binding.reg)
            || self.ctx.current_fn_escaping_vars.contains(name)
        {
            return None;
        }
        let declaration = self.ctx.registers.value_uses.captured_ownership_storage(binding)?;
        let ty = self.local_drop_declaration(&declaration);
        (!crate::drop_plan::has_trivial_cleanup(&ty))
            .then_some((binding.unboxed_home.unwrap_or(binding.reg), ty))
    }

    pub(super) fn begin_local_unwind(&mut self, from: usize) -> Option<LocalUnwind> {
        let pending = self.ctx.registers.scope_declarations_after(from)
            .any(|(name, binding)| self.unwind_local(name, binding).is_some());
        if !pending { return None; }
        let initialized = self.ctx.registers.scope_declarations_after(0)
            .filter(|(_, binding)| binding.is_initialized)
            .filter_map(|(name, binding)| self.unwind_local(name, binding).map(|(reg, _)| reg))
            .collect();
        Some(self.begin_initialized_unwind(initialized))
    }

    pub(super) fn with_borrowed_callables(
        &mut self, possible: bool, compile: impl FnOnce(&mut Self) -> super::CodegenResult<Option<Reg>>,
    ) -> super::CodegenResult<Option<Reg>> {
        if !possible { return compile(self); }
        let region = self.begin_initialized_unwind(Default::default());
        self.ctx.registers.value_uses.borrowed_callables.push(List::new());
        let result = compile(self);
        let mut owners = self.ctx.registers.value_uses.borrowed_callables.pop()
            .expect("full expression has an owner scope");
        let result = match result {
            Ok(result) => result,
            Err(error) => {
                self.ctx.unwind_cleanup_depth -= 1;
                return Err(error);
            }
        };
        let result_fact = result.and_then(|reg| self.ctx.registers.value_uses.fact(reg));
        owners.reverse();
        for (reg, declaration) in &owners {
            let type_ref = self.runtime_member_witness(declaration.clone());
            self.ctx.emit(Instruction::DropTyped { src: *reg, type_ref });
        }
        self.end_local_unwind(region, owners);
        if let (Some(reg), Some(fact)) = (result, result_fact) {
            self.ctx.registers.value_uses.forward_result(reg, fact);
        }
        Ok(result)
    }

    pub(super) fn compile_full_expression(
        &mut self, expr: &verum_ast::Expr, demand: super::ResultDemand,
    ) -> super::CodegenResult<Option<Reg>> {
        self.with_borrowed_callables(BorrowedCallableScan::expression(expr), |cg|
            cg.compile_expr_with_demand(expr, demand))
    }

    pub(super) fn begin_initialized_unwind(&mut self, initialized: verum_common::Set<Reg>) -> LocalUnwind {
        let entry = self.ctx.current_pc();
        // The set of later lexical declarations becomes known at scope exit.
        self.ctx.emit(Instruction::Nop);
        self.ctx.unwind_cleanup_depth += 1;
        LocalUnwind { entry, initialized, nursery: None }
    }

    fn ordered_unwind_locals<'a>(
        &self, bindings: impl Iterator<Item = (&'a str, &'a super::RegisterInfo)>,
    ) -> List<(Reg, TypeRef)> {
        let mut owners: List<_> = bindings
            .filter_map(|(name, binding)| {
                let (reg, ty) = self.unwind_local(name, binding)?;
                Some((binding.binding_id, reg, ty))
            })
            .collect();
        owners.sort_by_key(|(id, _, _)| std::cmp::Reverse(id.0));
        owners.dedup_by_key(|(id, _, _)| *id);
        owners.into_iter().map(|(_, reg, ty)| (reg, ty)).collect()
    }

    pub(super) fn scope_unwind_owners(&self) -> List<(Reg, TypeRef)> {
        self.ordered_unwind_locals(self.ctx.registers.scope_declarations_after(0))
    }

    pub(super) fn retire_loop_locals(&mut self, level: usize, returned: Option<Reg>) {
        let preserved = returned.and_then(|reg| self.ctx.registers.value_uses.fact(reg)).map(|fact| fact.id);
        let owners = self.ordered_unwind_locals(self.ctx.registers.loop_exit_locals(level)
            .filter(|(_, binding)| Some(binding.reg) != returned && Some(binding.binding_id) != preserved));
        for (reg, ty) in owners {
            self.emit_local_drop(reg, Some(&ty));
        }
    }

    pub(super) fn end_local_unwind(&mut self, region: LocalUnwind, owners: List<(Reg, TypeRef)>) {
        self.ctx.unwind_cleanup_depth -= 1;
        self.ctx.emit(Instruction::TryEnd);
        let end = self.ctx.new_label("end_unwind_locals");
        self.ctx.emit_forward_jump(&end, |offset| Instruction::Jmp { offset });
        let start = self.ctx.current_pc();
        if owners.iter().any(|(reg, _)| !region.initialized.contains(reg)) {
            // A later initializer can panic before its local has received a
            // value, also on a subsequent iteration through this lexical block.
            self.ctx.instructions[region.entry] = Instruction::Jmp { offset: start as i32 - region.entry as i32 };
            for (reg, _) in &owners {
                if !region.initialized.contains(reg) { self.ctx.emit(Instruction::LoadUnit { dst: *reg }); }
            }
            self.ctx.emit(Instruction::TryBegin { handler_offset: 2 });
            self.ctx.emit(Instruction::Jmp { offset: region.entry as i32 + 1 - self.ctx.current_pc() as i32 });
        } else {
            self.ctx.instructions[region.entry] = Instruction::TryBegin { handler_offset: start as i32 - region.entry as i32 };
        }
        if let Some((nursery, success)) = region.nursery {
            self.ctx.emit(Instruction::NurseryAwaitAll { nursery, success });
        }
        for (src, ty) in owners {
            let type_ref = self.runtime_member_witness(ty);
            self.ctx.emit(Instruction::DropTyped { src, type_ref });
        }
        if let Some((nursery, _)) = region.nursery {
            self.ctx.emit(Instruction::NurseryExit { nursery });
        }
        self.ctx.emit(Instruction::RethrowException);
        self.ctx.define_label(&end);
    }

    fn emit_parameter_cleanup(&mut self, returned: Option<BindingId>) {
        for (_, binding) in self.ctx.registers.function_exit_bindings() {
            let Some((identity, ty)) = self.ctx.registers.parameter_owners.get(&binding.reg).cloned()
                else { continue };
            if binding.kind != super::RegisterKind::Parameter || identity != binding.binding_id
                || returned == Some(identity) || binding.is_cell || binding.pattern_alias.is_some() {
                continue;
            }
            // As on unwind, only an actual cleanup obligation needs a drop.
            // DropTyped retires even an immediate slot. A reference returned
            // from this frame must still read the slot when Ret stabilizes it
            // before frame pop. Keep all generic and nontrivial obligations.
            if !self.declaration_requires_drop(&ty) {
                continue;
            }
            // Generic parameters carry the selected caller's exact witness.
            // A cleared slot is Unit and typed cleanup is idempotent for it.
            let type_ref = self.runtime_member_witness(ty);
            self.ctx.emit(Instruction::DropTyped { src: binding.reg, type_ref });
        }
    }

    pub(super) fn emit_parameter_return(&mut self, value: Option<Reg>) {
        let returned = value.and_then(|reg| self.ctx.registers.value_uses.fact(reg)).map(|fact| fact.id);
        self.emit_parameter_cleanup(returned);
        self.ctx.emit(match value {
            Some(value) => Instruction::Ret { value },
            None => Instruction::RetV,
        });
    }

    /// Both generic and concrete transfers require the same active declaration.
    /// Borrowed aliases, captured cells and raw views never acquire its ownership.
    /// Instantiated destructor bodies receive the lexical type arguments used
    /// at construction. Native sum producers use the same declared tags and payloads.
    /// An erased heap header only identifies the declaration.
    fn local_drop_declaration(&self, declared: &TypeRef) -> TypeRef {
        self.expand_declared_alias_while(declared.clone(), |alias| {
            alias.drop_fn.is_none()
                && alias.resource_discipline == ResourceDiscipline::Unrestricted
        }).unwrap_or_else(|| declared.clone())
    }

    pub(super) fn emit_local_drop(&mut self, src: Reg, declared: Option<&TypeRef>) {
        let declared = declared.map(|ty| self.local_drop_declaration(ty));
        if let Some(ty) = declared.as_ref()
            && (matches!(ty, TypeRef::Reference { .. } | TypeRef::Tuple(_) | TypeRef::Generic(_)
                | TypeRef::Function { .. } | TypeRef::Rank2Function { .. })
                || ty.fixed_array_parts().is_some() || ty.runtime_array_element().is_some()
                // The builtin List carrier may have no nominal descriptor.
                // Keep the element witness on normal exit just as on unwind.
                // DropRef cannot recover ownership of its Text elements.
                || matches!(ty, TypeRef::Instantiated { base: crate::types::TypeId::LIST, args }
                    if matches!(args.as_slice(), [TypeRef::Concrete(crate::types::TypeId::TEXT)]))
                || matches!(ty, TypeRef::Concrete(base)
                    if crate::drop_plan::builtin_drop_plan(*base).is_some())
                || matches!(ty, TypeRef::Concrete(base) | TypeRef::Instantiated { base, .. }
                    if self.type_by_id(*base).is_some_and(|declaration|
                        (!base.is_builtin() && !base.is_semantic_type())
                        || (*base == crate::types::TypeId::HEAP
                            && matches!(ty, TypeRef::Instantiated { args, .. } if args.len() == 1)
                            && self.declared_runtime_carrier(*base)
                                == Some(verum_common::well_known_types::WellKnownType::Heap))
                        || (*base == crate::types::TypeId::SHARED && declaration.drop_fn.is_some()
                            && matches!(ty, TypeRef::Instantiated { args, .. } if args.len() == 1)
                            && self.declared_runtime_carrier(*base)
                                == Some(verum_common::well_known_types::WellKnownType::Shared))
                        || (*base == crate::types::TypeId::DEQUE && declaration.drop_fn.is_some())
                        || declaration.kind == crate::types::TypeKind::Sum)))
        {
            // Structural owners need their declaration even without explicit
            // Drop glue: a sum's active payload and generic owned fields cannot
            // be recovered from the erased record layout. References retire
            // only their binding slot and leave the referent live. A callable
            // stored across a call still owns the issued environment.
            let type_ref = self.runtime_member_witness(ty.clone());
            self.ctx.emit(Instruction::DropTyped { src, type_ref });
        } else {
            self.ctx.emit(Instruction::DropRef { src });
        }
    }

    /// An observation borrows an existing place. A fresh value owns its storage.
    pub(super) fn observation_owns_temporary(&self, expr: &verum_ast::Expr, reg: Reg) -> bool {
        use verum_ast::{ExprKind, UnOp};
        if self.ctx.registers.is_local_register(reg) { return false; }
        // A block acquires its tail place before exiting its lexical scope.
        // The resulting temporary is independent of that original binding.
        let expr = Self::normalized_place(expr);
        let named = Self::named_place_binding(expr)
            .is_some_and(|name| self.ctx.lookup_var(name).is_some() || self.static_place_slot(name).is_some());
        let projection = !self.is_produced_member_value(expr, None)
            && !self.owns_detached_tuple_member(expr, reg)
            && matches!(&Self::normalized_place(expr).kind,
            ExprKind::Field { .. } | ExprKind::TupleIndex { .. } | ExprKind::Index { .. }
                | ExprKind::Unary { op: UnOp::Deref, .. });
        !named && !projection
    }

    /// A separately evaluated temporary retains cleanup from its source
    /// declaration after the read. Recycling its register cannot retire it.
    pub(super) fn retire_observed_operand(
        &mut self, expr: &verum_ast::Expr, reg: Reg, declared: Option<&TypeRef>,
    ) {
        if self.ctx.registers.is_local_register(reg) { return; }
        if self.observation_owns_temporary(expr, reg) && let Some(declared) = declared {
            self.emit_local_drop(reg, Some(declared));
        }
        self.ctx.free_temp(reg);
    }

    /// Every aggregate takes a declared value: places copy, exclusive names
    /// transfer, and fresh values already own their storage. The concrete store
    /// only chooses a destination; it cannot change that ownership contract.
    pub(super) fn emit_declared_value_store(
        &mut self,
        expr: &verum_ast::Expr,
        value: Reg,
        declared: Option<&TypeRef>,
        store: impl FnOnce(Reg) -> Instruction,
    ) -> super::CodegenResult<()> {
        if let Some(ty) = self.generic_named_place(expr, value) {
            let received = self.emit_generic_value_handoff(value, ty, true);
            self.ctx.emit(store(received));
            self.ctx.free_temp(received);
            return Ok(());
        }
        if self.consumes_named_place(expr, value) {
            match store(value) {
                Instruction::Mov { dst, src } => self.ctx.emit_transferring_value(dst, src),
                instruction => self.ctx.emit_transferring_store(instruction, value),
            }
            return Ok(());
        }
        let received = self.copy_place_if_needed(expr, value, declared)?;
        self.ctx.emit(store(received));
        if received != value { self.ctx.free_temp(received); }
        Ok(())
    }

    /// Receive a value from a selected result edge before its source scope exits.
    pub(super) fn receive_owned_place(
        &mut self, expr: &verum_ast::Expr, value: Reg, declared: Option<&TypeRef>,
        demand: super::ResultDemand,
    ) -> super::CodegenResult<Reg> {
        // The callable exit checks ownership across every live local and defer.
        // Keep an exclusive source visible to that check. A transfer on one
        // branch does not certify the whole function's return.
        if self.consumes_named_place(expr, value) {
            if demand.is_callable_return() { return Ok(value); }
            let received = self.ctx.alloc_temp();
            self.ctx.emit_transferring_value(received, value);
            return Ok(received);
        }
        if demand.is_callable_return() && let Some(ty) = self.generic_named_place(expr, value) {
            // Only the concrete witness can license a copy. A conditional
            // return has no unconditional transfer receipt for an exclusive T.
            return Ok(self.copy_declared_value(value, ty));
        }
        self.copy_place_if_needed(expr, value, declared)
    }

    pub(super) fn copy_place_if_needed(
        &mut self, expr: &verum_ast::Expr, value: Reg, declared: Option<&TypeRef>,
    ) -> super::CodegenResult<Reg> {
        Ok(if let Some(ty) = self.generic_named_place(expr, value) {
            self.emit_generic_value_handoff(value, ty, true)
        } else if self.binds_a_copy_of_a_place(expr, value, declared)? {
            self.copy_place_storage(value, declared, Self::named_place_binding(expr), expr.span)?
        } else { value })
    }

    /// A refinement keeps its predicate in the source signature. Only the
    /// physical copy may use the carrier of that exact, live binding.
    pub(super) fn copy_place_storage(
        &mut self, value: Reg, declared: Option<&TypeRef>, name: Option<&str>, span: verum_ast::Span,
    ) -> super::CodegenResult<Reg> {
        let ty = declared.or_else(|| {
            let (carrier, discipline) = self.named_ownership_carrier(name?, value)?;
            (discipline == ResourceDiscipline::Unrestricted).then_some(carrier)
        }).cloned().ok_or_else(|| super::CodegenError::with_span(
            super::CodegenErrorKind::InvalidSourceSignature(
                "value copy requires its retained source declaration".into(),
            ), span,
        ))?;
        Ok(self.copy_declared_value(value, ty))
    }

    fn copy_declared_value(&mut self, value: Reg, ty: TypeRef) -> Reg {
        // A generic return crosses the frame boundary before its projection
        // can be reduced. Retain the same declaring protocol as the handoff.
        let ty = self.runtime_member_witness(ty);
        let received = self.ctx.alloc_temp();
        self.ctx.emit(Instruction::CloneTyped { dst: received, src: value, type_ref: ty });
        received
    }

    /// Overwriting a live place retires its previous owner only after publishing
    /// the prepared replacement. The declaration selects cleanup; the destination
    /// operations supply storage, never an inferred allocator or runtime type.
    pub(super) fn emit_declared_replacement(
        &mut self,
        value: Reg,
        declared: Option<&TypeRef>,
        read: impl FnOnce(Reg) -> Instruction,
        write: impl FnOnce(Reg) -> Instruction,
    ) -> super::CodegenResult<()> {
        self.retire_displaced_value(declared, |codegen, previous| {
            if let Some(dst) = previous { codegen.ctx.emit(read(dst)); }
            codegen.ctx.emit(write(value));
        })
    }

    pub(super) fn replace_referent(
        &mut self, reference: Reg, value: Reg, declared: Option<&TypeRef>,
    ) -> super::CodegenResult<()> {
        self.retire_displaced_value(declared, |codegen, previous| {
            if let Some(dst) = previous {
                codegen.emit_value_exchange(dst, reference, value);
            } else {
                codegen.ctx.emit(Instruction::DerefMut { ref_reg: reference, value });
            }
        })
    }

    /// Both assignment and the source-level exchange intrinsic address one
    /// initialized slot. Retain its old owner before invoking any cleanup.
    pub(super) fn emit_value_exchange(&mut self, dst: Reg, place: Reg, value: Reg) {
        let mut operands = Default::default();
        for reg in [dst, place, value] { crate::encoding::encode_reg(reg, &mut operands); }
        self.ctx.emit(Instruction::MemExtended {
            sub_op: crate::instruction::MemSubOpcode::Replace as u8, operands,
        });
    }

    fn retire_displaced_value(
        &mut self, declared: Option<&TypeRef>, exchange: impl FnOnce(&mut Self, Option<Reg>),
    ) -> super::CodegenResult<()> {
        let declared = declared.map(|ty| self.local_drop_declaration(ty))
            .ok_or_else(|| super::CodegenError::new(
                super::CodegenErrorKind::InvalidSourceSignature(
                    "replacement requires its destination declaration".into(),
                ),
            ))?;
        let previous = (!crate::drop_plan::has_trivial_cleanup(&declared)).then(|| self.ctx.alloc_temp());
        exchange(self, previous);
        if let Some(previous) = previous {
            self.emit_local_drop(previous, Some(&declared));
            self.ctx.free_temp(previous);
        }
        Ok(())
    }

    fn named_ownership_carrier(&self, name: &str, reg: Reg) -> Maybe<(&TypeRef, ResourceDiscipline)> {
        let binding = self.ctx.lookup_var(name)?;
        if binding.reg != reg || binding.is_cell
            || !matches!(binding.kind, super::RegisterKind::Local | super::RegisterKind::Parameter)
            || self.ctx.reference_bindings.contains(name) || self.ctx.is_raw_pointer(reg) {
            return None;
        }
        let fact = self.ctx.registers.value_uses.active.get(&reg)?;
        if fact.id != binding.binding_id { return None; }
        if binding.pattern_alias.is_some() && fact.retiring_variant_field.is_none() { return None; }
        let carrier = fact.declaration_type.as_ref().or(fact.refinement_storage.as_deref())?;
        (!matches!(carrier, TypeRef::Reference { .. })).then_some((carrier, fact.discipline))
    }

    /// Shorthand fields use the same exact binding contract as expression fields.
    pub(super) fn consumes_named_binding(&self, name: &str, reg: Reg) -> bool {
        self.named_ownership_carrier(name, reg).is_some_and(|(_, discipline)|
            matches!(discipline, ResourceDiscipline::Affine | ResourceDiscipline::Linear)
                || self.takes_final_variant_field(reg))
    }

    fn takes_final_variant_field(&self, reg: Reg) -> bool {
        self.ctx.registers.value_uses.active.get(&reg)
            .and_then(|fact| fact.retiring_variant_field.as_ref()).is_some_and(|field| field.final_use)
    }

    /// A pattern alias has no owned cleanup only when the current binding's
    /// declaration is a reference. Names and recycled registers grant no such
    /// permission; an unresolved alias remains an outstanding obligation.
    fn binding_is_declared_reference(&self, binding: &super::RegisterInfo) -> bool {
        self.ctx.registers.value_uses.active.get(&binding.reg).is_some_and(|fact|
            fact.id == binding.binding_id
                && matches!(fact.declaration_type, Some(TypeRef::Reference { .. })))
    }

    /// Duplication discipline does not describe storage lifetime: an ordinary
    /// copyable value may own Text or invoke Drop. Only the shared primitive
    /// storage plan and an explicit reference establish trivial cleanup here.
    pub(super) fn declaration_requires_drop(&self, declaration: &TypeRef) -> bool {
        !crate::drop_plan::has_trivial_cleanup(&self.local_drop_declaration(declaration))
    }
    /// Emit the exit edge without popping compile-time scopes shared with
    /// the untaken path. A result must survive deferred code that changes a local.
    pub(super) fn emit_lexical_return(
        &mut self, value: Option<Reg>, preserved: Option<Reg>, residual: bool, independent: bool,
        temporary: Option<&TypeRef>,
    ) {
        let returned = value.and_then(|reg| self.ctx.registers.value_uses.fact(reg)).map(|fact| fact.id);
        let joined = self.join_nurseries_on_exit(0, value.zip(temporary));
        let has_defers = self.ctx.has_pending_defers();
        let value = if has_defers {
            value.map(|src| {
                let dst = self.ctx.registers.alloc_fresh();
                self.ctx.emit(Instruction::Mov { dst, src });
                dst
            })
        } else { value };
        let has_owners = independent && self.ctx.registers.value_uses.active.values().any(|fact| {
            fact.ownership_storage().is_some_and(|ty| self.declaration_requires_drop(ty))
        });
        if has_defers || has_owners {
            let mut bindings = self.ctx.registers.function_exit_bindings().into_iter().peekable();
            for level in (0..=self.ctx.registers.scope_level()).rev() {
                if has_defers {
                    for instruction in self.ctx.exit_edge_defers(level, residual) {
                        self.ctx.emit(instruction);
                    }
                }
                while let Some((name, binding)) = bindings.next_if(|(_, b)| b.scope_level == level) {
                    if binding.kind == super::RegisterKind::Parameter
                        || !has_owners || preserved == Some(binding.reg) || binding.is_cell
                        || binding.pattern_alias.is_some() || self.ctx.is_raw_pointer(binding.reg)
                        || self.ctx.current_fn_escaping_vars.contains(name.as_str())
                    {
                        continue;
                    }
                    if let Some(fact) = self.ctx.registers.value_uses.active.get(&binding.reg)
                        && fact.id == binding.binding_id
                        && let Some(ty) = fact.ownership_storage().cloned()
                        && self.declaration_requires_drop(&ty)
                    {
                        self.emit_local_drop(binding.reg, Some(&ty));
                    }
                }
            }
        }
        self.emit_parameter_cleanup(returned);
        self.exit_joined_nurseries(joined);
        self.ctx.emit(match value {
            Some(value) => Instruction::Ret { value },
            None => Instruction::RetV,
        });
    }

    /// A typed invocation checks its complete signature against the actual
    /// callable producer, including caller witnesses. Accept only its own
    /// by-value output, with no later conversion or alternative result edge.
    fn owns_typed_call_result(
        &self, expr: &verum_ast::Expr, source: Reg, index: usize, declared: &TypeRef,
    ) -> bool {
        let verum_ast::ExprKind::Call { args, .. } = &Self::normalized_place(expr).kind else {
            return false;
        };
        let Some(Instruction::CallClosureTyped { dst, args: operands, type_ref, .. }) =
            self.ctx.instructions.get(index) else { return false; };
        let TypeRef::Function { is_async: false, params, return_type, .. } = type_ref else {
            return false;
        };
        let end = self.ctx.instructions.len();
        *dst == source && index + 1 == end && !self.ctx.has_label_in_instruction_range(end, end)
            && self.ctx.registers.emits_owned_parameter_calls
            && params.len() == args.len() && params.len() == usize::from(operands.count)
            && return_type.as_ref() == declared && self.declared_type_in_scope(type_ref)
            && self.parameter_ownership(Some(declared), None)
                .is_ok_and(|ownership| ownership == ParameterOwnership::Value)
            && params.iter().zip(args).all(|(expected, arg)| {
                self.declared_expression_result(arg, None, 0, 0)
                    .is_some_and(|actual| self.same_body_declaration_type(expected, &actual))
            })
    }

    /// Transfer a direct affine local, a fresh aggregate whose stores consumed
    /// their inputs, or the verified result slot of a typed invocation.
    /// Each route discharges remaining lexical locals on this edge.
    /// No native destructor is enabled here.
    pub(super) fn emit_direct_affine_return(
        &mut self,
        expr: &verum_ast::Expr,
        source: Reg,
        capture: ReturnUseCapture,
    ) -> super::CodegenResult<bool> {
        let constrained = |mode| {
            matches!(
                mode,
                ResourceDiscipline::Affine | ResourceDiscipline::Linear
            )
        };
        let declared = self
            .current_return_ast_type
            .as_ref()
            .map(|ast| self.resolve_signature_type_ref(ast, &self.ctx.current_generic_param_ids)).transpose()?;
        let declared_discipline = declared.as_ref().map(|ty| {
            self.return_result_resource_discipline(ty)
        });
        let declared_affine = declared_discipline.is_some_and(constrained);
        let fact = self.ctx.registers.value_uses.active.get(&source);
        // A result declaration is not a consuming event. In particular, a
        // fresh sum/record result must not be rejected merely because one of
        // its possible components is affine. Only a use of an existing named
        // source obligation enters this bounded return handoff.
        let unproved_handoff = capture.unhandled || capture.borrowed_projection;
        if !fact.is_some_and(|fact| constrained(fact.discipline)) && !capture.transferred {
            if !declared_affine || !unproved_handoff { return Ok(false); }
        }
        let bindings = self.ctx.registers.function_exit_bindings();
        let exact_local = bindings.iter().any(|(_, binding)| {
            binding.reg == source && fact.is_some_and(|fact| fact.id == binding.binding_id)
        });
        let direct_local = exact_local && self.consumes_named_place(expr, source);
        // An unrestricted result needs no resource handoff of its own.
        // A consumed argument alone cannot establish a resource-bearing result.
        let supported_temporary = capture.transferred && !unproved_handoff && fact.is_none()
            && (!capture.call_transferred || declared_discipline == Some(ResourceDiscipline::Unrestricted)
                || capture.typed_call.zip(declared.as_ref()).is_some_and(|(index, ty)|
                    self.owns_typed_call_result(expr, source, index, ty)));
        let unsupported = if !direct_local && !supported_temporary {
            Some(verum_common::Text::from("the selected result has no proved ownership handoff"))
        } else if self.ctx.has_pending_defers() {
            Some(verum_common::Text::from("deferred cleanup has no result-preservation contract"))
        } else {
            bindings.iter().find_map(|(name, binding)| {
                if binding.is_cell {
                    Some(format!("captured cell `{name}` has no owned exit contract").into())
                } else if binding.pattern_alias == Some(super::registers::PatternAlias::Explicit)
                    && !self.binding_is_declared_reference(binding) {
                    Some(format!("pattern alias `{name}` has no current reference declaration").into())
                } else if self.ctx.current_fn_escaping_vars.contains(name.as_str()) {
                    Some(format!("escaping binding `{name}` has no proved exit contract").into())
                } else { None }
            })
        };
        if let Some(reason) = unsupported {
            return Err(super::CodegenError::with_span(super::CodegenErrorKind::UnsupportedExpr(
                format!("affine return requires a direct local value or a proved producer handoff: {reason}").into(),
            ), expr.span));
        }

        let returned_fact = fact.cloned();
        let temporary = declared.as_ref().filter(|ty| !direct_local && self.declaration_requires_drop(ty));
        let joined = self.join_nurseries_on_exit(0, Some(source).zip(temporary));
        // Establish the receiving slot first, then consume the original on this
        // CFG edge only. The other edge still owns its untouched local slot.
        let returned = self.ctx.registers.alloc_fresh();
        self.ctx.emit(Instruction::Mov {
            dst: returned,
            src: source,
        });
        self.ctx.clear_transferred_source(source);
        for (_, binding) in bindings {
            // Reuse the existing lexical cleanup policy, keyed by the actual
            // declaration register even when an inner declaration shadows it.
            // Declared parameter owners share this exit inventory with locals.
            if self.ctx.is_raw_pointer(binding.reg) {
                continue;
            }
            if binding.pattern_alias == Some(super::registers::PatternAlias::Scrutinee)
                || self.binding_is_declared_reference(&binding) {
                continue;
            }
            let declared = self.ctx.registers.value_uses.active.get(&binding.reg)
                .and_then(|fact| fact.ownership_storage().cloned());
            self.emit_local_drop(binding.reg, declared.as_ref());
        }
        self.exit_joined_nurseries(joined);
        self.ctx.emit(Instruction::Ret { value: returned });
        // The result is a fresh, unbound slot. Clearing its source has already
        // ended Mov forwarding. Attach the selected local's observation to the
        // actual Ret after any NurseryExit and synthetic TryEnd instructions,
        // without carrying binding facts through arbitrary cleanup code.
        if let Some(fact) = returned_fact {
            self.ctx.registers.value_uses.record(
                self.ctx.instructions.len() - 1, returned, fact, None, ValueUseSite::Return, false,
            );
        }
        Ok(true)
    }

    /// Publish only a supported, resolved source declaration; never a VarTypeKind
    /// or rendered bare-leaf guess. Opaque carrier fallbacks remain unknown.
    pub(super) fn publish_binding_type(&mut self, name: &str, ast: &verum_ast::Type) {
        let Some(ty) = self.source_type_in_current_scope(ast) else {
            // A local callable can carry a universe or dependent application
            // in its result. Retain the declared ABI for ownership only.
            // Erasure is not a semantic witness for generic inference.
            use verum_ast::TypeKind;
            let signature = match &ast.kind {
                TypeKind::PureCallable(inner) => inner.as_ref(),
                _ => ast,
            };
            if let TypeKind::Function { params, return_type, calling_convention: None, .. } = &signature.kind
                && let Some(storage @ TypeRef::Function { .. }) = self.explicit_type_witness(ast, None)
            {
                let discipline = self.value_resource_discipline(&storage);
                if let Some(binding) = self.ctx.lookup_var_mut(name) {
                    if !binding.is_mutable && matches!(return_type.kind, TypeKind::Universe { .. })
                        && matches!(ast.kind, TypeKind::PureCallable(_))
                    {
                        binding.type_family_arity = Some(params.len());
                    }
                    let reg = binding.reg;
                    self.ctx.registers.value_uses.set_refinement_storage(reg, storage, discipline);
                }
            }
            return;
        };
        self.publish_resolved_binding_type(name, &ty);
        // The carrier renders USize/ISize as UInt64/Int64. Keep the declared
        // scalar spelling for a value or a single explicit borrow. Retain the
        // reference qualifier and the binding's full semantic TypeRef.
        let (scalar, reference) = match ty {
            TypeRef::Reference { inner, mutability, tier } if matches!(ast.kind,
                verum_ast::TypeKind::Reference { .. } | verum_ast::TypeKind::CheckedReference { .. }
                    | verum_ast::TypeKind::UnsafeReference { .. }
            ) => (*inner, Some((mutability, tier))),
            other => (other, None),
        };
        if let Some(TypeRef::Concrete(id)) = self.expand_declared_alias(scalar)
            && id.is_numeric()
            && let Some(owner) = self.scalar_source_owner(&Self::render_field_type_name(ast, true), id)
        {
            let declared = match reference {
                Some((access, tier)) => Self::reference_declaration_name(&owner, access, tier),
                None => owner.to_string(),
            };
            self.ctx.variable_type_names.insert(name.to_owned(), declared);
        }
    }

    /// Keep method selection and ownership tied to the same declared binding.
    /// A widened reference must replace the initializer's narrower owner.
    pub(super) fn publish_resolved_binding_type(&mut self, name: &str, ty: &TypeRef) {
        if let Some(declared) = self.declaration_type_name(ty, 0) {
            self.ctx.variable_type_names.insert(name.to_owned(), declared);
        } else {
            self.ctx.variable_type_names.remove(name);
        }
        let discipline = self.value_resource_discipline(ty);
        if let Some(reg) = self.ctx.lookup_var(name).map(|v| v.reg) {
            self.ctx.registers.value_uses.set_type(reg, ty.clone(), discipline);
        }
    }
}

#[cfg(test)]
#[path = "../../tests/codegen/value_use_recorder.rs"]
mod tests;
