//! Preserve a selected List handle while forwarding its mutable local loan.
//! A source-selected method contributes the same concrete call obligation as
//! an ordinary helper. Only an emitted builtin append may use a terminal
//! observation. Neither a selector nor a formal establishes preservation.
use super::{NativeCallAuthority, NativeCallReceipt, ReferenceSite, ReferenceSiteKind};

#[path = "list_inputs.rs"]
mod list_inputs;
use crate::llvm::{
    error::LlvmLoweringError,
    vbc_lowering::instruction_flow::{InstructionFlow, byte_lists::Obligation},
};
use verum_common::{List, Map, Set, well_known_types::WellKnownType};
use verum_llvm::values::{AsValueRef, CallSiteValue, FunctionValue, InstructionValue};
use verum_vbc::{
    Instruction as I, Reg, TypeId, TypeRef, VbcModule,
    module::FunctionDescriptor,
    types::{CbgrTier, TypeKind},
};

/// Imports relocate nominal type IDs. Only their declaration or an
/// unshadowed reserved carrier establishes that this is a List of bytes.
fn byte_list<'a>(module: &VbcModule, formal: &'a TypeRef) -> Option<&'a TypeRef> {
    let value = match formal {
        TypeRef::Reference {
            inner,
            tier: CbgrTier::Tier0,
            ..
        } => inner.as_ref(),
        ty => ty,
    };
    let TypeRef::Instantiated { base, args } = value else {
        return None;
    };
    if !matches!(args.as_slice(), [TypeRef::Concrete(TypeId::U8)]) {
        return None;
    }
    let canonical = if let Some(record) = module.get_type(*base) {
        record.kind == TypeKind::Record
            && record.type_params.len() == 1
            && WellKnownType::from_declaration(
                module.get_string(record.name)?,
                module.get_string(record.origin_module?)?,
            ) == Some(WellKnownType::List)
    } else {
        base.is_list_like()
    };
    canonical.then_some(value)
}

impl crate::llvm::FunctionContext<'_, '_> {
    /// A slot marker cannot authorize any load. It only obliges the late
    /// reference pass to prove the selected representation of this operand.
    pub(in crate::llvm) fn require_list_slot_argument(
        &mut self,
        target: &FunctionDescriptor,
        index: usize,
        register: Reg,
    ) -> crate::llvm::Result<()> {
        if !self.is_ref_param_register(register.0) {
            return Ok(());
        }
        let Some(module) = self.vbc_module() else {
            return Ok(());
        };
        let Some(param) = target.params.get(index) else {
            return Ok(());
        };
        let Some(owner) = byte_list(module, &param.type_ref) else {
            return Ok(());
        };
        // Only the loaded, declared object uses this ABI. A bootstrap
        // carrier and an explicit address parameter cannot establish it.
        if owner != &param.type_ref
            || owner
                .base_type_id()
                .and_then(|id| module.get_type(id))
                .is_none()
        {
            return Ok(());
        }
        let pc = self.current_vbc_instr_idx();
        let declared = target
            .semantic_parameter_types()
            .and_then(|params| params.get(index));
        let exclusive = matches!(declared,
            Some(Some(TypeRef::Reference {
                inner, mutability: verum_vbc::types::Mutability::Mutable,
                tier: CbgrTier::Tier0,
            })) if inner.as_ref() == owner
        );
        if !exclusive
            || self
                .array_storage
                .list_slots
                .insert((pc, index), register)
                .is_some()
        {
            let caller = self.function_name();
            let callee = module.get_string(target.name).unwrap_or("<unnamed>");
            return Err(LlvmLoweringError::UnprovenArrayStorage(format!(
                "{caller} -> {callee}: mutable List slot at VBC instruction {pc} has no unique exclusive parameter {index} (reg=r{}, declared={declared:?})",
                register.0
            ).into()));
        }
        Ok(())
    }
}

impl<'ctx> NativeCallAuthority<'ctx> {
    pub(in crate::llvm) fn require_list_slots(
        &mut self,
        function: FunctionValue<'ctx>,
        slots: Map<(usize, usize), Reg>,
    ) {
        if !slots.is_empty() {
            self.list_slots.push((
                function.get_name().to_string_lossy().as_ref().into(),
                self.next_instance,
                slots,
            ));
        }
    }

    /// Keep these obligations outside the bounded observation tables.
    /// A dropped receipt, replaced function or truncated analysis must not
    /// let an unproved slot escape into an object-consuming callee.
    pub(in crate::llvm) fn verify_list_slots(
        &self,
        calls: &Map<u32, List<(u32, NativeCallReceipt<'ctx>)>>,
        loads: &crate::llvm::return_representation::RecordLoads<'ctx>,
    ) -> crate::llvm::Result<()> {
        if self.list_slots.is_empty() {
            return Ok(());
        }
        // complete_list_inputs can replace the register carrier. Only the
        // exact operand already proved by verify_list_uses can take that path.
        let mut supplied = Set::new();
        for (_, id, uses) in &self.list_uses {
            for item in uses {
                if let Obligation::Forward {
                    pc,
                    index,
                    source,
                    carrier,
                } = *item
                {
                    supplied.insert((*id, pc, index, source, carrier));
                }
            }
        }
        for (name, id, slots) in &self.list_slots {
            let fail = |pc, index| {
                LlvmLoweringError::UnprovenArrayStorage(format!(
                "{name} at VBC instruction {pc}: mutable List slot has no proved object argument {index}"
            ).into())
            };
            let mut edges = Map::new();
            if self
                .bodies
                .get(name)
                .is_some_and(|body| body.instance == *id)
            {
                for edge in calls.get(id).into_iter().flatten() {
                    edges
                        .entry(edge.1.instruction)
                        .and_modify(|unique| *unique = None)
                        .or_insert(Some(edge));
                }
            }
            for (&(pc, index), &source) in slots {
                let (target, receipt) = edges
                    .get(&pc)
                    .copied()
                    .flatten()
                    .ok_or_else(|| fail(pc, index))?;
                let argument = receipt
                    .arguments
                    .get(index)
                    .ok_or_else(|| fail(pc, index))?;
                let carrier = argument.carrier_register().ok_or_else(|| fail(pc, index))?;
                if carrier != source {
                    if !supplied.contains(&(*id, pc, index, source, carrier)) {
                        return Err(fail(pc, index));
                    }
                } else if !loads.proves_argument(receipt, *target, index, source) {
                    return Err(fail(pc, index));
                }
            }
        }
        Ok(())
    }
}
/// The physical descriptor may erase a reference around a heap
/// object. Require the retained semantic mode and the same closed owner.
fn shared_formal(
    selected: &FunctionDescriptor,
    index: usize,
    physical: &TypeRef,
    owner: &TypeRef,
) -> bool {
    let Some(Some(declared)) = selected.semantic_parameter_types().and_then(|p| p.get(index)) else {
        return false;
    };
    matches!(declared, TypeRef::Reference {
        inner,
        mutability: verum_vbc::types::Mutability::Immutable,
        tier: CbgrTier::Tier0,
    } if inner.as_ref() == owner && (physical == owner || physical == declared))
}

/// This receipt must be an instance call with the very same selected
/// declaration and witness. Never use the spelling of a collection member
/// as a substitute for the called body.
fn receiver_matches(
    module: &VbcModule,
    caller: &FunctionDescriptor,
    pc: usize,
    source: Reg,
    selected: &FunctionDescriptor,
    owner: &TypeRef,
) -> Option<()> {
    let instructions = caller.instructions.as_deref()?;
    let I::CallM {
        receiver,
        method_id,
        args,
        ..
    } = instructions.get(pc)?
    else {
        return None;
    };
    if *receiver != source
        || selected.params.len() != usize::from(args.count) + 1
        || selected.source_receiver.as_ref() != Some(owner)
        || selected.source_signature.is_none()
        || module.get_string(selected.params.first()?.name)? != "self"
    {
        return None;
    }
    let I::SetCallWitness { type_args } = instructions.get(pc.checked_sub(1)?)? else {
        return None;
    };
    let (generic, arguments) = module
        .witnessed_source_method(verum_vbc::StringId(*method_id), args.count, type_args)
        .ok()??;
    (module.specialized_function_id(generic, &arguments)? == selected.id).then_some(())
}

/// Evidence captured before reference adaptation. Glue has no VBC return
/// register and several physical calls may originate at one VBC instruction.
pub(in crate::llvm) struct OwnedListDrop<'ctx> {
    caller: u32,
    instruction: usize,
    target: u32,
    owner: verum_vbc::TypeId,
    site: InstructionValue<'ctx>,
    argument: usize,
}

fn follow(
    module: &VbcModule,
    selected: &FunctionDescriptor,
    index: usize,
    receiver: bool,
    budget: &mut usize,
    fail: impl Fn(&str) -> LlvmLoweringError,
) -> crate::llvm::Result<Set<Obligation>> {
    let instructions = selected
        .instructions
        .as_deref()
        .ok_or_else(|| fail("no decoded instructions"))?;
    if instructions.is_empty() || instructions.len() > 4096 {
        return Err(fail("body size"));
    }
    *budget = budget
        .checked_sub(instructions.len())
        .ok_or_else(|| fail("proof limit"))?;
    let read = verum_vbc::instruction::MemSubOpcode::ListStorageRead.to_byte();
    let reads_storage = instructions
        .iter()
        .any(|op| matches!(op, I::MemExtended { sub_op, .. } if *sub_op == read));
    if reads_storage && selected.return_type != TypeRef::Concrete(TypeId::U8) {
        return Err(fail("unproven byte storage read result"));
    }
    InstructionFlow::build(module, instructions)?
        .forwarded_list_uses(instructions, Reg(index as u16), receiver)?
        .ok_or_else(|| fail("replacement or unsupported use in selected body"))
}

impl<'ctx> NativeCallAuthority<'ctx> {
    /// Bind these receipts to the actual live body and operand before any
    /// adaptation. A missing observation cannot cover another physical use.
    pub(in crate::llvm) fn owned_list_drops(
        &self,
        sites: &Map<u32, List<ReferenceSite<'ctx>>>,
    ) -> List<OwnedListDrop<'ctx>> {
        if !self.list_uses.iter().any(|(_, _, uses)| {
            uses.iter().any(|item| {
                matches!(
                    item,
                    Obligation::Receiver { .. } | Obligation::Forward { .. }
                        | Obligation::SharedForward { .. }
                )
            })
        }) {
            return List::new();
        }
        let mut drops = List::new();
        for (&caller, observed) in sites {
            for site in observed {
                let ReferenceSiteKind::OwnedByteListDrop { owner, target } = site.kind else {
                    continue;
                };
                let Some(anchor) = site.anchor else {
                    continue;
                };
                let Ok(call) = CallSiteValue::try_from(anchor) else {
                    continue;
                };
                let Some(function) = call.get_called_fn_value() else {
                    continue;
                };
                let Some(body) = self.bodies.get(&verum_common::Text::from(
                    function.get_name().to_string_lossy().as_ref(),
                )) else {
                    continue;
                };
                let first = verum_llvm::attributes::AttributeLoc::Param(0);
                if body.declaration != target
                    || body.function != function
                    || function.count_params() != 1
                    || call.count_arguments() != 1
                    || call.get_call_convention() != function.get_call_conventions()
                    || function.count_attributes(first) != 0
                    || !call.attributes(first).is_empty()
                {
                    continue;
                }
                if let Some(argument) = anchor.get_operand(0).and_then(|operand| operand.value()) {
                    drops.push(OwnedListDrop {
                        caller,
                        instruction: site.instruction,
                        target: body.instance,
                        owner,
                        site: anchor,
                        argument: argument.as_value_ref() as usize,
                    });
                }
            }
        }
        drops
    }

    pub(in crate::llvm) fn require_list_uses(
        &mut self,
        function: FunctionValue<'ctx>,
        uses: Set<Obligation>,
    ) {
        if !uses.is_empty() {
            let name = function.get_name().to_string_lossy().as_ref().into();
            self.list_uses.push((name, self.next_instance, uses));
        }
    }

    /// A callee may retain the old *value* without gaining access to
    /// future contents of its register. Validate the physical cell after
    /// argument adaptations. A direct load/store is the only use that
    /// cannot expose the cell's address. Never follow a stale anchor.
    pub(in crate::llvm) fn private_call_slot(
        function: FunctionValue<'ctx>,
        sites: &[ReferenceSite<'ctx>],
        pc: usize,
        register: Reg,
        budget: &mut usize,
    ) -> Result<(), &'static str> {
        use verum_llvm::values::{AnyValueEnum, BasicValue, BasicValueEnum, InstructionOpcode as Op};
        let mut charge = |n| {
            *budget = budget.checked_sub(n).ok_or("call input observation limit")?;
            Ok::<_, &'static str>(())
        };
        charge(sites.len())?;
        let mut matches = sites.iter().filter(|site| {
            site.instruction == pc && site.kind == ReferenceSiteKind::CallInputSlot(register.0)
        });
        let anchor = matches.next().and_then(|site| site.anchor).ok_or("missing call input slot")?;
        if matches.next().is_some() {
            return Err("ambiguous call input slot");
        }
        let entry = function.get_first_basic_block().ok_or("missing entry")?;
        let mut instructions = entry.get_instructions();
        let slot = loop {
            charge(1)?;
            let inst = instructions.next().ok_or("stale call input slot")?;
            if inst.as_value_ref() == anchor.as_value_ref() {
                break inst;
            }
        };
        if slot.get_opcode() != Op::Alloca {
            return Err("receiver is not a local slot");
        }
        let (mut read, mut written) = (false, false);
        let mut usage = slot.get_first_use();
        while let Some(u) = usage {
            charge(1)?;
            let user = match u.get_user() {
                AnyValueEnum::InstructionValue(inst) => inst,
                value => BasicValueEnum::try_from(value).ok()
                    .and_then(|value| value.as_instruction_value())
                    .ok_or("unknown call input slot use")?,
            };
            if user.get_parent().and_then(|block| block.get_parent()) != Some(function) {
                return Err("foreign call input slot use");
            }
            let operand = |index| user.get_operand(index).and_then(|op| op.value())
                .map(|value| value.as_value_ref());
            let address = Some(slot.as_value_ref());
            match user.get_opcode() {
                Op::Load if user.get_volatile().ok() == Some(false)
                    && operand(0) == address => read = true,
                Op::Store if user.get_volatile().ok() == Some(false)
                    && operand(1) == address && operand(0).is_some() && operand(0) != address => written = true,
                _ => return Err("call input slot address exposed"),
            }
            usage = u.get_next_use();
        }
        (read && written).then_some(()).ok_or("incomplete call input slot")
    }

    pub(in crate::llvm) fn verify_list_uses(
        &self,
        module: &VbcModule,
        calls: &Map<u32, List<(u32, NativeCallReceipt<'ctx>)>>,
        drops: List<OwnedListDrop<'ctx>>,
        sites: &Map<u32, List<ReferenceSite<'ctx>>>,
    ) -> crate::llvm::Result<()> {
        if self.list_uses.is_empty() {
            return Ok(());
        }
        let by_instance: Map<_, _> = self
            .bodies
            .values()
            .map(|body| (body.instance, body))
            .collect();
        let fail = || {
            LlvmLoweringError::UnprovenArrayStorage(
                "mutable List slot has no selected preservation proof".into(),
            )
        };
        let mut pending = List::new();
        for (name, id, uses) in &self.list_uses {
            if !calls.contains_key(id)
                || !self
                    .bodies
                    .get(name)
                    .is_some_and(|body| body.instance == *id)
            {
                return Err(fail());
            }
            pending.push((*id, uses.clone()));
        }
        // Index each actual edge once. Duplicate native sites for a VBC
        // call are ambiguous, so leave their entry without authority.
        let mut edges = Map::new();
        for (&caller, outgoing) in calls {
            for edge in outgoing {
                edges
                    .entry((caller, edge.1.instruction))
                    .and_modify(|unique| *unique = None)
                    .or_insert(Some(edge));
            }
        }
        let mut checked = Set::new();
        let mut covered = Set::new();
        let mut budget = 65_536usize;
        let mut observation_budget = 262_144usize;
        let mut users = Map::<_, Set<_>>::new();
        // The source destruction path may share private storage helpers
        // with a live loan. It enters those helpers with a consumed object,
        // not a loan that can establish the caller's later List accesses.
        let mut retired = Set::new();
        for drop in drops {
            let body = by_instance.get(&drop.target).ok_or_else(fail)?;
            let selected = module.get_function(body.declaration).ok_or_else(fail)?;
            let formal = selected.params.first().ok_or_else(fail)?;
            let owner = byte_list(module, &formal.type_ref).ok_or_else(fail)?;
            let call = CallSiteValue::try_from(drop.site).map_err(|_| fail())?;
            if drop.site.get_parent().and_then(|block| block.get_parent())
                != Some(by_instance.get(&drop.caller).ok_or_else(fail)?.function)
                || call.get_called_fn_value() != Some(body.function)
                || drop
                    .site
                    .get_operand(0)
                    .and_then(|op| op.value())
                    .map(|arg| arg.as_value_ref() as usize)
                    != Some(drop.argument)
                || selected.id != body.declaration
                || !selected.has_source_body
                || selected.is_generic
                || !selected.type_params.is_empty()
                || selected.params.len() != 1
                || owner.base_type_id() != Some(drop.owner)
                || selected.source_receiver.as_ref() != Some(owner)
                || !matches!(
                    formal.type_ref,
                    TypeRef::Reference {
                        mutability: verum_vbc::types::Mutability::Mutable,
                        ..
                    }
                )
            {
                return Err(fail());
            }
            retired.insert((drop.caller, drop.instruction, drop.owner));
            users
                .entry(drop.target)
                .or_default()
                .insert(drop.site.as_value_ref() as usize);
            if checked.insert((drop.target, 0, true)) {
                let uses = follow(module, selected, 0, true, &mut budget, |why| {
                    LlvmLoweringError::UnprovenArrayStorage(
                        format!(
                            "{}: unsupported List destruction ({why})",
                            body.function.get_name().to_string_lossy()
                        )
                        .into(),
                    )
                })?;
                pending.push((drop.target, uses));
            }
        }
        while let Some((id, uses)) = pending.pop() {
            let body = by_instance.get(&id).ok_or_else(fail)?;
            for use_site in uses {
                let (pc, kind) = match use_site {
                    Obligation::Retire(pc, root, owner) => {
                        let op = module.get_function(body.declaration)
                            .and_then(|f| f.instructions.as_deref())
                            .and_then(|ops| ops.get(pc));
                        if !matches!(op, Some(I::DropTyped { src, type_ref })
                            if *src == root && type_ref.base_type_id() == Some(owner)
                                && byte_list(module, type_ref) == Some(type_ref))
                            || !retired.contains(&(id, pc, owner))
                        {
                            return Err(LlvmLoweringError::UnprovenArrayStorage(format!(
                                "{} at VBC instruction {pc}: unverified byte List retirement",
                                body.function.get_name().to_string_lossy()).into()));
                        }
                        continue;
                    }
                    Obligation::Slot(pc, dst) => (pc, Some(ReferenceSiteKind::SlotOutput(dst.0))),
                    Obligation::ValueInput(pc, reg) => {
                        (pc, Some(ReferenceSiteKind::ValueInput(reg.0)))
                    }
                    Obligation::SharedObject(pc, dst, src) => (
                        pc,
                        Some(ReferenceSiteKind::SharedObjectWord {
                            register: dst.0,
                            source: src.0,
                        }),
                    ),
                    Obligation::Object(pc, dst, src) => (
                        pc,
                        Some(ReferenceSiteKind::PassthroughOutput {
                            register: dst.0,
                            source: src.0,
                        }),
                    ),
                    Obligation::PriorReceiver(pc, receiver) => (
                        pc,
                        Some(ReferenceSiteKind::ListSlotAppend(receiver.0, true)),
                    ),
                    Obligation::Receiver {
                        pc, source, slot, ..
                    } if !edges.contains_key(&(id, pc)) => {
                        (pc, Some(ReferenceSiteKind::ListSlotAppend(source.0, slot)))
                    }
                    Obligation::Receiver { pc, .. } | Obligation::Forward { pc, .. }
                    | Obligation::SharedForward { pc, .. } => (pc, None),
                };
                let fail = |why: &str| {
                    LlvmLoweringError::UnprovenArrayStorage(format!(
                    "{} at VBC instruction {pc}: mutable List slot has no selected preservation proof ({why})",
                    body.function.get_name().to_string_lossy()).into())
                };
                if let Some(kind) = kind {
                    observation_budget = observation_budget
                        .checked_sub(body.reference_sites.len())
                        .ok_or_else(|| fail("observation limit"))?;
                    if !body
                        .reference_sites
                        .iter()
                        .any(|site| site.instruction == pc && site.kind == kind)
                    {
                        if let Obligation::PriorReceiver(_, reg) = use_site {
                            let op = module.get_function(body.declaration)
                                .and_then(|f| f.instructions.as_deref())
                                .and_then(|ops| ops.get(pc));
                            if !matches!(op, Some(I::CallM { receiver, .. }) if *receiver == reg) {
                                return Err(fail("wrong prior receiver"));
                            }
                            let recorded = sites.get(&id).ok_or_else(|| fail("missing body"))?;
                            Self::private_call_slot(
                                body.function, recorded, pc, reg, &mut observation_budget,
                            ).map_err(fail)?;
                            continue;
                        }
                        return Err(fail("missing producer or builtin observation"));
                    }
                    continue;
                }
                let (index, reg, receiver) = match use_site {
                    Obligation::SharedForward { index, source, .. } => (index, source, None),
                    Obligation::Forward { index, carrier, .. } => (index, carrier, None),
                    Obligation::Receiver {
                        source, carrier, ..
                    } => (0, carrier, Some(source)),
                    _ => return Err(fail("invalid obligation")),
                };
                let (target, receipt) = edges
                    .get(&(id, pc))
                    .copied()
                    .flatten()
                    .ok_or_else(|| fail("no unique selected edge"))?;
                let argument = receipt
                    .arguments
                    .get(index)
                    .ok_or_else(|| fail("missing argument"))?;
                if argument.carrier_register() != Some(reg) {
                    return Err(fail("argument carrier changed"));
                }
                // SAFETY: this call was resolved from the sealed live body.
                // Reference adaptation may change its operands but keeps the call.
                let current = unsafe { InstructionValue::new(receipt.call.as_value_ref()) };
                if current
                    .get_operand(index as u32)
                    .and_then(|op| op.value())
                    .map(|op| op.as_value_ref())
                    != Some(argument.value.as_value_ref())
                {
                    return Err(fail("adapted native operand"));
                }
                let target_body = by_instance
                    .get(target)
                    .ok_or_else(|| fail("missing selected body"))?;
                let selected = module
                    .get_function(target_body.declaration)
                    .ok_or_else(|| fail("missing declaration"))?;
                let formal = &selected
                    .params
                    .get(index)
                    .ok_or_else(|| fail("missing formal"))?
                    .type_ref;
                let owner =
                    byte_list(module, formal).ok_or_else(|| fail("not a declared byte List"))?;
                if matches!(use_site, Obligation::SharedForward { .. })
                    && !shared_formal(selected, index, formal, owner)
                {
                    return Err(fail("shared object requires an immutable List reference"));
                }
                if let Some(source) = receiver {
                    let caller = module
                        .get_function(body.declaration)
                        .ok_or_else(|| fail("missing caller"))?;
                    receiver_matches(module, caller, pc, source, selected, owner)
                        .ok_or_else(|| fail("unproven instance specialization"))?;
                }
                if selected.id != target_body.declaration
                    || !selected.has_source_body
                    || selected.is_generic
                    || !selected.type_params.is_empty()
                    || selected.params.len() != receipt.arguments.len()
                {
                    return Err(fail("open or unselected body"));
                }
                covered.insert((id, pc, index));
                if !checked.insert((*target, index, receiver.is_some())) {
                    continue;
                }
                let uses = follow(
                    module,
                    selected,
                    index,
                    receiver.is_some(),
                    &mut budget,
                    fail,
                )?;
                pending.push((*target, uses));
            }
        }
        let mut required = Map::<_, Set<_>>::new();
        for (target, index, _) in checked {
            required.entry(target).or_default().insert(index);
        }
        // Do not mix revised object arguments with a raw slot from another
        // caller, an indirect call, or a callable missing its receipt.
        for (&caller, edges) in calls {
            for (target, receipt) in edges {
                let Some(indices) = required.get(target) else {
                    continue;
                };
                if indices
                    .iter()
                    .any(|index| !covered.contains(&(caller, receipt.instruction, *index)))
                {
                    let body = by_instance.get(&caller).ok_or_else(fail)?;
                    let selected = by_instance.get(target).ok_or_else(fail)?;
                    return Err(LlvmLoweringError::UnprovenArrayStorage(format!(
                        "{} at VBC instruction {}: mutable List slot reaches {} through an unproved incoming argument",
                        body.function.get_name().to_string_lossy(),receipt.instruction,selected.function.get_name().to_string_lossy()).into()));
                }
                users
                    .entry(*target)
                    .or_default()
                    .insert(receipt.call.as_value_ref() as usize);
            }
        }
        for (id, actual) in users {
            let body = by_instance.get(&id).ok_or_else(fail)?;
            if !crate::llvm::return_representation::all_uses_are_calls(body.function, &actual) {
                return Err(LlvmLoweringError::UnprovenArrayStorage(
                    format!(
                        "{}: mutable List slot has an unrecorded or indirect caller",
                        body.function.get_name().to_string_lossy()
                    )
                    .into(),
                ));
            }
        }
        Ok(())
    }
}
