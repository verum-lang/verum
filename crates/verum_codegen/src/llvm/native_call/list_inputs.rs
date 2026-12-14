//! Recover independent local producers of a shared List argument. Reachability
//! only chooses candidates. No declaration, selector or graph path alone gives
//! an argument an object representation.
use super::{NativeCallAuthority, NativeCallReceipt, ReferenceSite, ReferenceSiteKind, byte_list};
use crate::llvm::{
    Result,
    error::{BuildExt, LlvmLoweringError},
    native_call::ArgumentView,
    vbc_lowering::instruction_flow::{InstructionFlow, byte_lists::Obligation},
};
use verum_common::{List, Map, Set};
use verum_llvm::{
    context::Context,
    module::Module,
    values::{
        AsValueRef, BasicValueEnum, FunctionValue, InstructionOpcode, InstructionValue,
        PointerValue,
    },
};
use verum_vbc::{Instruction as I, Reg, VbcModule, instruction::MemSubOpcode};

fn edge(item: &Obligation) -> Option<(usize, usize, Reg, Reg)> {
    match *item {
        Obligation::SharedForward { pc, index, source } => Some((pc, index, source, source)),
        Obligation::Forward {
            pc,
            index,
            source,
            carrier,
        } => Some((pc, index, source, carrier)),
        Obligation::Receiver {
            pc,
            source,
            carrier,
            ..
        } => Some((pc, 0, source, carrier)),
        _ => None,
    }
}

// Expand each selected body at most once. Unknown and
// indirect users are never removed from the subsequent physical-use check.
fn closure(seeds: List<u32>, adjacent: Map<u32, List<u32>>) -> Set<u32> {
    let mut pending = seeds;
    let mut found = Set::new();
    while let Some(id) = pending.pop() {
        if found.insert(id)
            && let Some(next) = adjacent.get(&id)
        {
            pending.extend(next.iter().copied());
        }
    }
    found
}

fn local_cell<'ctx>(
    context: &'ctx Context,
    function: FunctionValue<'ctx>,
    body: &[I],
    root: Reg,
    uses: &Set<Obligation>,
    observed: &[ReferenceSite<'ctx>],
) -> Option<PointerValue<'ctx>> {
    let mut slots = Map::new();
    for site in observed {
        if let ReferenceSiteKind::SlotOutput(dst) = site.kind {
            slots
                .entry((site.instruction, Reg(dst)))
                .and_modify(|slot| *slot = None)
                .or_insert(site.anchor);
        }
    }
    let mut cell = None;
    for item in uses {
        let Obligation::Slot(pc, reg) = *item else {
            continue;
        };
        if !matches!(body.get(pc), Some(I::RefLocal { src, dst }) if *src == root && *dst == reg) {
            return None;
        }
        let anchor = (*slots.get(&(pc, reg))?)?;
        if anchor.get_opcode() != InstructionOpcode::Alloca
            || anchor.get_allocated_type().ok() != Some(context.i64_type().into())
            || anchor.get_parent() != function.get_first_basic_block()
        {
            return None;
        }
        let ptr = PointerValue::try_from(anchor).ok()?;
        if ptr.get_type().get_address_space() != verum_llvm::AddressSpace::default()
            || cell.replace(ptr).is_some_and(|prev| prev != ptr)
        {
            return None;
        }
    }
    cell
}

/// Only the actual, unadapted call operand named by the loan can change.
/// Reload through the original local cell, whose address never escapes into
/// a different calling convention. Keep the source site for the final audit.
fn supply_object<'ctx>(
    context: &'ctx Context,
    builder: &verum_llvm::builder::Builder<'ctx>,
    receipt: &mut NativeCallReceipt<'ctx>,
    index: usize,
    source: Reg,
    root: Reg,
    slot: PointerValue<'ctx>,
) -> Result<bool> {
    let Some(argument) = receipt.arguments.get_mut(index) else {
        return Ok(false);
    };
    if argument.carrier_register() != Some(source) {
        return Ok(false);
    }
    // SAFETY: this is the same live call from discard_stale;
    // no instruction has yet been removed during this phase.
    let call = unsafe { InstructionValue::new(receipt.call.as_value_ref()) };
    let Some(old) = call.get_operand(index as u32).and_then(|arg| arg.value()) else {
        return Ok(false);
    };
    if old.as_value_ref() != argument.value.as_value_ref() {
        return Ok(false);
    }
    let pointer = match old {
        BasicValueEnum::IntValue(_) => None,
        BasicValueEnum::PointerValue(ptr)
            if ptr.get_type().get_address_space() == verum_llvm::AddressSpace::default() =>
        {
            Some(ptr.get_type())
        }
        _ => return Ok(false),
    };
    builder.position_before(&call);
    let word = builder
        .build_load(context.i64_type(), slot, "list_owner")
        .or_llvm_err()?;
    let actual = if let Some(ty) = pointer {
        builder
            .build_int_to_ptr(word.into_int_value(), ty, "list_argument")
            .or_llvm_err()?
            .into()
    } else {
        word
    };
    if !call.set_operand(index as u32, actual) {
        return Err(LlvmLoweringError::internal(
            "selected List argument disappeared",
        ));
    }
    argument.value = actual.into();
    argument.view = ArgumentView::Register(root.0);
    Ok(true)
}

impl<'ctx> NativeCallAuthority<'ctx> {
    /// This runs on the sealed graph, before ordinary reference adaptation.
    /// Read the actual alloca first, then record the selected register word.
    /// Every replacement remains subject to verify_list_uses after adaptation.
    pub(in crate::llvm) fn complete_list_inputs(
        &mut self,
        context: &'ctx Context,
        llvm: &Module<'ctx>,
        module: &VbcModule,
        sites: &Map<u32, List<ReferenceSite<'ctx>>>,
        calls: &mut Map<u32, List<(u32, NativeCallReceipt<'ctx>)>>,
    ) -> Result<()> {
        if self.list_uses.is_empty()
            || !(crate::llvm::target_triple::target_is_x86_64(llvm)
                || crate::llvm::target_triple::target_is_aarch64(llvm))
        {
            return Ok(());
        }
        let mut seeds = List::new();
        let mut initial = Set::new();
        for (_, caller, uses) in &self.list_uses {
            initial.insert(*caller);
            let pcs: Set<_> = uses.iter().filter_map(edge).map(|info| info.0).collect();
            for (target, receipt) in calls.get(caller).into_iter().flatten() {
                if pcs.contains(&receipt.instruction) {
                    seeds.push(*target);
                }
            }
        }
        if seeds.is_empty() {
            return Ok(());
        }
        // The bootstrap sequence carrier has no nominal List declaration.
        // Its representation cannot choose a late adaptation for a different
        // caller. Require the linked declaration at this precise parameter.
        let mut eligible = Map::<u32, Set<usize>>::new();
        for body in self.bodies.values() {
            let Some(f) = module.get_function(body.declaration) else {
                continue;
            };
            for (index, formal) in f.params.iter().enumerate() {
                if byte_list(module, &formal.type_ref)
                    .and_then(|owner| module.get_type(owner.base_type_id()?))
                    .is_some()
                {
                    eligible.entry(body.instance).or_default().insert(index);
                }
            }
        }
        let mut neighbors = Map::<_, List<_>>::new();
        for (&caller, outgoing) in calls.iter() {
            for (target, _) in outgoing {
                if eligible.contains_key(target) {
                    neighbors.entry(caller).or_default().push(*target);
                    neighbors.entry(*target).or_default().push(caller);
                }
            }
        }
        // A newly reached caller may forward the loan to a sibling
        // consumer, which may have other callers of its own. Compute
        // the connected component before adapting any argument. Edges
        // select candidates only. Every operand still needs its own proof.
        let needed = closure(seeds, neighbors);
        let mut budget = 65_536usize;
        let mut direct_budget = 65_536usize;
        let builder = context.create_builder();
        let mut callers: List<_> = self
            .bodies
            .iter()
            .filter(|(_, body)| needed.contains(&body.instance))
            .collect();
        callers.sort_unstable_by_key(|(_, body)| body.instance);
        for (name, selected) in callers {
            let id = selected.instance;
            let Some(instructions) = module
                .get_function(selected.declaration)
                .and_then(|f| f.instructions.as_deref())
            else {
                continue;
            };
            let allocation = MemSubOpcode::NewByteList.to_byte();
            if instructions.len() > 4096
                || !instructions
                    .iter()
                    .any(|op| matches!(op, I::MemExtended { sub_op, .. } if *sub_op == allocation))
            {
                continue;
            }
            let Some(observed) = sites.get(&id) else {
                continue;
            };
            let Some(outgoing) = calls.get_mut(&id) else {
                continue;
            };
            let mut positions = Map::new();
            for (index, (_, receipt)) in outgoing.iter().enumerate() {
                positions
                    .entry(receipt.instruction)
                    .and_modify(|site| *site = None)
                    .or_insert(Some(index));
            }
            let flow = InstructionFlow::build(module, instructions)?;
            let mut direct = Map::<Reg, Set<usize>>::new();
            for (target, receipt) in outgoing.iter() {
                let pc = receipt.instruction;
                if eligible.get(target).is_some_and(|params| params.contains(&0))
                    && let Some(I::CallM { receiver, .. }) = instructions.get(pc)
                {
                    direct.entry(*receiver).or_default().insert(pc);
                }
            }
            if !direct.is_empty() {
                let uses = flow.owned_list_receivers(instructions, &direct, &mut direct_budget)?;
                if !uses.is_empty() {
                    self.list_uses.push((name.clone(), id, uses));
                }
            }
            if initial.contains(&id) {
                continue;
            }
            for (root, uses) in flow.local_list_loans(instructions, &mut budget)? {
                let slot = local_cell(
                    context,
                    selected.function,
                    instructions,
                    root,
                    &uses,
                    observed,
                );
                let mut required = false;
                for (pc, index, source, carrier) in uses.iter().filter_map(edge) {
                    let Some(&Some(pos)) = positions.get(&pc) else {
                        continue;
                    };
                    let (target, receipt) = &mut outgoing[pos];
                    if !needed.contains(target)
                        || source == root
                        || !eligible
                            .get(target)
                            .is_some_and(|indices| indices.contains(&index))
                    {
                        continue;
                    }
                    // A shared borrow already passes the object word. Its
                    // observation and formal are checked on the sealed graph.
                    if source == carrier {
                        required = true;
                        continue;
                    }
                    let Some(slot) = slot.filter(|_| root == carrier) else {
                        continue;
                    };
                    required |=
                        supply_object(context, &builder, receipt, index, source, root, slot)?;
                }
                if required {
                    self.list_uses.push((name.clone(), id, uses));
                }
            }
        }
        Ok(())
    }
}
