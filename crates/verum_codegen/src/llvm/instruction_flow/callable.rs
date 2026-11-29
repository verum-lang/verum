//! Reaching callable formations, ownership and indexed argument places. Every
//! owned formation and copy requires the emitter's actual environment receipt.
use super::{Edges, InstructionFlow};
use crate::llvm::Result;
use smallvec::{SmallVec, smallvec};
use verum_common::{List, Map, Set};
use verum_vbc::{
    FunctionId, Instruction as I, Reg, VbcModule,
    copy_plan::{self, CopyNode, NodeId},
};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(in crate::llvm) enum Origin { Declaration(u32), Formation(usize), Input(u16), IndexedPlace }
type Producers = SmallVec<[Origin; 1]>;
type Declarations = Map<Reg, Producers>;

pub(in crate::llvm) type CallableInputs = Map<(usize, Reg), Producers>;

fn copied_register(facts: &mut Declarations, dst: Reg, src: Reg) {
    let producer = facts.get(&src).cloned();
    facts.remove(&dst);
    if let Some(producer) = producer {
        facts.insert(dst, producer);
    }
}

/// Moves alias the same owner. A checked clone has its own retain, so it
/// survives consumption of the original even though both point at the same
/// environment. Capture-free unowned declarations need no lifetime receipt.
fn release_aliases(facts: &mut Declarations, consumed: impl Iterator<Item = Reg>) {
    let released: Set<_> = consumed.filter_map(|reg| facts.get(&reg)).flatten()
        .filter(|origin| matches!(origin, Origin::Formation(_) | Origin::Input(_)))
        .copied().collect();
    if !released.is_empty() {
        facts.retain(|_, origins| !origins.iter().any(|origin| released.contains(origin)));
    }
}

fn record_copy(facts: &mut Declarations, pc: usize, dst: Reg, src: Reg) {
    copied_register(facts, dst, src);
    if let Some(origins) = facts.get_mut(&dst)
        && matches!(origins.as_slice(), [Origin::Formation(_) | Origin::Input(_)]) {
        *origins = smallvec![Origin::Formation(pc)];
    }
}

/// Only a slot whose address has never been published is independent of
/// writes in another frame. A callee can keep a reference across later
/// assignments to the same slot.
fn borrowed_slot(instruction: &I) -> Option<Reg> {
    match instruction {
        I::Ref { src, .. }
        | I::RefMut { src, .. }
        | I::RefLocal { src, .. }
        | I::RefObj { src, .. }
        | I::RefChecked { src, .. }
        | I::RefUnsafe { src, .. } => Some(*src),
        _ => None,
    }
}

fn transfer(
    module: &VbcModule,
    instruction: &I,
    pc: usize,
    exposed: &Set<Reg>,
    facts: &mut Declarations,
    fresh_record: &mut Option<(Reg, u32)>,
) {
    // Initializing a field of this block's new allocation cannot modify an
    // existing callable. Keep its extent only while the isolated allocation
    // and its local address are known. A call, an alias or a join ends it.
    match instruction {
        I::New { dst, field_count, .. } => {
            *fresh_record = (!exposed.contains(dst)).then_some((*dst, *field_count));
            facts.remove(dst);
            return;
        }
        I::SetF { obj, field_idx, .. }
            if fresh_record.is_some_and(|(reg, count)| reg == *obj && *field_idx < count) =>
        {
            return;
        }
        I::LoadI { dst, .. } | I::LoadSmallI { dst, .. } | I::LoadK { dst, .. }
        | I::LoadT { dst, .. } | I::LoadF { dst, .. } | I::LoadTrue { dst }
        | I::LoadFalse { dst } | I::LoadUnit { dst }
            if fresh_record.is_some_and(|(reg, _)| reg != *dst) => {}
        _ => *fresh_record = None,
    }
    match instruction {
        I::NewClosure {
            dst,
            func_id,
            captures,
            owns_captures,
            capture_types,
            lexical_types,
        } => {
            facts.remove(dst);
            if captures.is_empty()
                && !owns_captures
                && lexical_types.is_empty()
                && capture_types.as_ref().is_none_or(|types| types.is_empty())
                && *func_id != i32::MAX as u32
            {
                // The same linked ID as NewClosure. Unresolved name-only stubs
                // carry no inter-block proof. The emitter checks both body
                // conventions before actually forming or calling this value.
                let linked = module.resolve_band_id(*func_id).or_else(|| {
                    (!verum_vbc::stub_ranges::is_stub_id(*func_id)
                        && !verum_vbc::stub_ranges::is_xmod_name_reference(*func_id))
                    .then_some(FunctionId(*func_id))
                });
                if let Some(id) = linked
                    && let Some(declaration) = module.get_function(id)
                    && declaration.id == id
                    && declaration.type_params.is_empty()
                    && declaration.validate_closure_environment(0).is_ok()
                {
                    facts.insert(*dst, smallvec![Origin::Declaration(id.0)]);
                }
            } else {
                // Retaining the environment can run user code and invalidate
                // exposed slots. Only an actually emitted formation can later
                // supply the contract associated with this instruction.
                facts.retain(|slot, _| !exposed.contains(slot));
                if *owns_captures && lexical_types.is_empty() && *func_id != i32::MAX as u32 {
                    facts.insert(*dst, smallvec![Origin::Formation(pc)]);
                }
            }
        }
        I::Mov { dst, src } => copied_register(facts, *dst, *src),
        I::Clone { dst, src } => {
            if !facts.contains_key(src) {
                facts.retain(|slot, _| !exposed.contains(slot));
            }
            record_copy(facts, pc, *dst, *src);
        }
        I::CloneTyped { dst, src, type_ref } => {
            // The emitter checks the complete callable signature before this
            // copy. An alias is transparent only when its checked plan ends in
            // a callable copy. Other plans may invoke a declared retain.
            let callable = facts.contains_key(src)
                && copy_plan::build(module, type_ref).is_ok_and(|plan| {
                    let mut node = NodeId(0);
                    for _ in 0..plan.nodes.len() {
                        match &plan.nodes[node.0] {
                            CopyNode::Alias(next) => node = *next,
                            CopyNode::Callable(_) => return true,
                            _ => break,
                        }
                    }
                    false
                });
            if callable {
                record_copy(facts, pc, *dst, *src);
            } else {
                facts.remove(dst);
                facts.retain(|slot, _| !exposed.contains(slot));
            }
        }
        I::LoadI { dst, .. }
        | I::LoadSmallI { dst, .. }
        | I::LoadK { dst, .. }
        | I::LoadT { dst, .. }
        | I::LoadF { dst, .. }
        | I::LoadTrue { dst }
        | I::LoadFalse { dst }
        | I::LoadUnit { dst }
        | I::BinaryI { dst, .. }
        | I::BinaryF { dst, .. }
        | I::UnaryI { dst, .. }
        | I::UnaryF { dst, .. }
        | I::GetF { dst, .. }
        | I::GetTag { dst, .. }
        | I::GetVariantData { dst, .. }
        | I::MakeVariant { dst, .. }
        | I::MakeVariantTyped { dst, .. }
        | I::TlsGet { dst, .. }
        | I::IsVar { dst, .. }
        | I::GetException { dst }
        | I::Ref { dst, .. } | I::RefMut { dst, .. } | I::RefLocal { dst, .. }
        | I::Not { dst, .. }
        | I::Bitwise { dst, .. }
        | I::CmpI { dst, .. }
        | I::CmpF { dst, .. }
        | I::CmpU { dst, .. }
        | I::CvtIF { dst, .. }
        | I::CvtFI { dst, .. }
        | I::CvtIC { dst, .. }
        | I::CvtCI { dst, .. }
        | I::CvtBI { dst, .. } => {
            facts.remove(dst);
        }
        I::Call { dst, args, .. } | I::CallG { dst, args, .. } | I::CallM { dst, args, .. }
        | I::CallClosure { dst, args, .. } | I::CallClosureTyped { dst, args, .. } => {
            release_aliases(facts, args.iter());
            facts.remove(dst);
            facts.retain(|slot, _| !exposed.contains(slot));
        }
        I::DropTyped { src, .. } | I::DropRef { src } => {
            release_aliases(facts, std::iter::once(*src));
            facts.remove(src);
            facts.retain(|slot, _| !exposed.contains(slot));
        }
        I::SetVariantData { variant, value, .. } => {
            // The published value can be consumed through the sum. Separate
            // retains of the same closure still own their local environment.
            release_aliases(facts, [*value, *variant].into_iter());
            facts.retain(|slot, _| !exposed.contains(slot));
        }
        I::TlsSet { val, .. } => {
            release_aliases(facts, std::iter::once(*val));
            facts.retain(|slot, _| !exposed.contains(slot));
        }
        I::SetCallWitness { .. } | I::Nop
        | I::Jmp { .. }
        | I::JmpIf { .. }
        | I::JmpNot { .. }
        | I::JmpCmp { .. }
        | I::Switch { .. }
        | I::TryBegin { .. }
        | I::TryEnd => {}
        I::CbgrExtended { sub_op, operands } if verum_vbc::instruction::CbgrSubOpcode::from_byte(*sub_op)
            == Some(verum_vbc::instruction::CbgrSubOpcode::RefListElement) => {
            if let Ok(([dst, _, _], access)) = verum_vbc::encoding::decode_element_projection(operands, &mut 0) {
                facts.remove(&dst);
                if access == verum_vbc::encoding::ElementProjectionAccess::Mutable && !exposed.contains(&dst) {
                    facts.insert(dst, smallvec![Origin::IndexedPlace]);
                }
            } else { facts.clear(); }
        }
        I::SetF { .. } => facts.retain(|slot, origins| !exposed.contains(slot)
            && origins.as_slice() == [Origin::IndexedPlace]),
        I::SysExtended { sub_op, operands }
            if verum_vbc::instruction::SysSubOpcode::from_byte(*sub_op)
                == Some(verum_vbc::instruction::SysSubOpcode::LinuxSignalWatch) =>
        {
            if let Some((_, dst, _)) =
                verum_vbc::signal_watch::SignalWatchOp::decode_operands(operands)
            {
                facts.remove(&dst);
            } else {
                facts.clear();
            }
        }
        // Unmodelled writes, stores through references and published aliases
        // end the proof. A declaration type cannot re-establish the value.
        _ => facts.clear(),
    }
}

pub(in crate::llvm) fn consumers(instruction: &I) -> SmallVec<[Reg; 4]> {
    match instruction {
        I::CallClosure { closure, args, .. } | I::CallClosureTyped { closure, args, .. } => std::iter::once(*closure).chain(args.iter()).collect(),
        I::GetF { obj, .. } | I::SetF { obj, .. } => smallvec![*obj],
        I::Clone { src, .. } | I::CloneTyped { src, .. } | I::DropTyped { src, .. }
        | I::DropRef { src } => smallvec![*src],
        I::NewClosure { captures, .. } => captures.iter().copied().collect(),
        I::Call { args, .. } | I::CallG { args, .. } => args.iter().collect(),
        I::CallM { receiver, args, .. } => std::iter::once(*receiver).chain(args.iter()).collect(),
        _ => SmallVec::new(),
    }
}

impl InstructionFlow {
    /// Intersect all reachable predecessors, including loop backedges. Keep
    /// maps at block entries and a single register at each actual consumer.
    pub(in crate::llvm) fn callable_inputs(
        &self,
        module: &VbcModule,
        instructions: &[I],
        initial: &[(Reg, usize)],
        places: &[Reg],
    ) -> Result<CallableInputs> {
        let mut inputs = Map::new();
        if places.is_empty() && initial.is_empty() && !instructions.iter().any(|op| matches!(op, I::NewClosure { .. })) {
            return Ok(inputs);
        }
        let exposed: Set<_> = instructions.iter().filter_map(borrowed_slot).collect();
        let mut incoming = List::from_iter(self.starts.iter().map(|_| None));
        incoming[0] = Some(initial.iter().filter(|(reg, _)| !exposed.contains(reg))
             .map(|(reg, _)| (*reg, smallvec![Origin::Input(reg.0)]))
            .chain(places.iter().filter(|r| !exposed.contains(r)).map(|r| (*r, smallvec![Origin::IndexedPlace])))
            .collect::<Declarations>());
        let mut pending = List::from_iter([0usize]);
        let mut queued = List::from_iter(self.starts.iter().map(|_| false));
        queued[0] = true;
        let empty = Declarations::new();
        while let Some(block) = pending.pop() {
            queued[block] = false;
            let mut facts = incoming[block]
                .clone()
                .expect("a queued block has an incoming edge");
            let start = self.starts[block];
            let end = self
                .starts
                .get(block + 1)
                .copied()
                .unwrap_or(instructions.len());
            let mut last = None;
            let mut fresh_record = None;
            for pc in start..end {
                if !self.reachable[pc] {
                    break;
                }
                let instruction = &instructions[pc];
                for reg in consumers(instruction) {
                    if let Some(target) = facts.get(&reg) {
                        inputs.insert((pc, reg), target.clone());
                    } else {
                        inputs.remove(&(pc, reg));
                    }
                }
                transfer(module, instruction, pc, &exposed, &mut facts, &mut fresh_record);
                last = Some(pc);
            }
            let Some(pc) = last else {
                continue;
            };
            let instruction = &instructions[pc];
            let handler = match instruction {
                I::TryBegin { handler_offset } => pc.checked_add_signed(*handler_offset as isize),
                _ => None,
            };
            Edges::of(instruction).successors(pc, instructions.len(), |next| {
                let Ok(successor) = self.starts.binary_search(&next) else {
                    return;
                };
                // TryBegin describes reachability of recovery, not the state
                // of the protected body at the actual throwing instruction.
                let offered = if handler == Some(next) {
                    &empty
                } else {
                    &facts
                };
                let changed = match &mut incoming[successor] {
                    None => {
                        incoming[successor] = Some(offered.clone());
                        true
                    }
                    Some(previous) => {
                        // Every edge must supply a producer. Keep all possible
                        // targets for a proven register, including backedges.
                        let count = previous.len();
                        let mut changed = false;
                        previous.retain(|reg, targets| {
                            let Some(additional) = offered.get(reg) else { return false };
                            for target in additional {
                                if let Err(index) = targets.binary_search(target) {
                                    targets.insert(index, *target);
                                    changed = true;
                                }
                            }
                            true
                        });
                        changed || previous.len() != count
                    }
                };
                if changed && !queued[successor] {
                    pending.push(successor);
                    queued[successor] = true;
                }
            })?;
        }
        Ok(inputs)
    }
}
