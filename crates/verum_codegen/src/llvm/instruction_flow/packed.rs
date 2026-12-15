//! Provenance of fresh packed allocations at a range projection. An element
//! view can modify the elements but cannot replace the source array's storage.
use super::InstructionFlow;
use crate::llvm::array_storage::{ContainerInputs, SelectedContainer};
use crate::llvm::Result;
use crate::llvm::array_storage::operands::{Assignment, Operands};
use verum_common::{List, Map, Maybe, Set};
use verum_vbc::{
    array_storage::{ArrayResultFact, ArrayResultFacts},
    instruction::{CbgrSubOpcode, Instruction as I, MemSubOpcode, Reg},
};

/// Bits identify allocation instructions. A register can refer to multiple
/// producers after a join. Only a live producer shared by every predecessor
/// authorizes a projection. Possible aliases still invalidate it on release.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Origins {
    possible: u16,
    exact: u16,
}

type Slots = Map<Reg, Origins>;

fn invalidate(slots: &mut Slots, released: u16) {
    if released != 0 {
        for origin in slots.values_mut() {
            if origin.exact & released != 0 {
                origin.exact = 0;
            }
        }
    }
}

fn merge(previous: &mut Slots, incoming: &Slots) -> bool {
    let mut changed = false;
    for (register, prior) in previous.iter_mut() {
        let other = incoming.get(register).copied().unwrap_or_default();
        let new = Origins {
            possible: prior.possible | other.possible,
            exact: prior.exact & other.exact,
        };
        changed |= new != *prior;
        *prior = new;
    }
    for (&register, origin) in incoming {
        if !previous.contains_key(&register) {
            previous.insert(
                register,
                Origins {
                    possible: origin.possible,
                    exact: 0,
                },
            );
            changed = true;
        }
    }
    changed
}

impl InstructionFlow {
    /// An entry with unknown geometry records a possible packed input and
    /// prevents a List or raw-stride fallback at that instruction.
    pub(in crate::llvm) fn packed_projections(
        &self,
        body: &[I],
    ) -> Result<(ContainerInputs, Set<(usize, Reg)>)> {
        let mut inputs = Map::new();
        if body.len() > 4096 || !body.iter().any(|op| matches!(op, I::CbgrExtended { sub_op, .. }
            if CbgrSubOpcode::from_byte(*sub_op) == Some(CbgrSubOpcode::RefSlice)))
            || !body.iter().any(|op| matches!(op, I::MemExtended { sub_op, .. }
                if matches!(MemSubOpcode::from_byte(*sub_op), Some(MemSubOpcode::NewByteArray | MemSubOpcode::NewTypedArray)))) {
            return Ok((inputs, Set::new()));
        }
        let mut operations = List::with_capacity(body.len());
        let mut allocations = Map::new();
        let mut shapes = List::new();
        let mut exposed = Set::new();
        let mut receivers = Map::new();
        let mut obligations = Map::new();
        let mut local = ArrayResultFacts::default();
        let cleanups = super::unwind_cleanup_ranges(body);
        for (pc, op) in body.iter().enumerate() {
            if !self.reachable[pc] {
                operations.push(None);
                continue;
            }
            // A compiler cleanup ends in rethrow and has no normal successor.
            // Its exception edge cannot carry a stale allocation into a later
            // projection. A general recovery body still needs its own proof.
            let cleanup_control = match op {
                I::TryBegin { handler_offset } => pc.checked_add_signed(*handler_offset as isize)
                    .is_some_and(|handler| cleanups.contains_key(&handler)),
                I::TryEnd | I::RethrowException => !cleanups.is_empty(),
                _ => false,
            };
            let Some(operands) = (if cleanup_control { Some(Operands::default()) } else { Operands::decode(op) }) else {
                // An opaque instruction may expose any place. Its successors
                // cannot acquire new authority, even from a fresh allocation.
                // Earlier projections are unaffected unless a path leads back.
                local.clear();
                operations.push(None);
                continue;
            };
            if self.starts.binary_search(&pc).is_ok() {
                local.clear();
            }
            local.observe(op);
            if let Assignment::Allocate(dst) = operands.assignment {
                if shapes.len() >= u16::BITS as usize {
                    return Ok((inputs, Set::new()));
                }
                allocations.insert(pc, 1u16 << shapes.len());
                let prior = receivers.get(&dst).copied().map(|site| (site, dst));
                shapes.push((local.get(dst), prior));
            }
            if let I::CallM { receiver, args, .. } = op {
                // A previous method receiver is the only address exposure
                // that can be disproved from the final LLVM alloca. Passing
                // the same register among the arguments remains an escape.
                receivers.entry(*receiver).or_insert(pc);
                exposed.extend(args.iter());
            } else if operands.takes_places {
                exposed.extend(operands.escapes.iter().copied());
            }
            operations.push(Some(operands));
        }
        self.propagate(
            body,
            Some(Slots::new()),
            &None,
            |block, state| {
                for pc in block {
                    let Some(op) = &operations[pc] else {
                        *state = None;
                        continue;
                    };
                    let Some(slots) = state.as_mut() else {
                        // Retract a tentative result if a later predecessor
                        // reaches this block through an opaque instruction.
                        inputs.remove(&pc);
                        obligations.remove(&pc);
                        continue;
                    };
                    if let Some(source) = op.projection {
                        obligations.remove(&pc);
                        if let Some(origin) = slots.get(&source) {
                            let (shape, prior) = origin.exact.checked_ilog2()
                                .map(|site| shapes[site as usize]).unwrap_or_default();
                            if shape.is_some() && let Some(slot) = prior {
                                obligations.insert(pc, slot);
                            }
                            inputs.insert(pc, (source, shape));
                        } else {
                            inputs.remove(&pc);
                        }
                    }
                    let released = op
                        .escapes
                        .iter()
                        .filter_map(|r| slots.get(r))
                        .fold(0, |mask, origin| mask | origin.possible);
                    invalidate(slots, released);
                    let (dst, value) = match op.assignment {
                        Assignment::None => continue,
                        Assignment::OverwriteRange(range) => {
                            for dst in range.iter() { slots.remove(&dst); }
                            continue;
                        }
                        Assignment::OverwritePair(a, b) => {
                            slots.remove(&a);
                            slots.remove(&b);
                            continue;
                        }
                        Assignment::Overwrite(dst) => (dst, Origins::default()),
                        Assignment::Move(dst, src) => {
                            (dst, slots.get(&src).copied().unwrap_or_default())
                        }
                        Assignment::Allocate(dst) => {
                            let bit = allocations[&pc];
                            // A loop can execute this site again. Only the new
                            // handle is definitely the current live incarnation.
                            invalidate(slots, bit);
                            (
                                dst,
                                Origins {
                                    possible: bit,
                                    exact: bit,
                                },
                            )
                        }
                    };
                    if value.possible == 0 {
                        slots.remove(&dst);
                    } else {
                        slots.insert(dst, value);
                        let reused = receivers.contains_key(&dst);
                        let fresh = matches!(op.assignment, Assignment::Allocate(_))
                            && matches!(body[pc], I::MemExtended { sub_op, .. }
                                if sub_op == MemSubOpcode::NewByteArray.to_byte())
                            && receivers.get(&dst).is_some_and(|site| *site < pc);
                        if exposed.contains(&dst) || (reused && !fresh) {
                            invalidate(slots, value.possible);
                        }
                    }
                }
            },
            |previous, incoming| match (previous.as_mut(), incoming) {
                (Some(prior), Some(next)) => merge(prior, next),
                (Some(_), None) => {
                    *previous = None;
                    true
                }
                (None, _) => false,
            },
        )?;
        Ok((inputs, obligations.values().copied().collect()))
    }
}

/// A declared length hint cannot establish physical storage. Intersect
/// selected return facts at each join, including backedges. Recovery gets
/// no facts from the protected region, even for an apparently direct call.
impl InstructionFlow {
    pub(in crate::llvm) fn selected_container_inputs(
        &self,
        body: &[I],
        selected: impl Fn(u32, u8) -> Maybe<SelectedContainer>,
    ) -> Result<Maybe<ContainerInputs>> {
        const TEXT_HINT: u8 = 5; // Instruction::Len
        if body.is_empty() || body.len() > 4096 {
            return Ok(None);
        }
        let mut inputs = ContainerInputs::new();
        let mut proven = true;
        self.propagate(
            body,
            Map::<Reg, SelectedContainer>::new(),
            &Map::new(),
            |block, state| {
                for pc in block {
                    let op = &body[pc];
                    match op {
                        I::Len { arr, .. } | I::GetE { arr, .. } | I::SetE { arr, .. } => {
                            let mut packed = false;
                            match state.get(arr) {
                                Some(SelectedContainer::Text)
                                    if matches!(op, I::Len { type_hint: TEXT_HINT, .. }) => {}
                                Some(SelectedContainer::LocalList)
                                    if matches!(op, I::Len { type_hint: 1, .. }) =>
                                {
                                    inputs.insert(pc, (*arr, Some(ArrayResultFact::List)));
                                }
                                Some(SelectedContainer::Array(fact) | SelectedContainer::FreshPacked(fact)) => {
                                    packed = matches!(fact, ArrayResultFact::Packed { .. });
                                    inputs.insert(pc, (*arr, Some(*fact)));
                                }
                                _ => proven = false,
                            }
                            match op {
                                I::Len { dst, .. } => { state.remove(dst); }
                                // The selected packed load checks its index and
                                // reads a scalar. Only its destination changes.
                                // List reads and stores may run ownership code.
                                I::GetE { dst, idx, .. } if packed && !state.contains_key(idx) => {
                                    state.remove(dst);
                                }
                                _ => state.clear(),
                            }
                        }
                        // The allocation itself establishes the representation.
                        // The length hint only selects its compatible operation.
                        // Calls, exposed references and indirect writes still
                        // discard this proof, including on loop backedges.
                        I::NewList { dst, .. } => {
                            state.clear();
                            state.insert(*dst, SelectedContainer::LocalList);
                        }
                        // ListPush can grow the buffer but leaves the
                        // newly allocated List header in its original slot.
                        // Publishing a tracked value is not covered here.
                        I::ListPush { list, val }
                            if matches!(state.get(list), Some(SelectedContainer::LocalList))
                                && !state.contains_key(val) => {}
                        I::MemExtended { sub_op, .. }
                            if *sub_op == MemSubOpcode::NewByteList.to_byte() =>
                        {
                            state.clear();
                            if let Some(Assignment::Overwrite(dst)) =
                                Operands::decode(op).map(|roles| roles.assignment)
                            {
                                state.insert(dst, SelectedContainer::LocalList);
                            }
                        }
                        I::Call { dst, func_id, args } => {
                            state.clear();
                            if let Some(result) = selected(*func_id, args.count) {
                                state.insert(*dst, result);
                            }
                        }
                        I::Mov { dst, src } => {
                            let known = state.get(src).copied();
                            state.remove(dst);
                            if let Some(result) = known && state.len() < 64 {
                                state.insert(*dst, result);
                            }
                        }
                        // A compiler-generated cleanup prologue may make the
                        // successful path non-linear in emission order. Integer
                        // arithmetic on unrelated registers cannot alter the
                        // selected result, but always kills its destination.
                        I::BinaryI { dst, a, b, .. } | I::Bitwise { dst, a, b, .. }
                            if !state.contains_key(a) && !state.contains_key(b) =>
                        {
                            state.remove(dst);
                        }
                        I::LoadI { dst, .. } | I::LoadSmallI { dst, .. }
                        | I::LoadK { dst, .. } | I::LoadUnit { dst }
                        | I::LoadTrue { dst } | I::LoadFalse { dst }
                        | I::CmpI { dst, .. } | I::CmpU { dst, .. } => {
                            state.remove(dst);
                        }
                        I::DropTyped { src, type_ref } if verum_vbc::drop_plan::has_trivial_cleanup(type_ref) => {
                            state.remove(src);
                        }
                        I::Jmp { .. } | I::JmpIf { .. } | I::JmpNot { .. }
                        | I::JmpCmp { .. } | I::Switch { .. } | I::Nop
                        | I::TryBegin { .. } | I::TryEnd => {}
                        // Includes indirect writes, references, calls through a
                        // value and destruction that can invoke user code.
                        _ => state.clear(),
                    }
                }
            },
            |prior, incoming| {
                let count = prior.len();
                prior.retain(|register, result| incoming.get(register) == Some(&*result));
                count != prior.len()
            },
        )?;
        Ok(proven.then_some(inputs))
    }
}
