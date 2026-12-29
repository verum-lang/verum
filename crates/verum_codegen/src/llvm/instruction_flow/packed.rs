//! Provenance of fresh packed allocations at a range projection. An element
//! view can modify the elements but cannot replace the source array's storage.
use super::InstructionFlow;
#[path = "fixed_lists.rs"]
mod fixed_lists;
use crate::llvm::array_storage::{ContainerInputs, SelectedContainer, SelectedInputs};
use crate::llvm::Result;
use crate::llvm::array_storage::operands::{Assignment, Operands};
use verum_common::{List, Map, Maybe, Set};
use verum_vbc::{
    array_storage::{ArrayResultFact, ArrayResultFacts, PackedElement},
    instruction::{CbgrSubOpcode, Instruction as I, MemSubOpcode, Reg},
};

/// Bits identify allocation instructions. A register can refer to multiple
/// producers after a join. Only a live producer shared by every predecessor
/// authorizes a projection. Possible aliases still invalidate it on release.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct Origins {
    possible: u64,
    exact: u64,
}

type Slots = Map<Reg, Origins>;

#[derive(Clone, Default)]
struct FlowState {
    slots: Slots,
    exposed_places: Set<Reg>,
    // Populated only by LocalListReads. A producer bit names the current
    // allocation, not the register through which a push happened.
    initialized: Map<u64, usize>,
    // Subset of the initialized prefixes proved by a completed repetition.
    // Unlike capacity, these extents can guard a dynamic index.
    repeated: u64,
    indices: Map<Reg, usize>,
}

impl FlowState {
    fn local_list_read(&self, op: &I) -> Maybe<Reg> {
        let (arr, dst) = match *op {
            I::GetE { arr, dst, idx } => {
                // The backing allocation check uses capacity. A read also
                // needs a witness that this slot has actually been written.
                let origin = self.slots.get(&arr)?.exact;
                if self.exposed_places.contains(&idx)
                    || self.indices.get(&idx)? >= self.initialized.get(&origin)?
                {
                    return None;
                }
                (arr, dst)
            }
            I::Len { arr, dst, type_hint: 0 | 1 } => (arr, dst),
            _ => return None,
        };
        let origin = self.slots.get(&arr)?.exact;
        (origin != 0 && !self.slots.get(&dst).is_some_and(|o| o.possible & origin != 0))
            .then_some(arr)
    }

    fn update_index(&mut self, op: &I, assignment: Assignment) {
        if let I::DropRef { src } | I::DropTyped { src, .. } = op {
            self.indices.remove(src);
        }
        let dst = match assignment {
            Assignment::None => return,
            Assignment::OverwriteRange(range) => {
                for dst in range.iter() { self.indices.remove(&dst); }
                return;
            }
            Assignment::OverwritePair(a, b) => {
                self.indices.remove(&a);
                self.indices.remove(&b);
                return;
            }
            Assignment::Allocate(dst) | Assignment::Overwrite(dst) | Assignment::Move(dst, _) => dst,
        };
        self.indices.remove(&dst);
        let value = match *op {
            I::LoadI { value, .. } => value,
            I::LoadSmallI { value, .. } => i64::from(value),
            _ => return,
        };
        if self.indices.len() < 128 && let Ok(index) = usize::try_from(value) {
            self.indices.insert(dst, index);
        }
    }
}

fn invalidate(slots: &mut Slots, released: u64) {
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

fn merge_state(previous: &mut FlowState, incoming: &FlowState) -> bool {
    let mut changed = merge(&mut previous.slots, &incoming.slots);
    let repeated = previous.repeated & incoming.repeated;
    changed |= repeated != previous.repeated;
    previous.repeated = repeated;
    // Only the common initialized prefix and identical index literals
    // survive a join. A smaller bound must revisit even a known origin.
    let before = (previous.initialized.len(), previous.indices.len());
    previous.initialized.retain(|bit, count| {
        let Some(&other) = incoming.initialized.get(bit) else { return false };
        changed |= other < *count;
        *count = (*count).min(other);
        true
    });
    previous.indices.retain(|reg, index| incoming.indices.get(reg) == Some(&*index));
    changed |= before != (previous.initialized.len(), previous.indices.len());
    for &reg in &incoming.exposed_places {
        if previous.exposed_places.insert(reg) {
            changed = true;
        }
    }
    changed
}

/// Symbolic call sites carry no layout. Only a separately checked native
/// producer can discharge a call dependency, at the exact use or return.
#[derive(Default)]
struct PackedTrace {
    pub inputs: ContainerInputs,
    bounds: Map<usize, (Reg, u64)>,
    /// Keep the use site until its conditional fact wins operand selection.
    /// Several selected uses may depend on the same original receiver.
    slot_at: Map<usize, (usize, Reg)>,
    pub projections: Map<usize, (Reg, usize)>,
    pub closed_borrows: Set<usize>,
    pub returned: Maybe<(usize, Maybe<ArrayResultFact>, Maybe<(usize, Reg)>)>,
}

#[derive(Clone, Copy)]
enum TraceKind<'a> {
    Local,
    LocalLists(Maybe<&'a verum_vbc::VbcModule>),
    Return,
    Call,
    Method,
}

impl InstructionFlow {
    /// An entry with unknown geometry records a possible packed input and
    /// prevents a List or raw-stride fallback at that instruction.
    pub(in crate::llvm) fn packed_projections(
        &self,
        body: &[I],
        field_inputs: &ContainerInputs,
    ) -> Result<(ContainerInputs, Set<(usize, Reg)>)> {
        let trace = self.trace_packed(body, TraceKind::Local, Some(field_inputs), None)?;
        Ok((trace.inputs, trace.slot_at.values().copied().collect()))
    }

    /// A fixed array of non-scalar values is backed by a List. Its owner
    /// can survive passing an element view through a call. Track the actual
    /// allocation separately so unrelated Lists never consume the bounded
    /// producer bits used to validate packed projections.
    pub(in crate::llvm) fn local_list_inputs(
        &self, body: &[I], module: Maybe<&verum_vbc::VbcModule>,
        inputs: &mut ContainerInputs, bounds: &mut Map<usize, (Reg, u64)>,
        required_slots: &mut Set<(usize, Reg)>,
    ) -> Result<()> {
        if !body.iter().any(|op| matches!(op, I::GetE { .. } | I::SetE { .. }))
            || !body.iter().any(|op| matches!(op, I::NewList { .. }))
        {
            return Ok(());
        }
        let trace = self.trace_packed(body, TraceKind::LocalLists(module), None, None)?;
        for (pc, read) in trace.inputs {
            if bounds.contains_key(&pc) { continue; }
            if let Some(existing) = inputs.get(&pc) {
                // Only refine an unknown layout for the same copy operand.
                // Never supersede a physical fact or a different register.
                if !matches!(body[pc], I::CloneTyped { .. }) || *existing != (read.0, None) {
                    continue;
                }
            }
            // Attach evidence to the chosen operand only. A stronger
            // pre-existing fact must keep its own independent obligations.
            if let Some(&slot) = trace.slot_at.get(&pc) {
                required_slots.insert(slot);
            }
            if let Some(&guard) = trace.bounds.get(&pc) {
                bounds.insert(pc, guard);
            }
            inputs.insert(pc, read);
        }
        Ok(())
    }

    pub(in crate::llvm) fn returned_word(
        &self,
        body: &[I],
    ) -> Result<Maybe<(usize, Maybe<ArrayResultFact>, Maybe<(usize, Reg)>)>> {
        Ok(self.trace_packed(body, TraceKind::Return, None, None)?.returned)
    }

    #[cfg(test)]
    pub(in crate::llvm) fn returned_projection_sources(
        &self,
        body: &[I],
    ) -> Result<Map<usize, (Reg, usize)>> {
        Ok(self.trace_packed(body, TraceKind::Call, None, None)?.projections)
    }

    pub(in crate::llvm) fn returned_projection_sources_with_borrows(
        &self,
        body: &[I],
        safe_borrows: &Set<usize>,
    ) -> Result<(Map<usize, (Reg, usize)>, Set<usize>)> {
        let trace = self.trace_packed(body, TraceKind::Call, None, Some(safe_borrows))?;
        Ok((trace.projections, trace.closed_borrows))
    }

    pub(in crate::llvm) fn method_read_sources(
        &self,
        body: &[I],
    ) -> Result<Map<usize, (Reg, usize)>> {
        Ok(self.trace_packed(body, TraceKind::Method, None, None)?.projections)
    }

    fn trace_packed(
        &self,
        body: &[I],
        kind: TraceKind<'_>,
        field_inputs: Maybe<&ContainerInputs>,
        safe_borrows: Maybe<&Set<usize>>,
    ) -> Result<PackedTrace> {
        let list_reads = matches!(kind, TraceKind::LocalLists(_));
        let include_calls = !matches!(kind, TraceKind::Local | TraceKind::LocalLists(_));
        let track_return = matches!(kind, TraceKind::Return);
        let track_local_lists = list_reads || matches!(kind, TraceKind::Local)
            && body.iter().any(|op| {
                matches!(
                    op,
                    I::CloneTyped {
                        type_ref: verum_vbc::types::TypeRef::Array { .. },
                        ..
                    }
                )
            });
        let mut trace = PackedTrace::default();
        if body.len() > 4096 || body.is_empty() {
            return Ok(trace);
        }
        if matches!(kind, TraceKind::Local)
            && (!body.iter().any(|op| {
                matches!(op, I::CbgrExtended { sub_op, .. }
                    if CbgrSubOpcode::from_byte(*sub_op) == Some(CbgrSubOpcode::RefSlice))
                    || matches!(op, I::CloneTyped { type_ref: verum_vbc::types::TypeRef::Array { .. }, .. })
            }) || field_inputs.is_none_or(|inputs| inputs.is_empty())
                && !body.iter().any(|op| {
                    matches!(op,
                        I::MemExtended { sub_op, .. }
                            if matches!(MemSubOpcode::from_byte(*sub_op), Some(MemSubOpcode::NewByteArray | MemSubOpcode::NewTypedArray)))
                        || matches!(op, I::InitMemory { type_ref: verum_vbc::types::TypeRef::Array { element, .. }, .. }
                            if verum_vbc::array_storage::PackedElement::for_element(element).is_some())
                        || (track_local_lists && matches!(op, I::NewList { .. }))
                }))
        {
            return Ok(trace);
        }
        // Refuse fallthrough, mixed exits, and any recovery return. This
        // proof covers one value-returning instruction, including joins.
        let mut exit = None;
        if track_return {
            if self.reachable[body.len()] {
                return Ok(trace);
            }
            for (pc, op) in body.iter().enumerate() {
                if !self.reachable[pc] { continue; }
                match op {
                    I::Ret { value } if exit.is_none() => exit = Some((pc, *value)),
                    I::Ret { .. } | I::RetV | I::TailCall { .. } => return Ok(trace),
                    _ => {}
                }
            }
            if exit.is_none() { return Ok(trace); }
        }
        // RefSlice carries its own obligation. For a generic GetE, admission
        // also depends on *all* uses of the call result. No alias may reach
        // an unclassified read, escape or store anywhere on the CFG.
        let check_reads = include_calls && !track_return
            && (body.iter().any(|op| matches!(op, I::GetE { .. }))
                || safe_borrows.is_some_and(|s| !s.is_empty()));
        let mut rejected = 0u64;
        let inputs = &mut trace.inputs;
        let mut operations = List::with_capacity(body.len());
        let mut allocations = Map::new();
        let mut shapes = List::new();
        let mut receivers = Map::new();
        let mut obligations = Map::new();
        let mut borrow_producers = Map::new();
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
            let Some(mut operands) = (if cleanup_control {
                Some(Operands::default())
            } else if check_reads {
                Operands::for_returned_projection(op)
            } else {
                Operands::for_packed_result(op)
            }) else {
                // An opaque instruction may expose any place. Its successors
                // cannot acquire new authority, even from a fresh allocation.
                // Earlier projections are unaffected unless a path leads back.
                rejected = u64::MAX;
                local.clear();
                operations.push(None);
                continue;
            };
            if self.starts.binary_search(&pc).is_ok() {
                local.clear();
            }
            // The field input is conditional on every sealed native caller.
            // CloneTyped allocates an independent object. Reuse the VBC
            // transfer to check its exact element encoding and count, then
            // let the existing all-path origin analysis track the new handle.
            // A declaration, an unrelated register or a List provides no
            // evidence for a packed projection. Return summaries never see
            // this conditional input.
            let mut getf_field_fact = None;
            if let I::CloneTyped { dst, src, type_ref: verum_vbc::TypeRef::Array { .. } } = op
                && let Some(&(source, Some(fact @ ArrayResultFact::Packed { .. }))) =
                    field_inputs.and_then(|inputs| inputs.get(&pc))
                && source == *src
            {
                local.record_selected_result(*src, fact);
                operands.assignment = Assignment::Allocate(*dst);
            } else if let I::GetF { dst, .. } = op
                && let Some(&(source, Some(fact @ ArrayResultFact::Packed { .. }))) =
                    field_inputs.and_then(|inputs| inputs.get(&pc))
                && source == *dst
            {
                operands.assignment = Assignment::Allocate(*dst);
                getf_field_fact = Some((*dst, fact));
            }
            local.observe(op);
            if let Some((dst, fact)) = getf_field_fact {
                local.record_selected_result(dst, fact);
            }
            if list_reads {
                // Only shared element views using the owner's layout may
                // leave the function without publishing the List itself.
                if let Some(source) = operands.projection {
                    use verum_vbc::encoding::{ProjectionAccess, SliceProjectionLayout};
                    let shared = matches!(op, I::CbgrExtended { operands, .. }
                        if SliceProjectionLayout::decode(operands, &mut 0)
                            .is_ok_and(|(_, view)| view.stride == 0 && view.access == ProjectionAccess::Shared));
                    if !shared { operands.escapes.push(source); }
                }
                if let Some(base) = operands.packed_base { operands.escapes.push(base); }
            }
            if list_reads && let Assignment::Allocate(dst) = operands.assignment {
                // Packed storage kills the previous occupant of the slot.
                // Only NewList below can introduce a List producer.
                operands.assignment = Assignment::Overwrite(dst);
            } else if matches!(kind, TraceKind::Method) {
                // Spend the bounded origin bits only on method sites. Other
                // allocations overwrite destinations and cannot justify a read.
                if let I::CallM { dst, .. } = op {
                    operands.assignment = Assignment::Allocate(*dst);
                } else if let Assignment::Allocate(dst) = operands.assignment {
                    operands.assignment = Assignment::Overwrite(dst);
                }
            } else if include_calls && let I::Call { dst, .. } = op {
                operands.assignment = Assignment::Allocate(*dst);
            } else if track_local_lists && let I::NewList { dst, .. } = op {
                operands.assignment = Assignment::Allocate(*dst);
            }
            if let Assignment::Allocate(dst) = operands.assignment {
                if shapes.len() >= u64::BITS as usize {
                    return Ok(PackedTrace::default());
                }
                allocations.insert(pc, 1u64 << shapes.len());
                let prior = receivers.get(&dst).copied().map(|site| (site, dst));
                let shape = if matches!(op, I::Call { .. } | I::CallM { .. }) {
                    None
                } else if track_local_lists && matches!(op, I::NewList { .. }) {
                    Some(ArrayResultFact::List)
                } else {
                    local.get(dst)
                };
                shapes.push((shape, prior, pc));
            }
            if let I::CallM { receiver, .. } = op {
                // A previous method receiver is the only address exposure
                // that can be disproved from the final LLVM alloca. Passing
                // the same register among the arguments remains an escape
                // tracked flow-sensitively in `exposed_places`.
                receivers.entry(*receiver).or_insert(pc);
            }
            operations.push(Some(operands));
        }
        let repetitions = match kind {
            TraceKind::LocalLists(Some(module)) => fixed_lists::repetitions(body, module, &allocations)?,
            _ => Map::new(),
        };
        let repeat_origins = repetitions.values().fold(0u64, |bits, repeat| bits | repeat.origin);
        self.propagate(
            body,
            Some(FlowState::default()),
            &None,
            |block, state| {
                for pc in block {
                    if list_reads {
                        trace.bounds.remove(&pc);
                        obligations.remove(&pc);
                    }
                    // A new predecessor can invalidate a tentative use.
                    if include_calls {
                        trace.projections.remove(&pc);
                        borrow_producers.remove(&pc);
                    }
                    if exit.is_some_and(|(end, _)| end == pc) {
                        trace.returned = None;
                    }
                    let Some(op) = &operations[pc] else {
                        *state = None;
                        continue;
                    };
                    let Some(flow_state) = state.as_mut() else {
                        // Retract a tentative result if a later predecessor
                        // reaches this block through an opaque instruction.
                        inputs.remove(&pc);
                        obligations.remove(&pc);
                        continue;
                    };
                    if list_reads {
                        // On a newly discovered predecessor, revoke the
                        // previous read before rechecking its live prefix.
                        inputs.remove(&pc);
                        if let Some(repeat) = repetitions.get(&pc) {
                            flow_state.complete_repeat(repeat);
                        }
                        let access = flow_state.fixed_list_access(&body[pc]);
                        let copy = flow_state.fixed_list_copy(&body[pc], &repetitions);
                        if let Some(arr) = access.map(|a| a.0).or(copy)
                            .or_else(|| flow_state.local_list_read(&body[pc]))
                        {
                            let bit = flow_state.slots[&arr].exact;
                            let prior = shapes[bit.trailing_zeros() as usize].1;
                            // The old receiver is a conditional fact. An
                            // escaped or replaced LLVM alloca must reject
                            // the image even when every VBC edge agrees.
                            let eligible = match prior {
                                Some(_) => bit & flow_state.repeated != 0,
                                None => copy.is_none(),
                            };
                            if eligible {
                                if let Some(slot) = prior {
                                    obligations.insert(pc, slot);
                                }
                                if let Some((_, index, length)) = access {
                                    trace.bounds.insert(pc, (index, length));
                                }
                                inputs.insert(pc, (arr, Some(ArrayResultFact::List)));
                            }
                        }
                        flow_state.update_index(&body[pc], op.assignment);
                    }
                    let slots = &mut flow_state.slots;
                    if let Some((end, reg)) = exit && end == pc
                        && let Some(origin) = slots.get(&reg)
                        && let Some(site) = origin.exact.checked_ilog2()
                    {
                        let (shape, prior, producer) = shapes[site as usize];
                        let receiver = receivers.get(&reg).copied().map(|at| (at, reg));
                        if prior.is_none() || receiver.is_none() || prior == receiver {
                            trace.returned = Some((producer, shape, prior.or(receiver)));
                        }
                    }
                    if !list_reads && let Some(source) = op.projection {
                        obligations.remove(&pc);
                        if let Some(origin) = slots.get(&source) {
                            let selected = origin.exact.checked_ilog2().map(|site| shapes[site as usize]);
                            if let Some((_, _, producer)) = selected && matches!(body[producer], I::Call { .. }) {
                                trace.projections.insert(pc, (source, producer));
                            }
                            let (shape, prior, _) = selected.unwrap_or_default();
                            if shape.is_some() && let Some(slot) = prior {
                                obligations.insert(pc, slot);
                            }
                            inputs.insert(pc, (source, shape));
                        } else {
                            inputs.remove(&pc);
                        }
                    } else if matches!(kind, TraceKind::Local)
                        && let I::CloneTyped {
                            src,
                            type_ref: verum_vbc::types::TypeRef::Array { .. },
                            ..
                        } = &body[pc]
                        && field_inputs.is_none_or(|f| !f.contains_key(&pc))
                    {
                        obligations.remove(&pc);
                        if let Some(origin) = slots.get(src) {
                            let selected = origin.exact.checked_ilog2().map(|site| shapes[site as usize]);
                            let (shape, prior, _) = selected.unwrap_or_default();
                            if shape.is_some() && let Some(slot) = prior {
                                obligations.insert(pc, slot);
                            }
                            inputs.insert(pc, (*src, shape));
                        } else {
                            inputs.remove(&pc);
                        }
                    }
                    let is_safe_borrow = safe_borrows.is_some_and(|s| s.contains(&pc))
                        && matches!(body[pc], I::Ref { .. });
                    if is_safe_borrow {
                        if let I::Ref { src, .. } = body[pc]
                            && let Some(origin) = slots.get(&src)
                        {
                            if let Some(bit) = origin.exact.checked_ilog2() {
                                let producer = shapes[bit as usize].2;
                                if matches!(body[producer], I::Call { .. }) {
                                    borrow_producers.insert(pc, producer);
                                }
                            } else {
                                rejected |= origin.possible;
                            }
                        }
                    } else {
                        let mut released = if let I::ListPush { list, val } = &body[pc]
                            && track_local_lists
                            && val != list
                            && slots
                                .get(list)
                                .and_then(|o| o.exact.checked_ilog2())
                                .is_some_and(|site| {
                                    shapes[site as usize].0 == Some(ArrayResultFact::List)
                                })
                        {
                            if list_reads {
                                // Native ListPush appends exactly one element
                                // on its normal continuation. A self-alias in
                                // val still retires the owner below.
                                *flow_state.initialized.entry(slots[list].exact).or_default() += 1;
                                flow_state.repeated &= !slots[list].exact;
                            }
                            slots.get(val).map_or(0, |origin| origin.possible)
                        } else {
                            op.escapes
                                .iter()
                                .filter_map(|r| slots.get(r))
                                .fold(0, |mask, origin| mask | origin.possible)
                        };
                        // Only a guarded element write preserves the initialized
                        // prefix. Its index and value still escape as usual.
                        if list_reads && let I::SetE { arr, .. } = &body[pc]
                            && !trace.bounds.contains_key(&pc)
                        {
                            released |= slots.get(arr).map_or(0, |origin| origin.possible);
                        }
                        if check_reads {
                            // A typed drop ends liveness. Keep its possible bit:
                            // a subsequent read of any stale alias must reject
                            // the site, including earlier, individually safe reads.
                            if !matches!(body[pc], I::DropTyped { .. }) {
                                rejected |= released;
                            }
                            let possible = |r: Reg| slots.get(&r).map_or(0, |o| o.possible);
                            for &base in op.projection.iter().chain(op.packed_base.iter()) {
                                rejected |= possible(base);
                            }
                            match body[pc] {
                                I::GetE { arr, .. } => {
                                    if let Some(origin) = slots.get(&arr) {
                                        if let Some(bit) = origin.exact.checked_ilog2() {
                                            let producer = shapes[bit as usize].2;
                                            // The method fact arrives during emission, not in
                                            // a summary. No earlier PC may consume it, even
                                            // when an out-of-order jump dominates that read.
                                            if matches!(kind, TraceKind::Method) && producer >= pc {
                                                rejected |= origin.possible;
                                            } else if matches!(body[producer], I::Call { .. } | I::CallM { .. }) {
                                                trace.projections.insert(pc, (arr, producer));
                                            }
                                        } else {
                                            rejected |= origin.possible;
                                        }
                                    }
                                }
                                I::Len { arr, .. } | I::SetE { arr, .. }
                                | I::Ret { value: arr }
                                | I::JmpIf { cond: arr, .. } | I::JmpNot { cond: arr, .. } => {
                                    rejected |= possible(arr);
                                }
                                I::JmpCmp { a, b, .. } => rejected |= possible(a) | possible(b),
                                // These forms have inputs outside the operand
                                // roles tracked for a returned array.
                                I::MemExtended { sub_op, .. }
                                    if sub_op == MemSubOpcode::X25519ScalarMult.to_byte() => rejected = u64::MAX,
                                I::CbgrExtended { sub_op, .. }
                                    if sub_op == CbgrSubOpcode::SliceLen.to_byte() => rejected = u64::MAX,
                                _ => {}
                            }
                        }
                        invalidate(slots, released);
                        if let I::CallM { args, .. } = &body[pc] {
                            flow_state.exposed_places.extend(args.iter());
                        } else if op.takes_places {
                            flow_state.exposed_places.extend(op.escapes.iter().copied());
                        }
                    }
                    // A slice does not replace the storage, but it may
                    // escape. Do not certify such a result as private.
                    if track_return && let Some(base) = op.projection
                        && let Some(origin) = slots.get(&base).copied()
                    {
                        invalidate(slots, origin.possible);
                    }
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
                            if list_reads {
                                flow_state.initialized.remove(&bit);
                                flow_state.repeated &= !bit;
                            }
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
                            && (matches!(body[pc], I::MemExtended { sub_op, .. }
                                if sub_op == MemSubOpcode::NewByteArray.to_byte())
                                || value.exact & repeat_origins != 0)
                            && receivers.get(&dst).is_some_and(|site| *site < pc);
                        // A moved return value may reuse an earlier method
                        // receiver only with a final private-slot obligation.
                        let checked_exit = exit.is_some_and(|(_, reg)| reg == dst)
                            && matches!(op.assignment, Assignment::Move(..))
                            && receivers.get(&dst).is_some_and(|site| *site < pc);
                        if flow_state.exposed_places.contains(&dst) || (reused && !fresh && !checked_exit) {
                            rejected |= value.possible;
                            invalidate(slots, value.possible);
                        }
                    }
                }
            },
            |previous, incoming| match (previous.as_mut(), incoming) {
                (Some(prior), Some(next)) => merge_state(prior, next),
                (Some(_), None) => {
                    *previous = None;
                    true
                }
                (None, _) => false,
            },
        )?;
        if check_reads && rejected != 0 {
            trace.projections.retain(|pc, (_, site)| {
                !matches!(body[*pc], I::GetE { .. }) || allocations[site] & rejected == 0
            });
        }
        if check_reads {
            for &site in borrow_producers.values() {
                if allocations[&site] & rejected == 0 {
                    trace.closed_borrows.insert(site);
                }
            }
        }
        trace.slot_at = obligations;
        Ok(trace)
    }
}

impl InstructionFlow {
    /// Establish a local List header at every normal return. This does not
    /// prove a length, an element range, or a contiguous byte representation.
    /// User code can update an argument before construction. Once a List is
    /// live there must be no indirect access, publication or release of any
    /// alias. All aliases must agree at a join, including on loop backedges.
    pub(in crate::llvm) fn returned_list_word(&self, body: &[I]) -> Result<bool> {
        use verum_vbc::types::TypeRef;
        if body.is_empty()
            || body.len() > 4096
            || self.reachable[body.len()]
            || !body.iter().any(|op| matches!(op, I::NewList { .. }))
        {
            return Ok(false);
        }
        let mut returned = false;
        let mut valid = true;
        let mut conflict = false;
        self.propagate(
            body,
            Set::<Reg>::new(),
            &Set::new(),
            |block, owners| {
                for pc in block {
                    let op = &body[pc];
                    match op {
                        I::NewList { dst, .. } if owners.is_empty() => {
                            owners.insert(*dst);
                        }
                        I::Mov { dst, src } if owners.contains(src) && owners.len() < 64 => {
                            owners.insert(*dst);
                        }
                        I::ListPush { list, val }
                            if owners.contains(list) && !owners.contains(val) => {}
                        I::Ret { value } if owners.contains(value) => returned = true,
                        I::ChkRef { .. } | I::Deref { .. } | I::DerefMut { .. }
                            if owners.is_empty() => {}
                        I::Jmp { .. } | I::Nop => {}
                        I::JmpNot { cond, .. } | I::JmpIf { cond, .. }
                            if !owners.contains(cond) => {}
                        I::DropTyped { src, type_ref }
                            if !owners.contains(src)
                                && verum_vbc::drop_plan::has_trivial_cleanup(type_ref) => {}
                        I::CloneTyped {
                            dst,
                            src,
                            type_ref: TypeRef::Concrete(id),
                        } if id.is_numeric() && !owners.contains(src) && !owners.contains(dst) => {}
                        I::LoadI { .. }
                        | I::LoadSmallI { .. }
                        | I::Mov { .. }
                        | I::BinaryI { .. }
                        | I::UnaryI { .. }
                        | I::CmpI { .. }
                        | I::CmpU { .. }
                            if Operands::decode(op)
                                .is_some_and(|roles| roles.preserves_slice_parameters(owners)) => {}
                        _ => {
                            valid = false;
                            return;
                        }
                    }
                }
            },
            |prior, incoming| {
                // No intersection here: losing even a possible alias would
                // let a later store through it go unnoticed.
                conflict |= *prior != *incoming;
                false
            },
        )?;
        Ok(valid && returned && !conflict)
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
    ) -> Result<SelectedInputs> {
        self.observe_selected_containers(body, selected, |_, _| {})
    }

    /// The ordinary proof uses a zero-sized no-op observer. Only diagnostics
    /// replay the bounded visit with a register of interest.
    pub(in crate::llvm) fn observe_selected_containers(
        &self,
        body: &[I],
        selected: impl Fn(u32, u8) -> Maybe<SelectedContainer>,
        mut observe: impl FnMut(usize, crate::llvm::array_storage::SelectionEvent<'_>),
    ) -> Result<SelectedInputs> {
        use crate::llvm::array_storage::{SelectionEvent as Event, SELECTION_LIMIT};
        const TEXT_HINT: u8 = 5; // Instruction::Len
        if body.is_empty() || body.len() > SELECTION_LIMIT {
            return Ok(SelectedInputs::default());
        }
        let mut inputs = ContainerInputs::new();
        let mut proven = true;
        let mut conflict = None;
        let scalar = |entry: Maybe<&SelectedContainer>| {
            matches!(entry, None | Some(SelectedContainer::ReplacedByInteger))
        };
        self.propagate(
            body,
            Map::<Reg, SelectedContainer>::new(),
            &Map::new(),
            |block, state| {
                // Only a selected List load needs local index evidence. Advance
                // the straight-line facts once per visited prefix, never across
                // an incoming edge. The emitter still checks the live length.
                let mut observed = block.start;
                let mut local = None;
                for pc in block {
                    let op = &body[pc];
                    if let Some([dst, src]) = crate::llvm::array_storage::text_extent_registers(op) {
                        match state.get(&src) {
                            Some(SelectedContainer::Text) => {}
                            Some(_) => {
                                conflict.get_or_insert((pc, src, "non-Text result used for a Text extent"));
                            }
                            None => {
                                observe(pc, Event::Unproved(src));
                                proven = false;
                            }
                        }
                        if state.remove(&dst).is_some() {
                            observe(pc, Event::Killed(dst, "text extent destination"));
                        }
                        continue;
                    }
                    match op {
                        I::Len { arr, .. } | I::GetE { arr, .. } | I::SetE { arr, .. } => {
                            let mut packed = false;
                            match state.get(arr) {
                                Some(SelectedContainer::ReplacedByInteger) => {
                                    conflict.get_or_insert((pc, *arr, "integer result used as a container"));
                                }
                                Some(SelectedContainer::Text)
                                    if matches!(op, I::Len { type_hint: TEXT_HINT, .. }) => {}
                                // The selected body borrows List storage. Keep
                                // the dynamic slice ABI and never grant SetE.
                                Some(SelectedContainer::SharedListView)
                                    if matches!(op, I::GetE { .. } | I::Len { type_hint: 0, .. }) => {}
                                // A literal borrowed as a slice uses Len with an unknown
                                // hint (0). Its List header is still proved by the live
                                // allocation on every incoming edge. A contradictory
                                // hint or a different receiver cannot use that proof.
                                Some(SelectedContainer::LocalList)
                                    if matches!(op, I::Len { type_hint: 0 | 1, .. }) =>
                                {
                                    inputs.insert(pc, (*arr, Some(ArrayResultFact::List)));
                                }
                                Some(SelectedContainer::Array(fact) | SelectedContainer::FreshPacked(fact)) => {
                                    packed = matches!(fact, ArrayResultFact::Packed { .. });
                                    inputs.insert(pc, (*arr, Some(*fact)));
                                }
                                _ => {
                                    observe(pc, Event::Unproved(*arr));
                                    proven = false;
                                }
                            }
                            match op {
                                I::Len { dst, .. } => {
                                    if state.remove(dst).is_some() {
                                        observe(pc, Event::Killed(*dst, "length destination"));
                                    }
                                }
                                // The selected packed load checks its index and
                                // reads a scalar. Only its destination changes.
                                I::GetE { dst, idx, .. } if packed && scalar(state.get(idx)) => {
                                    state.remove(dst);
                                }
                                // indexed_storage_access lowers this to a checked
                                // word load, with no ownership operation. Preserve
                                // the selected header only for a known integer
                                // index and a destination distinct from its aliases.
                                I::GetE { dst, idx, .. }
                                    if matches!(state.get(arr),
                                        Some(SelectedContainer::Array(ArrayResultFact::List)))
                                        && scalar(state.get(idx))
                                        && scalar(state.get(dst)) =>
                                {
                                    let facts = local.get_or_insert_with(ArrayResultFacts::default);
                                    for previous in &body[observed..pc] {
                                        facts.observe(previous);
                                    }
                                    observed = pc;
                                    if matches!(facts.get(*idx), Some(ArrayResultFact::Integer(_))) {
                                        state.remove(dst);
                                    } else {
                                        observe(pc, Event::Clear(state, "no local integer index"));
                                        state.clear();
                                    }
                                }
                                _ => {
                                    observe(pc, Event::Clear(state, "unproved read or write"));
                                    state.clear();
                                }
                            }
                        }
                        // The allocation itself establishes the representation.
                        // The length hint only selects its compatible operation.
                        // Calls, exposed references and indirect writes still
                        // discard this proof, including on loop backedges.
                        I::NewList { dst, .. } => {
                            observe(pc, Event::Clear(state, "allocation"));
                            state.clear();
                            state.insert(*dst, SelectedContainer::LocalList);
                            observe(pc, Event::Defined(*dst));
                        }
                        // ListPush can grow the buffer but leaves the
                        // newly allocated List header in its original slot.
                        // Publishing a tracked value is not covered here.
                        I::ListPush { list, val }
                            if matches!(state.get(list), Some(SelectedContainer::LocalList))
                                && scalar(state.get(val)) => {}
                        // A repeated scalar initializer clones its element before
                        // each push. A concrete inline number copies by identity:
                        // it cannot release a disjoint header on the backedge.
                        // Keep only the local header proof, with no new authority
                        // for element access, length, or selected call results.
                        I::CloneTyped { src, dst, type_ref }
                            if PackedElement::for_element(type_ref).is_some()
                                && !state.contains_key(src)
                                && !state.contains_key(dst) =>
                        {
                            state.retain(|reg, fact| {
                                let keep = matches!(fact, SelectedContainer::LocalList);
                                if !keep { observe(pc, Event::Killed(*reg, "typed clone")); }
                                keep
                            });
                        }
                        I::MemExtended { sub_op, .. }
                            if *sub_op == MemSubOpcode::NewByteList.to_byte() =>
                        {
                            observe(pc, Event::Clear(state, "byte allocation"));
                            state.clear();
                            if let Some(Assignment::Overwrite(dst)) =
                                Operands::decode(op).map(|roles| roles.assignment)
                            {
                                state.insert(dst, SelectedContainer::LocalList);
                                observe(pc, Event::Defined(dst));
                            }
                        }
                        I::Call { dst, func_id, args } => {
                            observe(pc, Event::Clear(state, "call"));
                            state.clear();
                            if let Some(result) = selected(*func_id, args.count) {
                                state.insert(*dst, result);
                                observe(pc, Event::Defined(*dst));
                            }
                        }
                        I::Mov { dst, src } => {
                            let known = state.get(src).copied();
                            if state.remove(dst).is_some() && known.is_none() {
                                observe(pc, Event::Killed(*dst, "move from unknown source"));
                            }
                            if let Some(result) = known && state.len() < 64 {
                                state.insert(*dst, result);
                                observe(pc, Event::Defined(*dst));
                            }
                        }
                        // A compiler-generated cleanup prologue may make the
                        // successful path non-linear in emission order. Integer
                        // arithmetic on unrelated registers cannot alter the
                        // selected result, but always kills its destination.
                        I::BinaryI { dst, a, .. } | I::Bitwise { dst, a, .. }
                        | I::UnaryI { dst, src: a, .. } => {
                            use verum_vbc::instruction::BitwiseOp;
                            // A contradictory use cannot fall back to a generic
                            // List probe when a different producer is certified.
                            let rhs = match op {
                                I::Bitwise { op: BitwiseOp::Not, .. } => None,
                                I::BinaryI { b, .. } | I::Bitwise { b, .. } => Some(b),
                                _ => None, // UnaryI has no right operand.
                            };
                            for &reg in std::iter::once(a).chain(rhs) {
                                if matches!(state.get(&reg), Some(SelectedContainer::Array(_)
                                    | SelectedContainer::FreshPacked(_)))
                                {
                                    conflict.get_or_insert((pc, reg, "array result used as an integer"));
                                }
                            }
                            if !scalar(state.get(a)) || rhs.is_some_and(|b| !scalar(state.get(b))) {
                                observe(pc, Event::Clear(state, "non-scalar operand"));
                                state.clear();
                            } else if matches!(state.remove(dst), Some(SelectedContainer::Array(_)
                                | SelectedContainer::FreshPacked(_) | SelectedContainer::ReplacedByInteger))
                            {
                                // Keep the scalar through moves and joins, but
                                // allow a new producer to reuse this register.
                                state.insert(*dst, SelectedContainer::ReplacedByInteger);
                            }
                        }
                        I::LoadI { dst, .. } | I::LoadSmallI { dst, .. }
                        | I::LoadK { dst, .. } | I::LoadUnit { dst }
                        | I::LoadTrue { dst } | I::LoadFalse { dst }
                        | I::CmpI { dst, .. } | I::CmpU { dst, .. } => {
                            if state.remove(dst).is_some() {
                                observe(pc, Event::Killed(*dst, "register overwritten"));
                            }
                        }
                        I::DropTyped { src, type_ref } if verum_vbc::drop_plan::has_trivial_cleanup(type_ref) => {
                            if state.remove(src).is_some() {
                                observe(pc, Event::Killed(*src, "register dropped"));
                            }
                        }
                        I::Jmp { .. } | I::JmpIf { .. } | I::JmpNot { .. }
                        | I::JmpCmp { .. } | I::Switch { .. } | I::Nop
                        | I::TryBegin { .. } | I::TryEnd => {}
                        // Includes indirect writes, references, calls through a
                        // value and destruction that can invoke user code.
                        _ => {
                            observe(pc, Event::Clear(state, "opaque operation"));
                            state.clear();
                        }
                    }
                }
            },
            |prior, incoming| {
                let count = prior.len();
                prior.retain(|register, result| incoming.get(register) == Some(&*result));
                count != prior.len()
            },
        )?;
        Ok(SelectedInputs {
            inputs: (proven && conflict.is_none()).then_some(inputs),
            conflict,
        })
    }
}

/// Track the immediate argument preparation, not merely the register that
/// happened to carry a borrow. No second operand of this call may reach
/// the owner, even through a possible alias on one incoming branch.
fn sole_list_argument_site(
    tail: &[I],
    slots: &Slots,
    bit: u64,
    reference: Reg,
    exposed: &Set<Reg>,
) -> Maybe<(usize, usize)> {
    let owner = |reg: Reg| {
        slots
            .get(&reg)
            .is_some_and(|origin| origin.possible & bit != 0)
    };
    if owner(reference) || exposed.contains(&reference) {
        return None;
    }
    let mut views = Set::from_iter([reference]);
    for (offset, op) in tail.iter().take(64).enumerate() {
        match op {
            I::Mov { dst, src } if !owner(*src) && !owner(*dst) => {
                if views.contains(src) {
                    if exposed.contains(dst) {
                        return None;
                    }
                    views.insert(*dst);
                } else {
                    views.remove(dst);
                }
            }
            I::Call { args, .. } => {
                if args
                    .start
                    .0
                    .checked_add(u16::from(args.count.saturating_sub(1)))
                    .is_none()
                    || args.iter().any(owner)
                {
                    return None;
                }
                let mut matched = None;
                for (index, arg) in args.iter().enumerate() {
                    if views.contains(&arg) {
                        if matched.is_some() {
                            return None;
                        }
                        matched = Some(index);
                    }
                }
                return matched.map(|index| (offset, index));
            }
            _ => return None,
        }
    }
    None
}

fn sole_list_argument(
    tail: &[I],
    slots: &Slots,
    bit: u64,
    reference: Reg,
    exposed: &Set<Reg>,
) -> bool {
    sole_list_argument_site(tail, slots, bit, reference, exposed).is_some()
}

impl InstructionFlow {
    /// A scalar List may leave the conversion loop through a whole shared
    /// borrow. Reuse the packed projection origin lattice, including may-alias
    /// kills at joins. A first exposure consumes the proof for every alias.
    pub(in crate::llvm) fn scalar_list_borrows(
        &self,
        body: &[I],
        calls: &Map<usize, crate::llvm::array_storage::scalar_lists::ScalarList>,
    ) -> Result<Map<usize, (Reg, crate::llvm::array_storage::ByteView)>> {
        use crate::llvm::array_storage::{ByteInitializer, ByteView, ViewStorage};
        let mut inputs = Map::new();
        if calls.is_empty()
            || calls.len() > u64::BITS as usize
            || body.len() > 4096
            || !body.iter().any(|op| matches!(op, I::Ref { .. }))
        {
            return Ok(inputs);
        }
        let mut sites = Map::new();
        let mut shapes = List::new();
        let mut exposed = Set::new();
        let mut roles = List::with_capacity(body.len());
        for (pc, op) in body.iter().enumerate() {
            if let I::Call { dst, args, .. } = op
                && let Some(source) = calls.get(&pc)
                && source.maximum == u64::from(u8::MAX)
            {
                sites.insert(pc, 1u64 << shapes.len());
                shapes.push(ByteView {
                    count: source.length,
                    storage: ViewStorage::List {
                        arguments: args.count,
                    },
                    initializer: Some(ByteInitializer {
                        instruction: pc,
                        target: source.target,
                        destination: *dst,
                    }),
                });
            }
            let operands = match op {
                I::TryBegin { .. } | I::TryEnd => Some(Operands::default()),
                _ => Operands::decode(op),
            };
            if let Some(operands) = &operands
                && operands.takes_places
                && !matches!(op, I::Ref { .. } | I::Call { .. })
            {
                exposed.extend(operands.escapes.iter().copied());
            }
            roles.push(operands);
        }
        if shapes.is_empty() {
            return Ok(inputs);
        }
        self.propagate(
            body,
            Some(Slots::new()),
            &None,
            |block, state| {
                let end = block.end;
                for pc in block {
                    inputs.remove(&pc);
                    let Some(op) = &roles[pc] else {
                        *state = None;
                        continue;
                    };
                    let Some(slots) = state.as_mut() else {
                        continue;
                    };
                    if let I::Ref { dst, src } = body[pc]
                        && src != dst
                        && let Some(site) = slots
                            .get(&src)
                            .and_then(|origin| origin.exact.checked_ilog2())
                        && sole_list_argument(
                            &body[pc + 1..end],
                            slots,
                            1u64 << site,
                            dst,
                            &exposed,
                        )
                    {
                        inputs.insert(pc, (src, shapes[site as usize]));
                    }
                    let mut released = op
                        .escapes
                        .iter()
                        .chain(op.projection.iter())
                        .chain(op.packed_base.iter())
                        .filter_map(|reg| slots.get(reg))
                        .fold(0, |mask, origin| mask | origin.possible);
                    // GetE is checked separately. Unlike a read, Len and SetE
                    // are not part of the proven conversion.
                    if let I::SetE { arr, .. } | I::Len { arr, .. } = body[pc] {
                        released |= slots.get(&arr).map_or(0, |origin| origin.possible);
                    }
                    invalidate(slots, released);
                    let (dst, value) = match op.assignment {
                        Assignment::None => continue,
                        Assignment::OverwriteRange(range) => {
                            for dst in range.iter() {
                                slots.remove(&dst);
                            }
                            continue;
                        }
                        Assignment::OverwritePair(a, b) => {
                            slots.remove(&a);
                            slots.remove(&b);
                            continue;
                        }
                        Assignment::Overwrite(dst) | Assignment::Allocate(dst) => {
                            let bit = sites.get(&pc).copied().unwrap_or(0);
                            invalidate(slots, bit);
                            (
                                dst,
                                Origins {
                                    possible: bit,
                                    exact: bit,
                                },
                            )
                        }
                        Assignment::Move(dst, src) => {
                            (dst, slots.get(&src).copied().unwrap_or_default())
                        }
                    };
                    if value.possible == 0 {
                        slots.remove(&dst);
                    } else {
                        slots.insert(dst, value);
                        if exposed.contains(&dst) {
                            invalidate(slots, value.possible);
                        }
                    }
                    if slots.len() > 128 {
                        *state = None;
                    }
                }
            },
            |previous, incoming| match (previous.as_mut(), incoming) {
                (Some(prior), Some(next)) => merge(prior, next),
                (Some(_), None) => {
                    *previous = None;
                    true
                }
                _ => false,
            },
        )?;
        Ok(inputs)
    }

    /// A proven packed byte-array return may be borrowed as a whole shared
    /// view (`&key`) into a `byte_views` callee (T5575). Reuse the exact
    /// origin lattice and single-use call argument check from `scalar_list_borrows`;
    /// the caller also registers the producing call site in `projection_calls`
    /// so `NativeCallAuthority::verify_byte_copies` rechecks the native edge.
    pub(in crate::llvm) fn packed_return_borrows(
        &self,
        body: &[I],
        calls: &Map<usize, (Reg, verum_vbc::module::FunctionId, u64)>,
    ) -> Result<
        Map<
            usize,
            (
                Reg,
                crate::llvm::array_storage::ByteView,
                usize,
                Reg,
                verum_vbc::module::FunctionId,
                usize,
                usize,
            ),
        >,
    > {
        use crate::llvm::array_storage::{ByteView, ViewStorage};
        let mut inputs = Map::new();
        if calls.is_empty()
            || calls.len() > u64::BITS as usize
            || body.len() > 4096
            || !body.iter().any(|op| matches!(op, I::Ref { .. }))
        {
            return Ok(inputs);
        }
        let cleanups = super::unwind_cleanup_ranges(body);
        let mut sites = Map::new();
        let mut shapes = List::new();
        let mut exposed = Set::new();
        let mut roles = List::with_capacity(body.len());
        for (pc, op) in body.iter().enumerate() {
            if let I::Call { dst, .. } = op
                && let Some(&(call_dst, target, count)) = calls.get(&pc)
                && *dst == call_dst
            {
                sites.insert(pc, 1u64 << shapes.len());
                shapes.push((
                    ByteView {
                        count,
                        storage: ViewStorage::Cell(1),
                        initializer: None,
                    },
                    pc,
                    call_dst,
                    target,
                ));
            }
            let cleanup_control = match op {
                I::TryBegin { handler_offset } => pc
                    .checked_add_signed(*handler_offset as isize)
                    .is_some_and(|handler| cleanups.contains_key(&handler)),
                I::TryEnd | I::RethrowException => !cleanups.is_empty(),
                _ => false,
            };
            let operands = if cleanup_control {
                Some(Operands::default())
            } else {
                Operands::for_returned_projection(op)
            };
            if let Some(operands) = &operands
                && operands.takes_places
                && !matches!(op, I::Ref { .. } | I::Call { .. })
            {
                exposed.extend(operands.escapes.iter().copied());
            }
            roles.push(operands);
        }
        if shapes.is_empty() {
            return Ok(inputs);
        }
        self.propagate(
            body,
            Some(Slots::new()),
            &None,
            |block, state| {
                let end = block.end;
                for pc in block {
                    inputs.remove(&pc);
                    let Some(op) = &roles[pc] else {
                        *state = None;
                        continue;
                    };
                    let Some(slots) = state.as_mut() else {
                        continue;
                    };
                    if let I::Ref { dst, src } = body[pc]
                        && src != dst
                        && let Some(site) = slots
                            .get(&src)
                            .and_then(|origin| origin.exact.checked_ilog2())
                        && let Some((call_offset, arg_index)) = sole_list_argument_site(
                            &body[pc + 1..end],
                            slots,
                            1u64 << site,
                            dst,
                            &exposed,
                        )
                    {
                        let (view, call_pc, call_dst, target) = shapes[site as usize];
                        let consumer_pc = pc + 1 + call_offset;
                        inputs.insert(pc, (src, view, call_pc, call_dst, target, consumer_pc, arg_index));
                    }
                    let mut released = op
                        .escapes
                        .iter()
                        .chain(op.projection.iter())
                        .chain(op.packed_base.iter())
                        .filter_map(|reg| slots.get(reg))
                        .fold(0, |mask, origin| mask | origin.possible);
                    if let I::SetE { arr, .. } | I::Len { arr, .. } = body[pc] {
                        released |= slots.get(&arr).map_or(0, |origin| origin.possible);
                    }
                    invalidate(slots, released);
                    let (dst, value) = match op.assignment {
                        Assignment::None => continue,
                        Assignment::OverwriteRange(range) => {
                            for dst in range.iter() {
                                slots.remove(&dst);
                            }
                            continue;
                        }
                        Assignment::OverwritePair(a, b) => {
                            slots.remove(&a);
                            slots.remove(&b);
                            continue;
                        }
                        Assignment::Overwrite(dst) | Assignment::Allocate(dst) => {
                            let bit = sites.get(&pc).copied().unwrap_or(0);
                            invalidate(slots, bit);
                            (
                                dst,
                                Origins {
                                    possible: bit,
                                    exact: bit,
                                },
                            )
                        }
                        Assignment::Move(dst, src) => {
                            (dst, slots.get(&src).copied().unwrap_or_default())
                        }
                    };
                    if value.possible == 0 {
                        slots.remove(&dst);
                    } else {
                        slots.insert(dst, value);
                        if exposed.contains(&dst) {
                            invalidate(slots, value.possible);
                        }
                    }
                    if slots.len() > 128 {
                        *state = None;
                    }
                }
            },
            |previous, incoming| match (previous.as_mut(), incoming) {
                (Some(prior), Some(next)) => merge(prior, next),
                (Some(_), None) => {
                    *previous = None;
                    true
                }
                _ => false,
            },
        )?;
        Ok(inputs)
    }
}
