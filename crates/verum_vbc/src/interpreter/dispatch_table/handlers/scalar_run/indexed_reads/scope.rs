//! Evaluate all indexed reads against private register versions. Publish
//! only after the producer, both returns and the allocator have committed.
use super::{
    DirectStores, InterpreterState, Maybe, Plan, ReadRoots, ReadScope, Reg, VALUES, Value, ValueDef,
    cbgr_helpers, transient,
};
use crate::interpreter::registers::{FrameSlots, GEN_MAX, SlotSet};

const SLOTS: usize = u64::BITS as usize;
const MAX_TURNS: usize = 64;

// Sparse rows are in SSA order, followed by retirements, outputs and
// the call suffix. A missing wide operand never falls back to a direct slot.
pub(super) enum Row<'a> {
    Linear,
    Narrow,
    Wide(&'a [u8]),
}

impl<'a> Row<'a> {
    #[inline]
    pub(super) fn take(&mut self, layout: &FrameSlots, reg: Reg) -> Maybe<usize> {
        let i = match self {
            Self::Linear | Self::Narrow => usize::from(reg.0),
            Self::Wide(bytes) => {
                let (&lane, rest) = bytes.split_first()?;
                *bytes = rest;
                usize::from(lane)
            }
        };
        debug_assert_eq!(layout.physical(i), reg);
        Some(i)
    }

    #[inline]
    pub(super) fn call_operands(self) -> &'a [u8] {
        match self {
            Self::Linear | Self::Narrow => &[],
            Self::Wide(bytes) => bytes,
        }
    }
}

pub(super) enum Inputs<'s, 'r> {
    Frame(u32),
    Closed(&'s Shadow, &'s mut Row<'r>),
}

impl Inputs<'_, '_> {
    // Read only on the definition's turn in the topological evaluator.
    // The block publishes its SSA outputs to the shadow after evaluation,
    // so every input still denotes the version at entry.
    #[inline]
    pub(super) fn read(
        &mut self,
        state: &InterpreterState,
        reg: Reg,
        integer: bool,
    ) -> Maybe<Value> {
        let value = match self {
            Self::Frame(base) => state.registers.get(*base, reg),
            Self::Closed(image, row) => {
                let i = row.take(&image.layout, reg)?;
                let value = image.input_at(state, reg, i);
                // Only a graph join can carry Bool and Unit. Never accept
                // a descriptor or admit Float as an integer operand.
                if !value.is_inline_int()
                    && !value.is_float()
                    && (matches!(row, Row::Linear) || !(value.is_bool() || value.is_unit()))
                {
                    return None;
                }
                value
            }
        };
        (!integer || value.is_inline_int()).then_some(value)
    }
}

impl Plan {
    // Binding and evaluation visit inputs in the same ascending SSA order.
    // The caller validates the entire read set before any turn can run.
    pub(super) fn link_inputs(
        &self,
        stores: bool,
        mut visit: impl FnMut(usize, Reg) -> Maybe<()>,
    ) -> Maybe<()> {
        for (id, node) in self.values.iter().enumerate() {
            match *node {
                ValueDef::IntegerInput(r) | ValueDef::Input(r) => visit(id, r)?,
                ValueDef::Store(..) if !stores => return None,
                _ => {}
            }
        }
        Some(())
    }

    // The producer and its cursor have no physical lifetime in this scope.
    // Reads from older frames must be immutable. read_roots validates the
    // live generation and protects both halves of each borrowed List
    // against stores here and in subsequent call continuations.
    pub(super) fn closed_roots<'a>(
        &self,
        state: &'a InterpreterState,
        base: u32,
    ) -> Maybe<ReadRoots<'a>> {
        for owner in &self.owners {
            let v = state.get_reg(owner.root());
            if v.is_regular_ptr() {
                continue;
            }
            if !state.registers.direct_access()
                || !cbgr_helpers::is_cbgr_ref(&v)
                || cbgr_helpers::is_cbgr_ref_mutable(v)
            {
                return None;
            }
            let (address, generation) = cbgr_helpers::decode_cbgr_ref(v);
            if generation == cbgr_helpers::CBGR_NO_CHECK_GENERATION || address >= base {
                return None;
            }
        }
        self.read_roots(state, base, ReadScope::Closed)
    }
}

pub(super) struct Shadow {
    #[cfg(feature = "heap_census")]
    pub(super) terminal_calls: super::graph::TerminalCalls,
    pub(super) layout: FrameSlots,
    written: u64,
    pub(super) accessed: u64,
    slots: [Value; SLOTS],
    drops: [u16; SLOTS],
    steps: u64,
    // Direct scalar plans may include a nested frame. Consecutive calls
    // reuse the same window above this caller, including iterator frames.
    increments: [u16; 48],
    width: usize,
}

impl Shadow {
    fn empty(steps: u64) -> Self {
        Self {
            #[cfg(feature = "heap_census")]
            terminal_calls: Default::default(),
            layout: FrameSlots::DIRECT,
            written: 0,
            // No deferred owner may cross a linear continuation without
            // a complete proof of its inputs and intermediate destinations.
            accessed: u64::MAX,
            slots: [Value::unit(); SLOTS],
            drops: [0; SLOTS],
            steps,
            increments: [0; 48],
            width: 0,
        }
    }

    pub(super) fn add_frame(&mut self, delta: &[u16]) -> Maybe<()> {
        for (total, amount) in self.increments.get_mut(..delta.len())?.iter_mut().zip(delta) {
            *total = total.checked_add(*amount)?;
        }
        self.width = self.width.max(delta.len());
        Some(())
    }

    #[inline]
    pub(super) fn input_at(&self, state: &InterpreterState, reg: Reg, i: usize) -> Value {
        if self.written & (1u64 << i) != 0 {
            self.slots[i]
        } else {
            state.get_reg(reg)
        }
    }

    // The linear plan has already checked every bit against its narrow frame.
    fn write(&mut self, reg: Reg, value: Value) {
        self.put(usize::from(reg.0), value);
    }

    pub(super) fn put(&mut self, i: usize, value: Value) -> u64 {
        let bit = 1u64 << i;
        self.written |= bit;
        self.slots[i] = value;
        bit
    }

    pub(super) fn retire_numeric(&mut self, i: usize) -> Maybe<()> {
        self.drops[i] = self.drops[i].checked_add(1)?;
        Some(())
    }

    fn admitted(
        state: &InterpreterState,
        owner: Reg,
        [result, cond, payload, index]: [Reg; 4],
        items: &[Value],
    ) -> Maybe<()> {
        let frame = state.call_stack.current()?;
        let valid = |r: Reg| r.0 < frame.reg_count;
        let independent = |r: Reg| valid(r) && r != owner && r != result;
        if !state.config.cbgr_enabled
            || state.config.count_instructions
            || state.config.trace_enabled
            || state.hessian_input.is_some()
            || state.task_may_suspend
            || state.turn_yielded
            || state.module.get_function(frame.function)?.register_count != frame.reg_count
            || !transient::verified_entry(state, frame.function)
            || !frame.parameter_convention_checked
            || frame.operand_end != u32::MAX
            || frame.reg_base.checked_add(u32::from(frame.reg_count))? as usize
                != state.registers.top()
            || state.config.typed_copy_limits.max_work == 0
            || items.is_empty()
            || items.len() > MAX_TURNS
            || !valid(owner)
            || !valid(result)
            || owner == result
            || ![cond, payload, index].into_iter().all(independent)
        {
            return None;
        }
        Some(())
    }

    // This method does not alter caller state or release an owner.
    // Inputs correspond to IsVar, GetVariantData and its first rename.
    // The producer remains responsible for receiver field updates, the
    // retired result slot and the exit decision. Neither private handle
    // may be observed by any input, output, read owner or drop here.
    fn preview(
        state: &InterpreterState,
        plan: &Plan,
        header: u32,
        owner: Reg,
        [result, cond, payload, index]: [Reg; 4],
        items: &[Value],
    ) -> Maybe<Self> {
        Self::admitted(state, owner, [result, cond, payload, index], items)?;
        let frame = state.call_stack.current()?;
        let independent = |r: Reg| r.0 < frame.reg_count && r != owner && r != result;
        if usize::from(frame.reg_count) > SLOTS
            || plan.stores != 0
            || plan.store_owners != 0
            || plan.values.is_empty()
            || plan.values.len() > VALUES
        {
            return None;
        }
        // A mixed read/float block already contains its backedge. The
        // other representation has a separate continuation and drop map.
        let tail = plan.continuation.as_deref();
        let (resume, retire) = plan.linear_exit();
        if resume != header || !retire.iter().copied().all(independent) {
            return None;
        }
        // A float suffix removes its retired destinations from the exit
        // map. Require a fresh prefix version in this very turn. Do not
        // infer freshness from the previous iteration's shadow or an
        // ambient scalar, and never retire an unowned incoming slot.
        if retire
            .iter()
            .any(|r| !plan.outputs.iter().any(|(dst, _)| dst == r))
        {
            return None;
        }
        let steps = (u64::from(plan.steps) + tail.map_or(0, |t| t.steps()))
            .checked_mul(items.len() as u64)?;
        let end = state.global_instruction_count.checked_add(steps)?;
        if state.config.max_instructions != 0 && end > state.config.max_instructions {
            return None;
        }
        let mut writable = 0_u64;
        let mut invalid = false;
        let mut mark = |reg: Reg| {
            if independent(reg) {
                writable |= 1u64 << reg.0;
            } else {
                invalid = true;
            }
        };
        for r in [cond, payload, index] {
            mark(r);
        }
        for &(r, lane) in &plan.outputs {
            // A temporary GetF is eligible only when the last definition
            // before the edge is scalar. Do not publish or retire a field.
            if matches!(plan.values.get(usize::from(lane))?, ValueDef::Field(_)) {
                return None;
            }
            mark(r);
        }
        if let Some(tail) = tail {
            tail.for_each_output(&plan.outputs, |&(r, _)| mark(r));
        }
        if invalid
            || plan.owners.iter().any(|o| {
                let r = o.root();
                !independent(r) || writable & (1u64 << r.0) != 0
            })
        {
            return None;
        }
        let mut image = Self::empty(steps);
        for &r in retire {
            let n = &mut image.drops[usize::from(r.0)];
            *n = n.checked_add(items.len() as u16)?;
        }
        // All roots are stable and disjoint from the write set. The owner
        // and cursor are virtual, and no heap write, poll or call can occur
        // until the whole image is accepted. Bounds and element types still
        // need checking at each dynamic index.
        let roots = plan.closed_roots(state, frame.reg_base)?;
        let mut lanes = [Value::unit(); VALUES];
        let mut stable = 0_u64;
        plan.link_inputs(false, |id, r| {
            if !independent(r) {
                return None;
            }
            if writable & (1u64 << r.0) == 0 {
                stable |= 1u64 << id;
            }
            Some(())
        })?;
        let mut ready = 0_u64;
        for (id, r) in tail.into_iter().flat_map(|t| t.external_inputs()) {
            if !independent(r) || id < plan.values.len() || id >= VALUES {
                return None;
            }
            ready |= 1u64 << id;
        }
        // Only the live loop-carried values are needed on an interior
        // turn. The immutable backedge names their last SSA definitions.
        // A side exit abandons this entire shadow, so the full set of
        // intermediate destinations is needed only on the final turn.
        let edge = plan.backedge.as_deref();
        if let Some(edge) = edge
            && (!edge.covers(plan) || edge.incoming != [result, cond, payload, index])
        {
            return None;
        }
        for (turn, &value) in items.iter().enumerate() {
            if !value.is_inline_int() {
                return None;
            }
            image.write(cond, Value::from_bool(false));
            image.write(payload, value);
            image.write(index, value);
            plan.evaluate_bound(
                state,
                Inputs::Closed(&image, &mut Row::Linear),
                &mut lanes,
                ready,
                None,
                &roots,
            )?;
            ready |= stable;
            if let Some(tail) = tail {
                for (id, r) in tail.external_inputs() {
                    // The suffix owns a separate operand contract. Its
                    // external inputs were validated against this narrow frame.
                    lanes[id] = image.input_at(state, r, usize::from(r.0));
                }
                tail.evaluate(&state.registers, frame.reg_base, &mut lanes, ready)?;
            }
            if let Some(edge) = edge
                && turn + 1 < items.len()
            {
                // No heap read is invariant. Reuse only checked pure
                // value numbers whose inputs are untouched by the cycle.
                ready |= edge.invariant;
                for (r, id) in edge.feedback() {
                    image.write(r, lanes[usize::from(id)]);
                }
            } else if let Some(tail) = tail {
                tail.for_each_output(&plan.outputs, |&(r, id)| {
                    image.write(r, lanes[usize::from(id)])
                });
            } else {
                for &(r, id) in &plan.outputs {
                    image.write(r, lanes[usize::from(id)]);
                }
            }
            for &r in retire {
                image.write(r, Value::unit());
            }
        }
        (image.written == writable).then_some(image)
    }
}

#[cfg(test)]
#[path = "../../../../../../tests/interpreter/indexed_scope.rs"]
mod tests;

// Valid only within the borrowing preflight. Keep the actual final
// values and all retirements through the producer budget check. No
// cached admission, register pointer or authority to skip New escapes.
#[must_use]
pub(in crate::interpreter) struct ClosedBody<'a> {
    registers: &'a crate::interpreter::RegisterFile,
    base: u32,
    image: Shadow,
    // The only admissible non-scalar output is a List value projected
    // from a checked, stable record. It cannot share a retired slot.
    descriptors: u64,
}

impl ClosedBody<'_> {
    #[cfg(feature = "heap_census")]
    pub(in crate::interpreter) fn terminal_calls(&self) -> super::graph::TerminalCalls {
        self.image.terminal_calls
    }

    pub(in crate::interpreter) fn frame_increments(&self) -> &[u16] {
        &self.image.increments[..self.image.width]
    }

    pub(in crate::interpreter) fn steps(&self) -> u64 {
        self.image.steps
    }

    pub(in crate::interpreter) fn written(&self) -> u64 {
        self.image.written
    }

    pub(in crate::interpreter) fn accessed(&self) -> u64 {
        self.image.accessed
    }

    pub(in crate::interpreter) fn permits_owner(
        &self,
        state: &InterpreterState,
        prefix: SlotSet<'_>,
    ) -> bool {
        state.transient.local_lists.permits_owner_prefix(
            state,
            prefix,
            self.image.layout.set(self.written()),
            self.image.layout.set(self.accessed()),
        )
    }

    // Consume once. No borrowed address, callee or register reference may
    // survive the preflight, only values and an exact retirement schedule.
    pub(in crate::interpreter) fn seal(
        self,
        frames: crate::interpreter::registers::LoopFrames,
    ) -> impl FnOnce(&mut crate::interpreter::RegisterFile) + use<> {
        let Self { base, image, .. } = self;
        move |registers| {
            registers.retire_loop(frames, &image.increments[..image.width]);
            image.publish(registers, base)
        }
    }

    pub(in crate::interpreter) fn accepts_slots(&self) -> bool {
        self.image.slot_updates().all(|(reg, value, drops)| {
            let scalar =
                value.is_inline_int() || value.is_float() || value.is_bool() || value.is_unit();
            let descriptor = self.image.layout.set(self.descriptors).contains(reg);
            if drops == 0 {
                scalar || (descriptor && value.is_regular_ptr())
            } else {
                scalar
                    && !descriptor
                    && self.registers.get_generation(self.base + u32::from(reg.0))
                        <= GEN_MAX - u32::from(drops)
            }
        })
    }
}

impl Shadow {
    fn slot_updates(&self) -> impl Iterator<Item = (Reg, Value, u16)> + '_ {
        let mut pending = self.written;
        std::iter::from_fn(move || {
            if pending == 0 {
                return None;
            }
            let i = pending.trailing_zeros() as usize;
            pending &= pending - 1;
            Some((self.layout.physical(i), self.slots[i], self.drops[i]))
        })
    }

    fn publish(&self, registers: &mut crate::interpreter::RegisterFile, base: u32) {
        for (reg, value, drops) in self.slot_updates() {
            if drops != 0 && !registers.try_retire_repeated_scalar(base + u32::from(reg.0), drops) {
                // Preserve ordinary retirement on a non-flat destination.
                for _ in 0..drops {
                    super::super::cbgr::retire_register(registers, base, reg);
                }
            }
            // Retirement writes Unit. A later SSA version, including one
            // produced on a different turn, belongs after every increment.
            if drops == 0 || !value.is_unit() {
                registers.set(base, reg, value);
            }
        }
    }
}

impl super::ProjectionEdge {
    #[cfg(feature = "heap_census")]
    pub(in crate::interpreter) fn uses_flow(self) -> bool {
        self.graph.is_some()
    }

    pub(in crate::interpreter) fn owner_stores(
        self,
        state: &InterpreterState,
        turns: usize,
    ) -> Maybe<usize> {
        match self.graph {
            Some(super::ProjectionGraph::Ordinary(i)) => state.transient.indexed_reads.graphs
                .get(usize::from(i))?.owner_stores(turns),
            Some(super::ProjectionGraph::Methods(_)) | None => Some(0),
        }
    }

    // A standalone preview cannot publish to the heap. Exercise that
    // boundary separately from the producer's exclusive owner transaction.
    #[cfg(test)]
    pub(in crate::interpreter) fn closed_body<'a, 'p>(
        self,
        state: &'a InterpreterState,
        header: u32,
        receiver: Reg,
        incoming: [Reg; 3],
        items: &[Value],
        prefix_writes: impl Into<SlotSet<'p>>,
    ) -> Maybe<ClosedBody<'a>> {
        self.stage_body(state, header, receiver, incoming, items, prefix_writes.into(), None)
    }

    pub(in crate::interpreter::dispatch_table::handlers) fn stage_body<'a>(
        self,
        state: &'a InterpreterState,
        header: u32,
        receiver: Reg,
        [result, cond, projection]: [Reg; 3],
        items: &[Value],
        prefix_writes: SlotSet<'_>,
        journal: Maybe<&mut DirectStores<'_>>,
    ) -> Maybe<ClosedBody<'a>> {
        if self.next <= header {
            return None;
        }
        let incoming = [result, cond, projection, self.dst];
        // Every immediate produced by the constructor must be replaced
        // before a block can access it.
        if !prefix_writes.only([receiver, result, cond]) {
            return None;
        }
        let cache = &state.transient.indexed_reads;
        let (image, descriptors) = match (self.graph, self.reads, self.linked) {
            (Some(slot), None, false) => {
                Shadow::admitted(state, receiver, incoming, items)?;
                let flow = match slot {
                    super::ProjectionGraph::Ordinary(i) => cache.graphs.get(usize::from(i))?,
                    super::ProjectionGraph::Methods(i) => cache.method_graphs.get(usize::from(i))?,
                };
                let mut image = Shadow::empty(0);
                let (steps, descriptors) = flow.preview_closed(
                    state, header, receiver, self.next, incoming, items, &mut image, journal,
                )?;
                image.steps = steps;
                (image, descriptors)
            }
            (None, Some(slot), true) if journal.is_none() => {
                let (key, start, plan) = cache.sites.get(usize::from(slot))?.as_ref()?;
                let plan = plan.as_ref()?;
                if *key != state.call_stack.current()?.function
                    || *start != self.next as usize
                    || plan.backedge.as_ref()?.incoming != incoming
                {
                    return None;
                }
                let mut image = Shadow::preview(state, plan, header, receiver, incoming, items)?;
                // Flow costs include the initial projection rename. A
                // linear plan starts one instruction later.
                image.steps = image.steps.checked_add(items.len() as u64)?;
                (image, 0)
            }
            _ => return None,
        };
        let due = state.global_instruction_count.checked_add(image.steps)?;
        if state.config.max_instructions != 0 && due > state.config.max_instructions {
            return None;
        }
        Some(ClosedBody {
            registers: &state.registers,
            base: state.reg_base(),
            image,
            descriptors,
        })
    }
}
