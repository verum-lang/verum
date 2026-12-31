//! Run a linked Flow on the caller's private scalar versions.
//! The link contains no addresses, values or claims about a future branch.
//! Execution can discard the whole image until the producer commits.
use super::super::{
    FunctionId, Heap, Owner,
    scope::{Inputs, Row, Shadow},
};
use super::{
    Calls, DirectStores, Exit, Flow, InterpreterState, List, Maybe, Reg, VALUES, Value, ValueDef,
};

use crate::interpreter::registers::FrameSlots;

// Entry, two arms, a join and up to two call continuations.
pub(super) const BLOCKS: usize = 6;

pub(super) struct Projection {
    caller: FunctionId,
    incoming: [Reg; 4],
    slots: u16,
    layout: FrameSlots,
    incoming_lanes: [u8; 3],
    // One byte per static access in a wide frame, in execution order
    // (SSA inputs by id, drops, outputs, call dst, positional call inputs).
    // Each branch starts at its own offset. Narrow frames use register
    // numbers directly and allocate nothing.
    positions: Heap<[u8]>,
    descriptors: u64,
    accessed: u64,
    stores: u8,
}

impl Projection {
    #[cfg(test)]
    pub(super) fn position_bytes(&self) -> usize {
        self.positions.len()
    }

    // A missing or displaced position rejects the entire preview. Never fall
    // back to an unlinked caller slot, even if it shares the same low bits.
    #[inline]
    fn call_lane(&self, positions: &[u8], operand: usize, reg: Reg) -> Maybe<usize> {
        if u32::from(self.slots) <= u64::BITS {
            return (reg.0 < self.slots).then_some(usize::from(reg.0));
        }
        let i = usize::from(*positions.get(operand)?);
        (self.layout.physical(i) == reg).then_some(i)
    }

    fn link(flow: &Flow, caller: FunctionId, incoming: [Reg; 4], slots: u16) -> Maybe<Self> {
        if flow.observer.is_some()
            || flow.blocks.len() > BLOCKS
            || (flow.calls == Calls::PrivateMethods && u32::from(slots) > u64::BITS)
            || flow.receiver.0 >= slots
        {
            return None;
        }
        // Admit a straight chain of scalar calls followed by a single
        // writing block. Every productive turn visits every root before
        // the first store. PrivateCall still rechecks each live target.
        let stores = if flow.writes {
            let (tail, prefix) = flow.blocks.as_slice().split_last()?;
            if !matches!(tail.exit, Exit::Back)
                || tail.plan.stores == 0
                || flow.calls != if prefix.is_empty() { Calls::None } else { Calls::Ordinary }
                || prefix.iter().enumerate().any(|(i, b)| {
                    !matches!(b.exit, Exit::Call { next, .. } if usize::from(next) == i + 1)
                })
                || flow.blocks.iter().map(|b| b.plan.owners.len()).sum::<usize>() > super::super::LISTS
            {
                return None;
            }
            tail.plan.stores
        } else {
            0
        };
        let [result, condition, projection, index] = incoming;
        // The same predicate validates every SSA input, owner root,
        // surviving register and call operand in every block. A retired
        // register is also an output, even after a later overwrite.
        let layout = std::cell::RefCell::new(FrameSlots::new(slots)?);
        let accessed = std::cell::Cell::new(0u64);
        let visit = |r: Reg| {
            let bit = layout.borrow_mut().insert(r)?;
            accessed.set(accessed.get() | bit);
            Some(bit)
        };
        if result == flow.receiver {
            return None;
        }
        visit(result)?;
        visit(flow.receiver)?;
        let scalar = |r: Reg| {
            if r == result || r == flow.receiver {
                return None;
            }
            visit(r)
        };
        let incoming_bits = [scalar(condition)?, scalar(projection)?, scalar(index)?];
        let mut writes = incoming_bits.into_iter().fold(0, |mask, bit| mask | bit);
        let mut roots = 0u64;
        let mut descriptors = 0u64;
        let mut retired = 0u64;
        // Reserve exactly one byte per wide operand. Link has already
        // computed row boundaries without fixing the physical layout.
        let wide = u32::from(slots) > u64::BITS;
        let count = flow.blocks.last()?.row(wide).end;
        let mut positions = List::from_elem(0u8, count).into_boxed_slice();
        let mut next = 0;
        for (n, block) in flow.blocks.iter().enumerate() {
            let plan = &block.plan;
            let expected = if n + 1 == flow.blocks.len() { stores } else { 0 };
            if plan.stores != expected
                || (plan.store_owners != 0) != (expected != 0)
                || plan.values.len() > VALUES
                || (flow.writes && plan.owners.iter().any(|o| !matches!(o, Owner::Register(_))))
            {
                return None;
            }
            for owner in &plan.owners {
                let r = owner.root();
                roots |= scalar(r)?;
            }
            // Insertions never move earlier lanes, including when the low
            // bits of two physical registers collide. Only this projection
            // owns these positions. Relinking builds a fresh table.
            let span = block.row(wide);
            if span.start != next {
                return None;
            }
            next = span.end;
            let mut row = positions.get_mut(span)?.iter_mut();
            let mut bind = |r| {
                let bit = scalar(r)?;
                if wide {
                    *row.next()? = bit.trailing_zeros() as u8;
                }
                Some(bit)
            };
            plan.link_inputs(flow.writes, |_, r| bind(r).map(|_| ()))?;
            for drop in &block.drops {
                // A later definition can replace Unit. It must still publish
                // this physical slot after the generation is advanced.
                plan.current(drop.reg)?;
                if let Some(id) = drop.source
                    && matches!(plan.values.get(usize::from(id))?, ValueDef::Field(_))
                {
                    return None;
                }
                retired |= bind(drop.reg)?;
            }
            for &(r, id) in &plan.outputs {
                let bit = bind(r)?;
                // A surviving GetF is the original List descriptor, never
                // its backing or the projected iterator. read_roots checks
                // both the immutable record and the live descriptor again
                // in this invocation. All other definitions are scalars.
                if let ValueDef::Field(slot) = *plan.values.get(usize::from(id))? {
                    if !matches!(plan.owners.get(usize::from(slot))?, Owner::Field(..)) {
                        return None;
                    }
                    descriptors |= bit;
                }
                writes |= bit;
            }
            // Keep the call suffix separate from the sequential block reads.
            // Its first position is the destination, the rest are addressed
            // by formal index. Visiting it does not authorize a target.
            match block.exit {
                Exit::Call { site, .. } => writes |= site.bind_operands(&mut bind)?,
                Exit::Method {
                    site,
                    next: Some(_),
                } if flow.calls == Calls::PrivateMethods => {
                    writes |= site.bind_operands(&mut bind)?
                }
                Exit::LeaveUnless { .. } if flow.calls == Calls::PrivateMethods => {}
                Exit::Method { .. } | Exit::LeaveUnless { .. } => return None,
                _ => {}
            }
            if row.len() != 0 {
                return None;
            }
        }
        (roots & writes == 0 && retired & descriptors == 0).then_some(Self {
            descriptors,
            caller,
            incoming,
            slots,
            incoming_lanes: incoming_bits.map(|bit| bit.trailing_zeros() as u8),
            positions,
            layout: layout.into_inner(),
            accessed: accessed.get(),
            stores,
        })
    }
}

impl Flow {
    pub(in super::super) fn owner_stores(&self, turns: usize) -> Maybe<usize> {
        usize::from(self.closed.as_deref()?.stores).checked_mul(turns)
    }

    pub(in super::super) fn bind_projection(
        &mut self,
        caller: FunctionId,
        incoming: [Reg; 4],
        slots: u16,
        methods: Maybe<([u16; 2], Maybe<(u16, u16)>)>,
    ) -> Maybe<()> {
        self.closed = Projection::link(self, caller, incoming, slots).map(Heap::new);
        let validated = match methods {
            Some((resumes, skip)) => self.checked_methods(resumes, skip),
            None => (self.calls != Calls::PrivateMethods).then_some(()),
        };
        // An ordinary flow may run without a closed projection. A rejected
        // method proof must not leave even a well-formed candidate usable.
        if validated.is_none() {
            self.closed = None;
        }
        validated
    }

    pub(in super::super) fn preview_closed(
        &self,
        state: &InterpreterState,
        header: u32,
        receiver: Reg,
        start: u32,
        incoming: [Reg; 4],
        items: &[Value],
        image: &mut Shadow,
        mut journal: Maybe<&mut DirectStores<'_>>,
    ) -> Maybe<(u64, u64)> {
        let proof = self.closed.as_deref()?;
        let parent = state.call_stack.current()?;
        if self.writes != journal.is_some()
            || proof.caller != parent.function
            || proof.slots != parent.reg_count
            || proof.incoming != incoming
            || self.header != header
            || self.receiver != receiver
            || self.blocks.first()?.pc != start
        {
            return None;
        }
        if !state
            .transient
            .local_lists
            .deferred
            .permits_closed_owner(state, proof.layout.set(proof.accessed).deferred_mask())
        {
            return None;
        }
        image.layout = proof.layout;
        image.accessed = proof.accessed;
        let [cond, projection, index] = proof.incoming_lanes.map(usize::from);
        let mut roots: [Maybe<super::super::ReadRoots<'_>>; BLOCKS] = [const { None }; BLOCKS];
        let mut calls = [const { None }; BLOCKS];
        let mut retirement = Default::default();
        let mut lanes = [Value::unit(); VALUES];
        let mut steps = 0u64;
        for &item in items {
            if !item.is_inline_int() {
                return None;
            }
            image.put(cond, Value::from_bool(false));
            image.put(projection, item);
            image.put(index, item);
            let mut fresh = 0u64;
            let mut at = 0;
            let mut choice = 0;
            loop {
                let block = self.blocks.get(at)?;
                let plan = &block.plan;
                // Resolve only taken arms. These borrows remain local to the
                // read-only preview and no block may rebind any of their roots.
                if roots[at].is_none() {
                    let mut local = plan.closed_roots(state, parent.reg_base)?;
                    if plan.stores != 0 {
                        // Append protection only, preserving the tail's local
                        // owner indices. All later turns read through the
                        // same address-ordered journal, even across calls.
                        for earlier in &roots[..at] {
                            let previous = earlier.as_ref()?;
                            let end = local.guarded.checked_add(previous.guarded)?;
                            local.fields.get_mut(local.guarded..end)?
                                .copy_from_slice(&previous.fields[..previous.guarded]);
                            local.protected.get_mut(local.guarded..end)?
                                .copy_from_slice(&previous.protected[..previous.guarded]);
                            local.guarded = end;
                        }
                    }
                    roots[at] = Some(local);
                }
                let mut row = if u32::from(proof.slots) <= u64::BITS {
                    Row::Narrow
                } else {
                    Row::Wide(proof.positions.get(block.row(true))?)
                };
                // A linked block consumes all entry versions in SSA order.
                // Only the linear continuation may carry invariant lanes.
                plan.evaluate_bound(
                    state,
                    Inputs::Closed(image, &mut row),
                    &mut lanes,
                    0,
                    journal.as_deref_mut(),
                    roots[at].as_ref()?,
                )?;
                for drop in &block.drops {
                    let i = row.take(&image.layout, drop.reg)?;
                    let bit = 1u64 << i;
                    let value = match drop.source {
                        Some(id) => lanes[usize::from(id)],
                        None if fresh & bit != 0 => image.input_at(state, drop.reg, i),
                        None => return None,
                    };
                    let valid = if drop.float {
                        value.is_float()
                    } else {
                        value.is_inline_int()
                    };
                    if !valid {
                        return None;
                    }
                    image.retire_numeric(i)?;
                    fresh &= !bit;
                }
                for &(reg, id) in &plan.outputs {
                    let i = row.take(&image.layout, reg)?;
                    fresh |= image.put(i, lanes[usize::from(id)]);
                }
                let operands = row.call_operands();
                debug_assert!(
                    operands.is_empty() || matches!(block.exit, Exit::Call { .. } | Exit::Method { .. })
                );
                // Flow::link accounts for the initial Mov and each taken opcode.
                // Add only the dynamic cost of the actual callee path.
                let next = match block.exit {
                    Exit::Next(n) => n,
                    Exit::Call { next, .. }
                    | Exit::Method {
                        next: Some(next), ..
                    } => {
                        let call = match &mut calls[at] {
                            Some(call) => call,
                            slot => {
                                let bound = match block.exit {
                                    Exit::Call { site, .. } => site.bind(state)?,
                                    Exit::Method { site, .. } => site.bind(
                                        state,
                                        proof.caller,
                                        self.blocks.get(usize::from(next))?.pc,
                                    )?,
                                    _ => return None,
                                };
                                if u32::from(proof.slots) > u64::BITS
                                    && operands.len() != 1 + bound.input_count()
                                {
                                    return None;
                                }
                                slot.insert(bound)
                            }
                        };
                        // A selected call may only read the operands admitted
                        // at link time. An absent lane invalidates the preview.
                        let missing = std::cell::Cell::new(false);
                        let (dst, result, extra, delta) = call.evaluate(&mut retirement, |id, reg| {
                            match proof.call_lane(operands, 1 + usize::from(id), reg) {
                                Some(i) => image.input_at(state, reg, i),
                                None => {
                                    missing.set(true);
                                    Value::unit()
                                }
                            }
                        })?;
                        if missing.get() {
                            return None;
                        }
                        image.add_frame(delta)?;
                        steps = steps.checked_add(extra)?;
                        fresh |= image.put(proof.call_lane(operands, 0, dst)?, result);
                        #[cfg(feature = "heap_census")]
                        {
                            // The binding in calls[at] is stable throughout
                            // this preview. Do not infer visits from turns.
                            let slot = image.terminal_calls[at].get_or_insert_with(|| {
                                let (pc, reason) = match block.exit {
                                    Exit::Call { site, .. } => (site.pc(), "terminal_owner_call"),
                                    Exit::Method { site, .. } => (site.pc(), "terminal_owner_method"),
                                    _ => unreachable!(),
                                };
                                (pc, call.target(), reason, 0)
                            });
                            slot.3 += 1;
                        }
                        next
                    }
                    Exit::Branch { test, arms } => {
                        choice = usize::from(lanes[usize::from(test)].is_truthy());
                        arms[choice]
                    }
                    Exit::LeaveUnless { test, take, next, .. } => {
                        // A side exit discards *every* turn. No method has
                        // published, no receipt has moved, and the ordinary
                        // New path still owns both the cleanup and the EH stack.
                        let result = lanes[usize::from(test)];
                        if !result.is_bool() || result.is_truthy() != take {
                            return None;
                        }
                        next
                    }
                    Exit::Back => break,
                    _ => return None,
                };
                if usize::from(next) <= at {
                    return None;
                }
                at = usize::from(next);
            }
            steps = steps.checked_add(u64::from(self.costs[choice]))?;
        }
        Some((steps, proof.descriptors))
    }
}
