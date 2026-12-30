//! Run a linked Flow on the caller's private scalar versions.
//! The link contains no addresses, values or claims about a future branch.
//! Execution can discard the whole image until the producer commits.
use super::super::{FunctionId, Heap, Owner, scope::Shadow};
use super::{Calls, DirectStores, Exit, Flow, InterpreterState, Maybe, Reg, VALUES, Value, ValueDef};

use crate::interpreter::registers::FrameSlots;

// Entry, two arms, a join and up to two call continuations.
pub(super) const BLOCKS: usize = 6;

pub(super) struct Projection {
    caller: FunctionId,
    incoming: [Reg; 4],
    slots: u16,
    layout: FrameSlots,
    inputs: [u64; BLOCKS],
    descriptors: u64,
    accessed: u64,
    stores: u8,
}

impl Projection {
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
        let allowed = |r| scalar(r).is_some();
        let mut writes = scalar(condition)? | scalar(projection)? | scalar(index)?;
        let mut roots = 0u64;
        let mut descriptors = 0u64;
        let mut retired = 0u64;
        let mut inputs = [0; BLOCKS];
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
            for (id, def) in plan.values.iter().enumerate() {
                match *def {
                    ValueDef::IntegerInput(r) | ValueDef::Input(r) => {
                        scalar(r)?;
                        inputs[n] |= 1u64 << id;
                    }
                    ValueDef::Store(..) if !flow.writes => return None,
                    _ => {}
                }
            }
            for &(r, id) in &plan.outputs {
                let bit = scalar(r)?;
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
            for drop in &block.drops {
                // A later definition can replace Unit. It must still publish
                // this physical slot after the generation is advanced.
                plan.current(drop.reg)?;
                if let Some(id) = drop.source
                    && matches!(plan.values.get(usize::from(id))?, ValueDef::Field(_))
                {
                    return None;
                }
                retired |= scalar(drop.reg)?;
            }
            let dst = match block.exit {
                Exit::Call { site, .. } => site.scalar_destination(allowed)?,
                Exit::Method {
                    site,
                    next: Some(_),
                } if flow.calls == Calls::PrivateMethods => site.scalar_destination(allowed)?,
                Exit::LeaveUnless { .. } if flow.calls == Calls::PrivateMethods => continue,
                Exit::Method { .. } | Exit::LeaveUnless { .. } => return None,
                _ => continue,
            };
            writes |= scalar(dst)?;
        }
        (roots & writes == 0 && retired & descriptors == 0).then_some(Self {
            descriptors,
            caller,
            incoming,
            slots,
            inputs,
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
        match methods {
            Some((resumes, skip)) => self.checked_methods(resumes, skip),
            None => (self.calls != Calls::PrivateMethods).then_some(()),
        }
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
        let [_, cond, projection, index] = incoming;
        let mut roots: [Maybe<super::super::ReadRoots<'_>>; BLOCKS] = [const { None }; BLOCKS];
        let mut calls = [const { None }; BLOCKS];
        let mut retirement = Default::default();
        let mut lanes = [Value::unit(); VALUES];
        let mut steps = 0u64;
        for &item in items {
            if !item.is_inline_int() {
                return None;
            }
            image.write_graph(cond, Value::from_bool(false))?;
            image.write_graph(projection, item)?;
            image.write_graph(index, item)?;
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
                let ready = proof.inputs[at];
                image.bind_inputs::<true>(state, plan, ready, &mut lanes)?;
                plan.evaluate_bound(
                    state,
                    parent.reg_base,
                    &mut lanes,
                    ready,
                    journal.as_deref_mut(),
                    roots[at].as_ref()?,
                )?;
                for drop in &block.drops {
                    let bit = 1u64 << image.layout.lane(drop.reg)?;
                    let value = match drop.source {
                        Some(id) => lanes[usize::from(id)],
                        None if fresh & bit != 0 => image.input(state, drop.reg)?,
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
                    image.retire_numeric(drop.reg)?;
                    fresh &= !bit;
                }
                for &(reg, id) in &plan.outputs {
                    fresh |= image.write_graph(reg, lanes[usize::from(id)])?;
                }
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
                            slot => slot.insert(match block.exit {
                                Exit::Call { site, .. } => site.bind(state)?,
                                Exit::Method { site, .. } => site.bind(
                                    state,
                                    proof.caller,
                                    self.blocks.get(usize::from(next))?.pc,
                                )?,
                                _ => return None,
                            }),
                        };
                        // A selected call may only read the operands admitted
                        // at link time. An absent lane invalidates the preview.
                        let missing = std::cell::Cell::new(false);
                        let (dst, result, extra, delta) = call.evaluate(&mut retirement, |reg| {
                            image.input(state, reg).unwrap_or_else(|| {
                                missing.set(true);
                                Value::unit()
                            })
                        })?;
                        if missing.get() {
                            return None;
                        }
                        image.add_frame(delta)?;
                        steps = steps.checked_add(extra)?;
                        fresh |= image.write_graph(dst, result)?;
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
