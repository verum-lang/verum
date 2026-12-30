//! Run an existing read-only Flow on the caller's private scalar versions.
//! The link contains no addresses, values or claims about a future branch.
//! Execution can discard the whole image until the producer commits.
use super::super::{FunctionId, Heap, Owner, scope::Shadow};
use super::{Calls, Exit, Flow, InterpreterState, Maybe, Reg, VALUES, Value, ValueDef};

// Entry, two arms, a join and up to two call continuations.
const BLOCKS: usize = 6;

pub(super) struct Projection {
    caller: FunctionId,
    incoming: [Reg; 4],
    slots: u16,
    inputs: [u64; BLOCKS],
    descriptors: u64,
    accessed: u64,
}

impl Projection {
    fn link(flow: &Flow, caller: FunctionId, incoming: [Reg; 4], slots: u16) -> Maybe<Self> {
        if flow.writes
            || flow.observer.is_some()
            || flow.blocks.len() > BLOCKS
            || u32::from(slots) > u64::BITS
            || flow.receiver.0 >= slots
        {
            return None;
        }
        let [result, condition, projection, index] = incoming;
        // The same predicate validates every SSA input, owner root,
        // surviving register and call operand in every block. A retired
        // register is also an output, even after a later overwrite.
        let accessed = std::cell::Cell::new(1u64 << flow.receiver.0);
        let scalar = |r: Reg| {
            if r.0 >= slots || r == result || r == flow.receiver {
                return false;
            }
            accessed.set(accessed.get() | (1 << r.0));
            true
        };
        if result.0 >= slots
            || result == flow.receiver
            || ![condition, projection, index].into_iter().all(scalar)
        {
            return None;
        }
        let mut writes = (1u64 << condition.0) | (1u64 << projection.0) | (1u64 << index.0);
        let mut roots = 0u64;
        let mut descriptors = 0u64;
        let mut retired = 0u64;
        let mut inputs = [0; BLOCKS];
        for (n, block) in flow.blocks.iter().enumerate() {
            let plan = &block.plan;
            if plan.stores != 0 || plan.store_owners != 0 || plan.values.len() > VALUES {
                return None;
            }
            for owner in &plan.owners {
                let r = owner.root();
                if !scalar(r) {
                    return None;
                }
                roots |= 1u64 << r.0;
            }
            for (id, def) in plan.values.iter().enumerate() {
                match *def {
                    ValueDef::IntegerInput(r) | ValueDef::Input(r) => {
                        if !scalar(r) {
                            return None;
                        }
                        inputs[n] |= 1u64 << id;
                    }
                    ValueDef::Store(..) => return None,
                    _ => {}
                }
            }
            for &(r, id) in &plan.outputs {
                if !scalar(r) {
                    return None;
                }
                // A surviving GetF is the original List descriptor, never
                // its backing or the projected iterator. read_roots checks
                // both the immutable record and the live descriptor again
                // in this invocation. All other definitions are scalars.
                if let ValueDef::Field(slot) = *plan.values.get(usize::from(id))? {
                    if !matches!(plan.owners.get(usize::from(slot))?, Owner::Field(..)) {
                        return None;
                    }
                    descriptors |= 1u64 << r.0;
                }
                writes |= 1u64 << r.0;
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
                retired |= 1u64 << drop.reg.0;
            }
            let dst = match block.exit {
                Exit::Call { site, .. } => site.scalar_destination(scalar)?,
                Exit::Method {
                    site,
                    next: Some(_),
                } if flow.calls == Calls::PrivateMethods => site.scalar_destination(scalar)?,
                Exit::LeaveUnless { .. } if flow.calls == Calls::PrivateMethods => continue,
                Exit::Method { .. } | Exit::LeaveUnless { .. } => return None,
                _ => continue,
            };
            writes |= 1u64 << dst.0;
        }
        (roots & writes == 0 && retired & descriptors == 0).then_some(Self {
            descriptors,
            caller,
            incoming,
            slots,
            inputs,
            accessed: accessed.get() | (1 << result.0),
        })
    }
}

impl Flow {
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
    ) -> Maybe<(u64, u64)> {
        let proof = self.closed.as_deref()?;
        let parent = state.call_stack.current()?;
        if proof.caller != parent.function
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
            .permits_closed_owner(state, proof.accessed)
        {
            return None;
        }
        image.accessed = proof.accessed;
        let [_, cond, projection, index] = incoming;
        let mut roots = [const { None }; BLOCKS];
        let mut calls = [const { None }; BLOCKS];
        let mut lanes = [Value::unit(); VALUES];
        let mut steps = 0u64;
        for &item in items {
            if !item.is_inline_int() {
                return None;
            }
            image.write(cond, Value::from_bool(false));
            image.write(projection, item);
            image.write(index, item);
            let mut fresh = 0u64;
            let mut at = 0;
            let mut choice = 0;
            loop {
                let block = self.blocks.get(at)?;
                let plan = &block.plan;
                // Resolve only taken arms. These borrows remain local to the
                // read-only preview and no block may rebind any of their roots.
                if roots[at].is_none() {
                    roots[at] = Some(plan.closed_roots(state, parent.reg_base)?);
                }
                let ready = proof.inputs[at];
                image.bind_inputs::<true>(state, plan, ready, &mut lanes)?;
                plan.evaluate_bound(
                    state,
                    parent.reg_base,
                    &mut lanes,
                    ready,
                    None,
                    roots[at].as_ref()?,
                )?;
                for drop in &block.drops {
                    let bit = 1u64 << drop.reg.0;
                    let value = match drop.source {
                        Some(id) => lanes[usize::from(id)],
                        None if fresh & bit != 0 => image.input(state, drop.reg),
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
                    image.write(reg, lanes[usize::from(id)]);
                    fresh |= 1u64 << reg.0;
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
                        let (dst, result, extra, delta) =
                            call.evaluate(|reg| image.input(state, reg))?;
                        image.add_frame(delta)?;
                        steps = steps.checked_add(extra)?;
                        image.write(dst, result);
                        fresh |= 1u64 << dst.0;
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
