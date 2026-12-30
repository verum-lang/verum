//! A bounded fork of the caller's scalar values while its producer
//! still owns the current frame. There is no release or allocator call
//! here. An early exit abandons the entire fork, including the first
//! method, before any write to the caller.
use super::super::{VALUES, Value, may_publish};
use super::{Cache, Exit, InterpreterState, Maybe, Reg, ValueDef};
use crate::interpreter::{registers::GEN_MAX, transient::ObserverAdmission};

// This bounds speculation independently of the wire consumer's certificate.
// There can be at most one forward test between successive call sites.
pub(super) const METHOD_LIMIT: usize = 8;

const WIDTH: usize = u32::BITS as usize;
const CALLEE: usize = 48;

pub(in crate::interpreter) struct ObserverImage {
    pub(in crate::interpreter) slots: [Value; WIDTH],
    pub(in crate::interpreter) written: u32,
    pub(in crate::interpreter) drops: [u8; WIDTH],
    pub(in crate::interpreter) increments: [u16; CALLEE],
    pub(in crate::interpreter) width: usize,
    pub(in crate::interpreter) resume: u32,
    pub(in crate::interpreter) due: u64,
    #[cfg(feature = "heap_census")]
    probes: [Maybe<(u32, super::FunctionId)>; METHOD_LIMIT],
    #[cfg(feature = "heap_census")]
    backedge: Maybe<super::FunctionId>,
}

impl ObserverImage {
    fn set(&mut self, reg: Reg, value: Value) {
        self.written |= 1 << reg.0;
        self.slots[usize::from(reg.0)] = value;
    }

    fn get(&self, state: &InterpreterState, base: u32, reg: Reg) -> Value {
        if self.written & (1 << reg.0) != 0 {
            self.slots[usize::from(reg.0)]
        } else {
            state.registers.get(base, reg)
        }
    }
}

impl Cache {
    /// Use the consumer's exact ordered obligations. Every continuation
    /// must reach its own linked site in this invocation. On a side exit,
    /// discard all staged values and leave the original watch available.
    pub(in crate::interpreter) fn preview_observers(
        &self,
        state: &InterpreterState,
        admission: ObserverAdmission<'_>,
    ) -> Maybe<ObserverImage> {
        let slot = admission.slot;
        let [owner, condition, projection] = admission.operands;
        let value = admission.payload;
        let obligations = admission.resumes();
        let flow = self.graphs.get(usize::from(slot))?;
        let parent = state.call_stack.parent()?;
        let producer = state.call_stack.current()?;
        let base = parent.reg_base;
        let prefix = match flow.observer_backedge {
            Some((n, pc)) if usize::from(n) < flow.blocks.len() && pc < flow.header => {
                usize::from(n)
            }
            Some(_) => return None,
            None => flow.blocks.len(),
        };
        if obligations.is_empty()
            || obligations.len() > METHOD_LIMIT
            || prefix < obligations.len()
            || prefix >= 2 * obligations.len()
            || flow.header != admission.start
            || usize::from(parent.reg_count) > WIDTH
            || base.checked_add(u32::from(parent.reg_count))? != producer.reg_base
            || producer.reg_base as usize > state.registers.top()
            || flow.observer != Some(parent.function)
            || flow.receiver != owner
            || flow.writes
            || !value.is_inline_int()
            || [owner, condition, projection]
                .iter()
                .any(|r| r.0 >= parent.reg_count)
            || owner == condition
            || owner == projection
        {
            return None;
        }
        let mut image = ObserverImage {
            slots: [Value::unit(); WIDTH],
            written: 0,
            #[cfg(feature = "heap_census")]
            probes: [None; METHOD_LIMIT],
            #[cfg(feature = "heap_census")]
            backedge: None,
            drops: [0; WIDTH],
            increments: [0; CALLEE],
            width: 0,
            resume: flow.header,
            due: admission.due,
        };
        image.set(owner, Value::unit());
        image.set(condition, Value::from_bool(false));
        image.set(projection, value);
        let mut due = admission.stage_guard(
            state,
            base,
            crate::interpreter::dispatch_table::POLL_MASK,
            |reg, v| {
                if reg == owner || reg.0 >= parent.reg_count {
                    return None;
                }
                image.set(reg, v);
                Some(())
            },
        )?;
        let mut calls = 0;
        let mut lanes = [Value::unit(); VALUES];
        for (n, block) in flow.blocks.iter().enumerate() {
            let plan = &block.plan;
            if block.pc != image.resume
                || plan.values.len() > VALUES
                || plan.owners.len() > super::super::super::LISTS
                || plan.stores != 0
                || plan.owners.iter().any(|o| {
                    o.root().0 >= parent.reg_count || image.written & (1 << o.root().0) != 0
                })
            {
                return None;
            }
            let mut ready = 0;
            for (i, node) in plan.values.iter().enumerate() {
                if let ValueDef::IntegerInput(r) | ValueDef::Input(r) = *node {
                    if r.0 >= parent.reg_count {
                        return None;
                    }
                    let v = image.get(state, base, r);
                    if !v.is_inline_int()
                        && (!v.is_float() || matches!(node, ValueDef::IntegerInput(_)))
                    {
                        return None;
                    }
                    lanes[i] = v;
                    ready |= 1_u64 << i;
                }
            }
            plan.evaluate_at(state, base, &mut lanes, None, ready, None)?;
            due = due.checked_add(u64::from(plan.steps))?;
            // Read each retiring version before a later definition can
            // replace its slot. A caller input not defined on the executed
            // trace is never authority for a typed retirement.
            for drop in &block.drops {
                if drop.reg.0 >= parent.reg_count || drop.reg == owner {
                    return None;
                }
                let v = match drop.source {
                    Some(id) if usize::from(id) < plan.values.len() => lanes[usize::from(id)],
                    None if image.written & (1 << drop.reg.0) != 0 => {
                        image.slots[usize::from(drop.reg.0)]
                    }
                    _ => return None,
                };
                if !(if drop.float {
                    v.is_float()
                } else {
                    v.is_inline_int()
                }) {
                    return None;
                }
            }
            // Every retirement must have a replacement in this block,
            // even if the slot was also written on a preceding edge.
            let mut replaced = 0_u32;
            for &(r, id) in &plan.outputs {
                if r.0 >= parent.reg_count || usize::from(id) >= plan.values.len() {
                    return None;
                }
                image.set(r, lanes[usize::from(id)]);
                replaced |= 1 << r.0;
            }
            for &super::super::Retirement { reg: r, .. } in &block.drops {
                if r.0 >= parent.reg_count || replaced & (1 << r.0) == 0 {
                    return None;
                }
                let drop = &mut image.drops[usize::from(r.0)];
                *drop = drop.checked_add(1)?;
                if state
                    .registers
                    .get_generation(base.checked_add(u32::from(r.0))?)
                    > GEN_MAX - u32::from(*drop)
                {
                    return None;
                }
            }
            match block.exit {
                Exit::LeaveUnless {
                    test, take, next, ..
                } if calls != 0
                    && (calls < obligations.len() || n >= prefix)
                    && usize::from(test) < plan.values.len()
                    && usize::from(next) == n + 1
                    && lanes[usize::from(test)].is_truthy() == take =>
                {
                    image.resume = flow.blocks.get(n + 1)?.pc;
                }
                Exit::Method { site, next } => {
                    let (dst, result, resume, steps, increments, _target) =
                        site.preview(state, |r| image.get(state, base, r))?;
                    let terminal = calls + 1 == obligations.len();
                    if resume != u32::from(*obligations.get(calls)?)
                        || resume <= site.pc()
                        || terminal != (n + 1 == prefix)
                        || next.map(usize::from) != (!terminal).then_some(n + 1)
                    {
                        return None;
                    }
                    image.set(dst, result);
                    image.width = image.width.max(increments.len());
                    for (acc, delta) in image
                        .increments
                        .get_mut(..increments.len())?
                        .iter_mut()
                        .zip(increments)
                    {
                        *acc = acc.checked_add(*delta)?;
                    }
                    image.resume = resume;
                    due = due.checked_add(steps)?;
                    #[cfg(feature = "heap_census")]
                    {
                        *image.probes.get_mut(calls)? = Some((site.pc(), _target));
                    }
                    calls += 1;
                }
                Exit::Back
                    if n >= prefix && n + 1 == flow.blocks.len() && calls == obligations.len() =>
                {
                    image.resume = flow.observer_backedge?.1;
                    #[cfg(feature = "heap_census")]
                    {
                        image.backedge = Some(producer.function);
                    }
                }
                // In particular a return arm keeps the actual object.
                _ => return None,
            }
        }
        if calls != obligations.len()
            || (state.config.max_instructions != 0 && due > state.config.max_instructions)
            || !state
                .transient
                .local_lists
                .permits_preview(state, image.written)
            || !state
                .registers
                .after_producer(producer.reg_base, &image.increments[..image.width])
            || !may_publish(state, state.global_instruction_count, due)
        {
            return None;
        }
        image.due = due;
        Some(image)
    }
}

impl ObserverImage {
    // The original return just popped the producer. The epoch, inactive
    // slot capacity and total increments were reserved before the charge.
    // No call frame, permission or reference crosses the private interval.
    pub(in crate::interpreter) fn publish(self, state: &mut InterpreterState) {
        let base = state.reg_base();
        let top = state.registers.top() as u32;
        assert!(
            state
                .registers
                .try_retire_scalar_frames(top, &self.increments[..self.width])
        );
        let mut slots = self.written;
        while slots != 0 {
            let i = slots.trailing_zeros() as usize;
            slots &= slots - 1;
            let reg = Reg(i as u16);
            for _ in 0..self.drops[i] {
                super::super::cbgr::retire_register(&mut state.registers, base, reg);
            }
            state.registers.set(base, reg, self.slots[i]);
        }
        state.set_pc(self.resume);
        state.global_instruction_count = self.due;
        #[cfg(feature = "heap_census")]
        if let Some(caller) = state.call_stack.current() {
            if let Some(target) = self.backedge {
                state.heap.census_iteration_probe(
                    caller.function,
                    self.resume,
                    target,
                    "graph_observer_backedge",
                );
            }
            for (pc, target) in self.probes.into_iter().flatten() {
                state
                    .heap
                    .census_iteration_probe(caller.function, pc, target, "graph_method");
                state.heap.census_iteration_probe(
                    caller.function,
                    pc,
                    target,
                    "graph_private_method",
                );
            }
        }
    }
}

#[cfg(test)]
#[path = "../../../../../../../../tests/interpreter/observer_flow.rs"]
mod tests;
