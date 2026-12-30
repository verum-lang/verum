//! Evaluate all indexed reads against private register versions. Publish
//! only after the producer, both returns and the allocator have committed.
use super::{InterpreterState, Maybe, Plan, Reg, VALUES, Value, ValueDef, transient};
use crate::interpreter::registers::GEN_MAX;

const SLOTS: usize = u64::BITS as usize;
const MAX_TURNS: usize = 64;

struct Shadow {
    written: u64,
    slots: [Value; SLOTS],
    drops: [u16; SLOTS],
    steps: u64,
}

impl Shadow {
    fn input(&self, state: &InterpreterState, reg: Reg) -> Value {
        if self.written & (1u64 << reg.0) != 0 {
            self.slots[usize::from(reg.0)]
        } else {
            state.get_reg(reg)
        }
    }

    fn write(&mut self, reg: Reg, value: Value) {
        self.written |= 1u64 << reg.0;
        self.slots[usize::from(reg.0)] = value;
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
        let frame = state.call_stack.current()?;
        let valid = |r: Reg| r.0 < frame.reg_count && usize::from(r.0) < SLOTS;
        let independent = |r: Reg| valid(r) && r != owner && r != result;
        if usize::from(frame.reg_count) > SLOTS
            || !state.config.cbgr_enabled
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
            || plan.stores != 0
            || plan.store_owners != 0
            || items.is_empty()
            || items.len() > MAX_TURNS
            || !valid(owner)
            || !valid(result)
            || owner == result
            || ![cond, payload, index].into_iter().all(independent)
            || plan.values.is_empty()
            || plan.values.len() > VALUES
        {
            return None;
        }
        let tail = plan.continuation.as_deref()?;
        let (resume, retire) = tail.closed_exit();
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
        let steps = (u64::from(plan.steps) + tail.steps()).checked_mul(items.len() as u64)?;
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
        for &(r, _) in &plan.outputs {
            mark(r);
        }
        tail.for_each_output(&plan.outputs, |&(r, _)| mark(r));
        if invalid
            || plan.owners.iter().any(|o| {
                let r = o.root();
                !independent(r)
                    || writable & (1u64 << r.0) != 0
                    || !state.get_reg(r).is_regular_ptr()
            })
        {
            return None;
        }
        let mut image = Self {
            written: 0,
            slots: [Value::unit(); SLOTS],
            drops: [0; SLOTS],
            steps,
        };
        for &r in retire {
            let n = &mut image.drops[usize::from(r.0)];
            *n = n.checked_add(items.len() as u16)?;
        }
        // All roots are direct and disjoint from the write set. The owner
        // and cursor are virtual, and no heap write, poll or call can occur
        // until the whole image is accepted. Bounds and element types still
        // need checking at each dynamic index.
        let roots = plan.read_roots(state, frame.reg_base, None)?;
        let mut lanes = [Value::unit(); VALUES];
        let mut inputs = 0_u64;
        let mut varying = 0_u64;
        for (id, node) in plan.values.iter().enumerate() {
            match *node {
                ValueDef::IntegerInput(r) | ValueDef::Input(r) => {
                    if !independent(r) {
                        return None;
                    }
                    inputs |= 1u64 << id;
                    if writable & (1u64 << r.0) != 0 {
                        varying |= 1u64 << id;
                    }
                }
                ValueDef::Field(_) | ValueDef::Store(..) => return None,
                _ => {}
            }
        }
        let mut ready = inputs;
        for (id, r) in tail.external_inputs() {
            if !independent(r) || id >= VALUES {
                return None;
            }
            ready |= 1u64 << id;
        }
        for &value in items {
            if !value.is_inline_int() {
                return None;
            }
            image.write(cond, Value::from_bool(false));
            image.write(payload, value);
            image.write(index, value);
            let mut pending = inputs;
            while pending != 0 {
                let id = pending.trailing_zeros() as usize;
                pending &= pending - 1;
                let node = plan.values[id];
                let (ValueDef::IntegerInput(r) | ValueDef::Input(r)) = node else {
                    return None;
                };
                let v = image.input(state, r);
                if !v.is_inline_int()
                    && (matches!(node, ValueDef::IntegerInput(_)) || !v.is_float())
                {
                    return None;
                }
                lanes[id] = v;
            }
            inputs = varying;
            for (id, r) in tail.external_inputs() {
                lanes[id] = image.input(state, r);
            }
            plan.evaluate_bound(state, frame.reg_base, &mut lanes, ready, None, &roots)?;
            tail.evaluate(&state.registers, frame.reg_base, &mut lanes, ready)?;
            tail.for_each_output(&plan.outputs, |&(r, id)| {
                image.write(r, lanes[usize::from(id)])
            });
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
}

impl ClosedBody<'_> {
    pub(in crate::interpreter) fn steps(&self) -> u64 {
        self.image.steps
    }

    pub(in crate::interpreter) fn written(&self) -> u64 {
        self.image.written
    }

    // Consume once. No borrowed address, callee or register reference may
    // survive the preflight, only values and an exact retirement schedule.
    pub(in crate::interpreter) fn seal(
        self,
    ) -> impl FnOnce(&mut crate::interpreter::RegisterFile) + use<> {
        let Self { base, image, .. } = self;
        move |registers| image.publish(registers, base)
    }

    pub(in crate::interpreter) fn accepts_slots(&self) -> bool {
        self.image.slot_updates().all(|(reg, value, drops)| {
            if drops == 0 {
                value.is_inline_int() || value.is_float() || value.is_bool() || value.is_unit()
            } else {
                value.is_unit()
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
            Some((Reg(i as u16), self.slots[i], self.drops[i]))
        })
    }

    fn publish(&self, registers: &mut crate::interpreter::RegisterFile, base: u32) {
        for (reg, value, drops) in self.slot_updates() {
            if drops == 0 {
                registers.set(base, reg, value);
            } else if !registers.try_retire_repeated_scalar(base + u32::from(reg.0), drops) {
                // Preserve ordinary retirement on a non-flat destination.
                for _ in 0..drops {
                    super::super::cbgr::retire_register(registers, base, reg);
                }
            }
        }
    }
}

impl super::ProjectionEdge {
    pub(in crate::interpreter) fn closed_body<'a>(
        self,
        state: &'a InterpreterState,
        header: u32,
        receiver: Reg,
        [result, cond, projection]: [Reg; 3],
        items: &[Value],
        prefix_writes: u64,
    ) -> Maybe<ClosedBody<'a>> {
        let caller = state.call_stack.current()?.function;
        let (key, start, plan) = state
            .transient
            .indexed_reads
            .sites
            .get(usize::from(self.reads?))?
            .as_ref()?;
        if *key != caller || *start != self.next as usize || self.graph.is_some() {
            return None;
        }
        let plan = plan.as_ref()?;
        // The constructor's immediate definitions are private until the first IsVar.
        // Require that the incoming writes kill every such definition before access.
        let incoming = [result, cond, projection, self.dst];
        if !self.linked || plan.backedge.as_ref()?.incoming != incoming {
            return None;
        }
        let mut defined = 0u64;
        for r in [receiver, result, cond] {
            defined |= 1u64.checked_shl(r.0.into())?;
        }
        if prefix_writes & !defined != 0 {
            return None;
        }
        let mut image = Shadow::preview(state, plan, header, receiver, incoming, items)?;
        image.steps = image.steps.checked_add(items.len() as u64)?;
        let due = state.global_instruction_count.checked_add(image.steps)?;
        if state.config.max_instructions != 0 && due > state.config.max_instructions {
            return None;
        }
        Some(ClosedBody {
            registers: &state.registers,
            base: state.reg_base(),
            image,
        })
    }
}
