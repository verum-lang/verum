//! Close a dead sender slot at a successful return. Never drop or free an
//! object here. A proof of last use is not evidence that self was consumed.
use super::{
    InterpreterState, Locals, Maybe, OBJECT_HEADER_SIZE, Reg, Value, eligible, slot_generation,
};
use crate::interpreter::registers::after_typed_drop;
use crate::{
    TypeId,
    instruction::RegRange,
    interpreter::{
        heap::ObjectFlags,
        transient::{ProofSlots, ValueSite},
    },
};

#[derive(Default)]
pub(super) struct Handoffs {
    sites: ProofSlots<ValueSite, TypeId, 64>,
    pending: Maybe<Transfer>,
}

impl Handoffs {
    pub(super) fn cancel(&mut self) {
        self.pending = None;
    }
}

struct Transfer {
    site: ValueSite,
    owner: Value,
    extent: usize,
    sender: (u32, u16),
    receiver: (u32, u16),
}

fn scalar(v: Value) -> bool {
    v.is_inline_int() || v.is_bool() || v.is_float() || v.is_unit()
}

impl Transfer {
    fn intact(&self, state: &InterpreterState) -> Maybe<()> {
        let caller = state.call_stack.parent()?;
        let callee = state.call_stack.current()?;
        let key = self.site;
        let r = key.receiver;
        let base = callee.reg_base;
        let regs = &state.registers;
        let slot = u32::from(r.0);
        if state.call_stack.depth() != 2
            || caller.reg_base != 0
            || caller.function != key.caller
            || caller.pc != key.resume
            || caller.operand_end != u32::MAX
            || !caller.parameter_convention_checked
            || state.transient.local_lists.text_origin() != Some(key.caller)
            || caller.reg_count != state.module.get_function(key.caller)?.register_count
            || callee.function != key.target
            || callee.return_pc != key.resume
            || callee.return_reg != key.dst
            || callee.caller_base != 0
            || base != u32::from(caller.reg_count)
            || callee.operand_end != u32::MAX
            || callee.reg_count != state.module.get_function(key.target)?.register_count
            || !eligible(state, key.caller)
            || !eligible(state, key.target)
            || state.method_profile.is_some()
            || !state.config.cbgr_enabled
            || state.pending_call_witness.is_some()
            || state.exception_handlers.len() > 1
            || state.exception_handlers.peek().map(|h| h.handler_pc) != key.handler
            || state
                .exception_handlers
                .peek()
                .is_some_and(|h| h.stack_depth != 1 || h.reg_base != 0 || h.func_id != key.caller)
            || regs.top() != (base + u32::from(callee.reg_count)) as usize
            || regs.top() > 1024
            || regs.physical_slot(slot) != slot
            || state.call_stack.parent_receiver_may_be_borrowed(r)
            || slot_generation(state, 0, r)? != self.sender
            || regs.get(0, r).to_bits() != self.owner.to_bits()
        {
            return None;
        }

        Some(())
    }

    // A suspended caller cannot execute between selection and this check.
    // The leaf has no outward writes or calls, and reentry revokes the
    // receipt. Scan the register bank just once, at the actual commit.
    fn disjoint(&self, state: &InterpreterState) -> Maybe<()> {
        let regs = &state.registers;
        let slot = u32::from(self.site.receiver.0);
        let start = self.owner.as_ptr::<u8>().addr();
        let outside = |addr: usize| addr.wrapping_sub(start) >= self.extent;
        if !state.ambient_roots_disjoint(outside)
            || state.heap.has_projections(start)
            || (0..regs.top() as u32).any(|i| {
                if i == slot {
                    return false;
                }
                let v = regs.get_absolute(i);
                v.is_cbgr_regref() && v.cbgr_regref_abs() == slot
                    || v.is_cbgr_ref()
                    || !outside(v.to_bits() as usize)
                    || v.is_regular_ptr() && !outside(v.as_ptr::<u8>().addr())
                    || v.is_int() && !v.try_as_i64().is_some_and(|n| outside(n as usize))
            })
        {
            return None;
        }
        Some(())
    }

    fn stage(
        state: &mut InterpreterState,
        receiver: Reg,
        owner: Value,
        args: RegRange,
    ) -> Maybe<Self> {
        let parent = state.call_stack.parent()?;
        let frame = state.call_stack.current()?;
        if state.transient.local_lists.text_origin() != Some(parent.function)
            || !eligible(state, parent.function)
            || !eligible(state, frame.function)
            || frame.pc != 0
            || !owner.is_regular_ptr()
            || frame.reg_count == 0
            || state.registers.top() > 1024
            || state.heap.has_projections(owner.as_ptr::<u8>().addr())
            || state.get_reg(Reg(0)).to_bits() != owner.to_bits()
        {
            return None;
        }
        let obj = state
            .heap
            .get_object(owner.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))?;
        let h = obj.header();
        if h.flags != ObjectFlags::VARIANT || h.refcount != 1 || !h.is_valid() {
            return None;
        }
        let site = ValueSite {
            caller: parent.function,
            target: frame.function,
            resume: parent.pc,
            receiver,
            args,
            dst: frame.return_reg,
            handler: state.exception_handlers.peek().map(|h| h.handler_pc),
        };
        let sites = &mut state.transient.local_lists.handoff.sites;
        let index = sites.slot(site.caller.0 ^ site.resume, site, || {
            site.prove(&state.module)
        })?;
        if sites.selected(index)?.1 != &h.type_id {
            return None;
        }
        // Restrict the entire environment of this leaf to immediates.
        // Neither an erased payload nor an argument can hide an alias.
        let bytes = obj.data_slice();
        let n = u32::from_ne_bytes(bytes.get(4..8)?.try_into().ok()?) as usize;
        if n > 64
            || bytes.len() != 8 + n * size_of::<Value>()
            || !bytes[8..]
                .chunks_exact(8)
                .all(|x| scalar(Value::from_bits(u64::from_ne_bytes(x.try_into().unwrap()))))
            || !(1..frame.reg_count).all(|i| scalar(state.get_reg(Reg(i))))
        {
            return None;
        }
        let transfer = Self {
            site,
            owner,
            extent: OBJECT_HEADER_SIZE + bytes.len(),
            sender: slot_generation(state, 0, receiver)?,
            receiver: slot_generation(state, frame.reg_base, Reg(0))?,
        };
        transfer.intact(state)?;
        Some(transfer)
    }

    fn finish(self, state: &mut InterpreterState, result: Value) -> Maybe<()> {
        let frame = state.call_stack.current()?;
        // Failure, caught panic, nested dispatch or suspension cancels
        // the pending transfer. No cleanup before validation or on unwind.
        if !frame.parameter_convention_checked
            || !state.conventions.checked_value_edge(
                &state.module,
                self.site.caller,
                self.site.target,
            )
            || !scalar(result)
            || !state.get_reg(Reg(0)).is_unit()
            || slot_generation(state, frame.reg_base, Reg(0))?
                != after_typed_drop(self.receiver, true)?
            || state.heap.contains(self.owner.as_ptr())
        {
            return None;
        }
        self.intact(state)?;
        self.disjoint(state)?;
        // This is only a write to an unborrowed dead temporary. The real
        // typed drop already retired the receiver and charged its budget.
        state.registers.set(0, self.site.receiver, Value::unit());
        Some(())
    }
}

impl Locals {
    pub(in crate::interpreter) fn entered_value(
        state: &mut InterpreterState,
        reg: Reg,
        value: Value,
        args: RegRange,
    ) {
        state.transient.local_lists.handoff.pending = Transfer::stage(state, reg, value, args);
    }

    #[inline]
    pub(in crate::interpreter) fn has_value_handoff(&self) -> bool {
        self.handoff.pending.is_some()
    }

    pub(in crate::interpreter) fn finish_value(state: &mut InterpreterState, value: Value) {
        if let Some(transfer) = state.transient.local_lists.handoff.pending.take() {
            let _ = transfer.finish(state, value);
        }
    }
}

#[cfg(test)]
#[path = "../../../../../../../tests/interpreter/value_handoff.rs"]
mod tests;
