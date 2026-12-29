//! Independent reservation for a local in a sealed top-level invocation.
//! Deeper builders retain their own normal return and detach permissions.
//! This reservation can retire replaced buffers only, never the owner or
//! the final buffer. Each ambiguous dispatch consumes the reservation.
use super::{
    Builder, FunctionId, InterpreterState, Locals, Maybe, OBJECT_HEADER_SIZE, Object, Reg, Value,
    eligible,
};
use crate::instruction::RegRange;

pub(in super::super) struct Entry {
    pub(super) ticket: Builder,
    caller: FunctionId,
    protected: u64,
    receivers: u64,
    pub(super) awaiting: bool,
    issued: Maybe<(Reg, RegRange)>,
    suspended: bool,
}

fn protects(mask: u64, slot: u32) -> bool {
    slot >= 64 || mask & (1u64 << slot) != 0
}

pub(super) fn private_slots(state: &InterpreterState, mask: u64, receivers: u64) -> bool {
    (0..state.registers.top() as u32).all(|i| {
        let v = state.registers.get_absolute(i);
        !(protects(receivers, i)
            && state
                .call_stack
                .current_receiver_may_be_borrowed(Reg(i as u16))
            || v.is_cbgr_regref() && protects(mask, v.cbgr_regref_abs()))
    })
}

impl Entry {
    pub(super) fn new(ticket: Builder, caller: FunctionId, protected: u64, receivers: u64) -> Self {
        Self {
            ticket,
            caller,
            protected,
            receivers,
            awaiting: false,
            issued: None,
            suspended: false,
        }
    }

    pub(super) fn begin_method(&mut self) -> bool {
        self.issued = None;
        !self.suspended && !std::mem::replace(&mut self.awaiting, true)
    }

    pub(in super::super) fn issue(&mut self, receiver: Reg, args: RegRange) {
        if self.awaiting {
            self.issued = Some((receiver, args));
        }
    }

    pub(in super::super) fn boundary(&mut self, entering: Maybe<usize>) -> bool {
        // Only a disjoint callee can execute a nested VM. Never carry a
        // partial borrow, in-flight dispatch, or nested permission across.
        if self.awaiting || self.ticket.pending.is_some() {
            return false;
        }
        match entering {
            Some(depth) if depth > 1 && !self.suspended => {
                self.suspended = true;
                true
            }
            None => self.suspended,
            _ => false,
        }
    }

    pub(in super::super) fn resume(&mut self, origin: Maybe<FunctionId>) -> bool {
        std::mem::take(&mut self.suspended) && origin == Some(self.caller)
    }

    fn disjoint(&self, state: &InterpreterState, value: Value) -> bool {
        if !value.is_cbgr_regref() {
            return !value.is_regular_ptr()
                || value.as_ptr::<u8>().addr() != self.ticket.owner.address;
        }
        let abs = value.cbgr_regref_abs();
        !protects(self.protected, abs)
            && (abs as usize) < state.registers.top()
            && state.registers.get_generation(abs) == value.cbgr_regref_generation()
    }

    fn selected(&self, state: &InterpreterState, actual: Value, args: RegRange, arity: u8) -> bool {
        let Some((reg, expected)) = self.issued else {
            return false;
        };
        let value = state.get_reg(reg);
        self.awaiting
            && self.ticket.pending.is_none()
            && expected == args
            && args.count == arity
            && self.disjoint(state, value)
            && (actual.to_bits() == value.to_bits()
                || value.is_cbgr_regref()
                    && state
                        .registers
                        .get_absolute(value.cbgr_regref_abs())
                        .to_bits()
                        == actual.to_bits())
            && (0..u16::from(args.count))
                .all(|k| self.disjoint(state, state.get_reg(Reg(args.start.0 + k))))
    }
}

impl Locals {
    // At a direct cache miss an intercept may inspect implicit operands.
    // Keep the permission only for the validated direct frame actually
    // chosen by the cold resolver, never merely for its symbolic target.
    pub(in crate::interpreter) fn direct_append_frame(&mut self, depth: usize, selected: bool) {
        if depth == 1 && !selected {
            self.append.entry = None;
        }
    }

    pub(in crate::interpreter) fn selected_append_operands(
        state: &mut InterpreterState,
        actual: Value,
        args: RegRange,
        arity: u8,
    ) {
        if state.call_stack.depth() == 1
            && let Some(e) = &state.transient.local_lists.append.entry
            && e.awaiting
            && e.selected(state, actual, args, arity)
        {
            if let Some(e) = &mut state.transient.local_lists.append.entry {
                e.awaiting = false;
            }
        }
    }

    pub(in super::super) fn observe_entry_address(state: &mut InterpreterState, value: Value) {
        if state.call_stack.depth() == 1
            && let Some(e) = &state.transient.local_lists.append.entry
            && (!value.is_cbgr_regref() || !e.disjoint(state, value))
        {
            state.transient.local_lists.append.entry = None;
        }
    }

    pub(super) fn entry_appended(
        state: &mut InterpreterState,
        owner: Value,
        old: *mut u8,
        count: usize,
        capacity: usize,
        next: Maybe<(&Object, usize)>,
    ) {
        let Some(mut e) = state.transient.local_lists.append.entry.take() else {
            return;
        };
        let Some((r, args)) = e.issued else { return };
        let reference = state.get_reg(r);
        let b = &mut e.ticket;
        if !owner.is_regular_ptr()
            || owner.as_ptr::<u8>().addr() != b.owner.address
            || !e.awaiting
            || e.suspended
            || args.count != 1
            || b.pending.take() != Some(state.pc())
            || !reference.is_cbgr_regref()
            || !reference.cbgr_regref_is_mut()
            || reference.cbgr_regref_abs() != u32::from(b.binding.0)
            || reference.cbgr_regref_generation() != b.binding_slot.0
            || b.count != count
            || b.capacity != capacity
            || b.buffer.address.checked_add(OBJECT_HEADER_SIZE) != Some(old.addr())
            || state.transient.local_lists.text_origin() != Some(e.caller)
            || !eligible(state, e.caller)
        {
            return;
        }
        e.awaiting = false;
        b.count += 1;
        if let Some((new, cap)) = next {
            // Callers can acquire implicit receiver addresses after the
            // constructor. The reference at the paired site is an explicit
            // local borrow, not such an implicit grant.
            if (0..state.registers.top() as u32).any(|i| {
                protects(e.receivers, i)
                    && state
                        .call_stack
                        .current_receiver_may_be_borrowed(Reg(i as u16))
            }) || Self::replaced_buffer(state, b, owner, old, new, cap).is_none()
            {
                return;
            }
        }
        state.transient.local_lists.append.entry = Some(e);
    }
}
