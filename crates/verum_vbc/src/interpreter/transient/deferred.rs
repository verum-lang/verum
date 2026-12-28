//! Track private sums by frame and register. Returning from an inner frame
//! resumes the outer proof. Nonlocal exits revoke the entire stack through
//! the frame-local interruption hooks.
use super::{InterpreterState, List, Maybe, Ticket, Value, Watch, eligible};

const MAX_PENDING: usize = 8;
type Receipt = (Ticket, (u32, u16));

struct Entry {
    depth: usize,
    pending: Receipt,
}

#[derive(Default)]
pub(in crate::interpreter) struct Deferred {
    pub(in crate::interpreter) depth: usize,
    entries: List<Entry>,
    awaiting_numeric: bool,
}

impl Deferred {
    fn checked(state: &InterpreterState, t: Ticket) -> Maybe<(u32, u16)> {
        let frame = state.call_stack.current()?;
        if !eligible(state)
            || state.config.trace_enabled
            || state.task_may_suspend
            || state.turn_yielded
            || state.hessian_input.is_some()
            || !frame.parameter_convention_checked
            || frame.function != t.caller
            || frame.reg_base != t.base
            || t.result.0 >= frame.reg_count
            || (t.methods.check_receiver && frame.receiver_may_be_borrowed(t.result))
            || frame.operand_end != u32::MAX
            || !t
                .direct_operands
                .permitted(state, t.caller, frame.operand_end)
        {
            return None;
        }
        let logical = t.base.checked_add(u32::from(t.result.0))?;
        if logical as usize >= state.registers.top() {
            return None;
        }
        let slot = state.registers.physical_slot(logical);
        state
            .registers
            .is_live_slot(slot)
            .then(|| state.registers.get_generation_epoch(slot))
    }

    pub(super) fn observe(state: &mut InterpreterState, ticket: Ticket) {
        let Some(slot) = Self::checked(state, ticket) else {
            return;
        };
        Self::register(state, ticket, slot);
    }

    pub(super) fn begin_arm(state: &mut InterpreterState, watch: Watch, end: u32) {
        let mut ticket = watch.ticket;
        if state.pc() != end
            || Self::checked(state, ticket) != Some(watch.slot)
            || state.get_reg(ticket.result).to_bits() != ticket.bits
        {
            return;
        }
        ticket.methods.deferred = true;
        Self::register(state, ticket, watch.slot);
    }

    fn register(state: &mut InterpreterState, ticket: Ticket, slot: (u32, u16)) {
        let depth = state.call_stack.depth();
        let active = &mut state.transient.local_lists.deferred;
        if depth == 0 || active.depth > depth {
            *active = Self::default();
            return;
        }
        if active.awaiting_numeric {
            // A dispatch that re-enters before selection has not proved its
            // operands. Never suspend that permission underneath a child.
            active.unresolved_call(active.depth);
            return;
        }
        // A frame can contain nested loops with different live results.
        // Only another independently proven issue for the same register
        // can witness replacement. All other receipts stay intact.
        for entry in active
            .entries
            .iter_mut()
            .rev()
            .take_while(|e| e.depth == depth)
        {
            let old = entry.pending.0;
            if old.bits == ticket.bits {
                return;
            }
            if old.result == ticket.result {
                let old = std::mem::replace(&mut entry.pending, (ticket, slot));
                Self::retire(state, old, Value::from_bits(ticket.bits));
                return;
            }
        }
        if active.entries.len() == MAX_PENDING {
            return;
        }
        if active.entries.is_empty() && active.entries.try_reserve_exact(MAX_PENDING).is_err() {
            return;
        }
        active.entries.push(Entry {
            depth,
            pending: (ticket, slot),
        });
        active.depth = depth;
    }

    pub(in crate::interpreter) fn unresolved_call(&mut self, depth: usize) {
        if self.depth == depth {
            // An unknown implicit operand can observe any slot in the caller.
            // Revoke all its permissions. Parent depths remain inaccessible
            // until the matching frame is actually back on top.
            while self
                .entries
                .last()
                .is_some_and(|entry| entry.depth == depth)
            {
                self.entries.pop();
            }
            self.depth = self.entries.last().map_or(0, |entry| entry.depth);
            self.awaiting_numeric = false;
        }
    }

    pub(in crate::interpreter) fn begin_method(&mut self, depth: usize, plain: bool) {
        if self.depth == depth {
            if plain && !self.awaiting_numeric {
                self.awaiting_numeric = true;
            } else {
                self.unresolved_call(depth);
            }
        }
    }

    pub(in crate::interpreter) fn selected_numeric(&mut self, depth: usize) {
        if self.depth == depth {
            self.awaiting_numeric = false;
        }
    }

    pub(in crate::interpreter) fn end_method(&mut self) {
        if self.awaiting_numeric {
            self.unresolved_call(self.depth);
        }
    }

    // Only successful TryEnd dispatches reach this point. A catch or
    // interruption revokes the receipts before any handler can run.
    #[inline]
    pub(in crate::interpreter) fn try_end(state: &mut InterpreterState) {
        let depth = state.transient.local_lists.deferred.depth;
        if depth != 0 && state.call_stack.depth() == depth {
            Self::complete_arms(state, depth);
        }
    }

    fn complete_arms(state: &mut InterpreterState, depth: usize) {
        let pc = state.pc();
        let active = &mut state.transient.local_lists.deferred;
        if active.awaiting_numeric {
            active.unresolved_call(depth);
            return;
        }
        // Preserve unrelated permissions, including suspended parents.
        // Iterate backwards so removal never changes an unvisited index.
        for i in (0..active.entries.len()).rev() {
            let active = &mut state.transient.local_lists.deferred;
            let entry = &active.entries[i];
            if entry.depth != depth {
                break;
            }
            let (ticket, slot) = entry.pending;
            let exact_arm = ticket.methods.after_try;
            if exact_arm.is_some_and(|end| u32::from(end.get()) != pc) {
                continue;
            }
            let checked = Self::checked(state, ticket) == Some(slot);
            let matches = checked && {
                let current = state.get_reg(ticket.result);
                if exact_arm.is_some() {
                    if ticket.methods.replaced_with_unit {
                        current.is_unit()
                    } else {
                        current.to_bits() == ticket.bits
                    }
                } else {
                    // The ordinary deferred proof excludes every observation
                    // until definite overwrite, including exception handlers.
                    // The replacement need not produce a ticket of its own
                    // (e.g. an iterator's empty result). Scope exit can witness
                    // overwrite before unrelated user cleanup revokes grants.
                    ticket.methods.skip_edge.is_none() && current.to_bits() != ticket.bits
                }
            };
            // The conditional arm consumes its permission here even on a
            // failed check. A still-live ordinary value awaits a later exit.
            if !matches && exact_arm.is_none() {
                continue;
            }
            let active = &mut state.transient.local_lists.deferred;
            active.entries.remove(i);
            active.depth = active.entries.last().map_or(0, |item| item.depth);
            if matches {
                super::release(state, ticket, Value::from_bits(ticket.bits));
            }
        }
    }

    pub(in crate::interpreter) fn finish(state: &mut InterpreterState, result: Value) {
        let depth = state.call_stack.depth();
        let active = &mut state.transient.local_lists.deferred;
        if active.depth != depth {
            return;
        }
        if active.awaiting_numeric {
            active.unresolved_call(depth);
        }
        while state.transient.local_lists.deferred.depth == depth && depth != 0 {
            let active = &mut state.transient.local_lists.deferred;
            let Some(entry) = active.entries.pop() else {
                active.depth = 0;
                break;
            };
            active.depth = active.entries.last().map_or(0, |item| item.depth);
            Self::retire(state, entry.pending, result);
        }
    }

    fn retire(state: &mut InterpreterState, (t, slot): Receipt, result: Value) {
        if result.to_bits() != t.bits && Self::checked(state, t) == Some(slot) {
            super::release(state, t, Value::from_bits(t.bits));
        }
    }
}
