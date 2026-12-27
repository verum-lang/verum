//! One outer sum can remain private across a nested traversal. Keep its
//! receipt separate from the inner sums' immediate last-use tickets. All
//! nonlocal exits revoke it through the frame-local interruption hooks.
use super::{InterpreterState, Maybe, Ticket, Value, eligible};

#[derive(Default)]
pub(in crate::interpreter) struct Deferred {
    pub(in crate::interpreter) depth: usize,
    pending: Maybe<(Ticket, (u32, u16))>,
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
            || frame.operand_end != u32::MAX
            || !t
                .direct_operands
                .permitted(state, t.caller, frame.operand_end)
        {
            return None;
        }
        let slot = t.base.checked_add(u32::from(t.result.0))?;
        state
            .registers
            .is_live_slot(slot)
            .then(|| state.registers.get_generation_epoch(slot))
    }

    pub(super) fn observe(state: &mut InterpreterState, ticket: Ticket) {
        let depth = state.call_stack.depth();
        let active = &state.transient.local_lists.deferred;
        if let Some((old, _)) = active.pending {
            // Only a new, independently issued ticket in the same slot
            // establishes actual replacement. Nested sites do not evict it.
            if active.depth != depth || old.result != ticket.result || old.bits == ticket.bits {
                return;
            }
            Self::finish(state, Value::from_bits(ticket.bits));
        }
        if let Some(slot) = Self::checked(state, ticket) {
            state.transient.local_lists.deferred = Self {
                depth,
                pending: Some((ticket, slot)),
                awaiting_numeric: false,
            };
        }
    }

    pub(in crate::interpreter) fn begin_method(&mut self, depth: usize, plain: bool) {
        if self.depth == depth {
            if plain && !self.awaiting_numeric {
                self.awaiting_numeric = true;
            } else {
                *self = Self::default();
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
            *self = Self::default();
        }
    }

    pub(in crate::interpreter) fn finish(state: &mut InterpreterState, result: Value) {
        let active = std::mem::take(&mut state.transient.local_lists.deferred);
        let Some((t, slot)) = active.pending else {
            return;
        };
        if !active.awaiting_numeric
            && active.depth == state.call_stack.depth()
            && result.to_bits() != t.bits
            && Self::checked(state, t) == Some(slot)
        {
            super::release(state, t, Value::from_bits(t.bits));
        }
    }
}
