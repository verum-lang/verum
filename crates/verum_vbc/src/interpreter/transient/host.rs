//! Authorization for new array tickets above an observed, completed host
//! failure. The return destination itself is owned by the entry frame.
use super::{FunctionId, InterpreterState};

/// Only this byte is parked across dispatch. A nested dispatcher never
/// replaces the enclosing host's saved frame identity.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
#[repr(u8)]
pub(in crate::interpreter) enum Phase {
    #[default]
    Idle,
    Nested,
    Root,
    Rethrown,
    Retained,
    Isolated,
}

// The cold identity stays in place. A (base,count) pair specifies the
// validated register top exactly. No allocation on the failure path.
#[derive(Default)]
pub(in crate::interpreter) struct Host {
    phase: Phase,
    depth: usize,
    function: FunctionId,
    pc: u32,
    base: u32,
    count: u16,
    generation: u32,
    epoch: u16,
}

const _: () = assert!(size_of::<Host>() <= 32);

impl Host {
    // A return can consume a generator or awaited task. An exception
    // handler can also be consumed before an unhandled throw. Capture
    // those exclusions before the push. Other outer flags are restored
    // by the dispatcher or task switch before the cold retention check.
    #[inline]
    pub(in crate::interpreter) fn accepts(state: &InterpreterState, depth: usize) -> bool {
        state.awaiting_task.is_none()
            && state.current_generator.is_none()
            && state.current_exception.is_none()
            && state.exception_handlers.is_empty()
            && (depth == 0 || state.transient.host.matches(state, depth))
    }

    fn outside_task(state: &InterpreterState) -> bool {
        !state.transient.active
            && !state.task_may_suspend
            && !state.turn_yielded
            && state.executing_task.is_none()
    }

    #[cold]
    fn matches(&self, state: &InterpreterState, depth: usize) -> bool {
        self.phase == Phase::Retained
            && depth == self.depth
            && Self::outside_task(state)
            && state.call_stack.current().is_some_and(|f| {
                f.function == self.function
                    && f.pc == self.pc
                    && f.reg_base == self.base
                    && f.reg_count == self.count
            })
            && state.registers.direct_access()
            && state.registers.top() == self.base as usize + usize::from(self.count)
            && state.registers.get_generation_epoch(self.base) == (self.generation, self.epoch)
    }

    #[inline]
    pub(in crate::interpreter) fn enter(&mut self, depth: usize, host: bool) -> Phase {
        let parent = self.phase;
        self.phase = match (host, depth, parent) {
            (true, 0, Phase::Idle | Phase::Retained) => Phase::Root,
            (true, _, Phase::Retained) => Phase::Isolated,
            _ => Phase::Nested,
        };
        parent
    }

    pub(in crate::interpreter) fn rethrown(&mut self) {
        if matches!(self.phase, Phase::Root | Phase::Isolated) {
            self.phase = Phase::Rethrown;
        }
    }

    #[inline]
    pub(in crate::interpreter) fn leave(
        state: &mut InterpreterState,
        saved: Phase,
        returned: bool,
    ) {
        let host = &mut state.transient.host;
        host.phase = match host.phase {
            Phase::Nested => saved,
            Phase::Isolated if returned && host.depth == state.call_stack.depth() => saved,
            Phase::Rethrown => return Self::retain(state),
            _ => Phase::Idle,
        };
    }

    #[cold]
    fn retain(state: &mut InterpreterState) {
        state.transient.host.phase = Phase::Idle;
        let Some(f) = state.call_stack.current() else {
            return;
        };
        if !Self::outside_task(state)
            || !state.registers.direct_access()
            || f.reg_count == 0
            || f.reg_base as usize + usize::from(f.reg_count) != state.registers.top()
            || state.current_exception.is_some()
            || !state.exception_handlers.is_empty()
        {
            return;
        }
        let (generation, epoch) = state.registers.get_generation_epoch(f.reg_base);
        state.transient.host = Self {
            phase: Phase::Retained,
            depth: state.call_stack.depth(),
            function: f.function,
            pc: f.pc,
            base: f.reg_base,
            count: f.reg_count,
            generation,
            epoch,
        };
    }

    #[inline]
    pub(in crate::interpreter) fn floor(&self) -> Option<usize> {
        (self.phase == Phase::Isolated).then_some(self.depth)
    }
}

#[cfg(test)]
#[path = "../../../tests/interpreter/host_reentry.rs"]
mod tests;
