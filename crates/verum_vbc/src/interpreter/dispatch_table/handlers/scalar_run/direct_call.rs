//! A taken graph edge can finish an already observed scalar call. The
//! predecessor has published its registers and ended all storage borrows.
//! A miss leaves the original Call uncharged, even when it aliases an input.

use super::super::{direct_calls::Sites, scalar_leaf};
use super::{FunctionId, InterpreterState, Maybe, Reg};
use crate::instruction::RegRange;

/// Wire facts only. The selected target and its parameter convention belong
/// to this execution of the current image, never to the linked graph.
#[derive(Clone, Copy)]
pub(super) struct Site {
    operand: u16,
    resume: u32,
    dst: Reg,
    function: u32,
    args: RegRange,
}

impl Site {
    pub(super) fn link(
        here: usize,
        resume: usize,
        dst: Reg,
        function: u32,
        args: RegRange,
        slots: u16,
        receiver: Reg,
    ) -> Maybe<Self> {
        let operand = here.checked_add(1)?;
        if resume <= operand
            || dst == receiver
            || dst.0 >= slots
            || (args.count != 0 && args.start.0.checked_add(u16::from(args.count))? > slots)
        {
            return None;
        }
        Some(Self {
            operand: operand.try_into().ok()?,
            resume: resume.try_into().ok()?,
            dst,
            function,
            args,
        })
    }

    #[inline]
    pub(super) fn pc(self) -> u32 {
        u32::from(self.operand) - 1
    }

    /// A closed loop cannot pass its private result or cursor as an argument.
    /// Account for the destination in the same write mask as block outputs.
    pub(super) fn scalar_destination(self, allowed: impl Fn(Reg) -> bool) -> Maybe<Reg> {
        if !allowed(self.dst) {
            return None;
        }
        for i in 0..u16::from(self.args.count) {
            if !allowed(Reg(self.args.start.0.checked_add(i)?)) {
                return None;
            }
        }
        Some(self.dst)
    }

    fn target(self, state: &InterpreterState, caller: FunctionId) -> Maybe<FunctionId> {
        let body = Sites::plain_body(state, caller, self.operand)?;
        (body.target == state.module.resolved_function_id(self.function)
            && body.resume == self.resume
            && body.dst == self.dst
            && body.args == self.args
            && state.module.get_function(body.target)?.register_count == body.registers)
            .then_some(body.target)
    }

    /// Bind lazily on the taken path. The handle cannot outlive this preview.
    pub(super) fn bind(self, state: &InterpreterState) -> Maybe<scalar_leaf::PrivateCall<'_>> {
        let frame = state.call_stack.current()?;
        let depth = state.call_stack.depth();
        let locals = &state.transient.local_lists;
        if locals.check_direct_frame(depth) || locals.check_text_call(depth) {
            return None;
        }
        let target = self.target(state, frame.function)?;
        scalar_leaf::PrivateCall::bind(state, target, self.args, self.dst)
    }

    #[inline]
    pub(super) fn run(self, state: &mut InterpreterState) -> bool {
        let Some(frame) = state.call_stack.current() else {
            return false;
        };
        let depth = state.call_stack.depth();
        let locals = &state.transient.local_lists;
        // Frame handoffs require the ordinary observation hooks. The
        // selected scalar plan also checks the caller's local ownership
        // once it knows the complete call tree and argument window.
        if frame.pc != self.pc()
            || state.transient.observes_branch()
            || locals.check_direct_frame(depth)
            || locals.check_text_call(depth)
        {
            return false;
        }
        let caller = frame.function;
        let Some(target) = self.target(state, caller) else {
            return false;
        };
        if !scalar_leaf::linked_call(state, target, self.args, self.dst) {
            return false;
        }
        state.set_pc(self.resume);
        #[cfg(feature = "heap_census")]
        state
            .heap
            .census_iteration_probe(caller, self.pc(), target, "graph_call");
        #[cfg(feature = "dispatch_samples")]
        crate::interpreter::samples::region("indexed_call");
        true
    }
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/pending_array_call.rs"]
mod tests;
