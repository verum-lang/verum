//! A graph edge consumes an already selected, by-value unary method. Never
//! infer a target from spelling or cache a receiver across a block boundary.
use super::super::scalar_leaf;
use super::{FunctionId, InterpreterState, Maybe, Reg, Value};
use crate::instruction::{Instruction as I, RegRange};
use crate::interpreter::{
    bound_cache::prefix::{Entry, Plan, Site as Key},
    transient,
};
use crate::types::StringId;

#[derive(Clone, Copy)]
pub(super) struct Site {
    pc: u32,
    resume: u32,
    receiver: Reg,
    dst: Reg,
    selector: StringId,
    args: RegRange,
}

impl Site {
    pub(super) fn link(pc: usize, resume: usize, inst: I, slots: u16, owner: Reg) -> Maybe<Self> {
        let I::CallM {
            dst,
            receiver,
            method_id,
            args,
        } = inst
        else {
            return None;
        };
        if pc >= resume
            || args.count != 0
            || dst.0 >= slots
            || receiver.0 >= slots
            || dst == owner
            || receiver == owner
        {
            return None;
        }
        Some(Self {
            pc: pc.try_into().ok()?,
            resume: resume.try_into().ok()?,
            dst,
            receiver,
            args,
            selector: StringId(method_id),
        })
    }

    pub(super) fn pc(self) -> u32 {
        self.pc
    }

    pub(super) fn run(self, state: &mut InterpreterState) -> Maybe<()> {
        let frame = state.call_stack.current()?;
        if frame.pc != self.pc
            || self.receiver.0 >= frame.reg_count
            || self.dst.0 >= frame.reg_count
        {
            return None;
        }
        let receiver = state.get_reg(self.receiver);
        let plan = self.selected(state, Key::numeric_opcode(state)?, receiver)?;
        let (target, declaration) =
            state
                .bound_cache
                .declared_instance(&state.module, self.selector, 0)?;
        if target != plan.target
            || declaration.register_count != plan.registers
            || !scalar_leaf::linked_method(state, target, receiver, self.dst)
        {
            return None;
        }
        // No failure points remain. The checked leaf cannot observe the
        // watched object. Its result cannot overwrite that physical slot.
        state
            .transient
            .local_lists
            .deferred
            .cached_numeric(state.call_stack.depth());
        state.set_pc(self.resume);
        if let Some(watch) = state.transient.take_watch() {
            transient::selected_numeric(state, &watch);
        }
        #[cfg(feature = "heap_census")]
        if let Some(caller) = state.call_stack.current() {
            state
                .heap
                .census_iteration_probe(caller.function, self.pc, target, "graph_method");
        }
        Some(())
    }

    fn selected(self, state: &InterpreterState, key: Key, receiver: Value) -> Maybe<Plan> {
        let plan = state.bound_cache.prefix(&state.module, key)?;
        if plan.entry != Entry::Float
            || !receiver.is_float()
            || plan.receiver != self.receiver
            || plan.dst != self.dst
            || plan.args != self.args
            || plan.resume != self.resume
            || plan.witnesses.is_some()
        {
            return None;
        }
        Some(plan)
    }

    pub(super) fn preview(
        self,
        state: &InterpreterState,
        read: impl FnOnce(Reg) -> Value,
    ) -> Maybe<(Reg, Value, u32, u64, &[u16], FunctionId)> {
        let caller = state.call_stack.parent()?;
        if self.receiver.0 >= caller.reg_count || self.dst.0 >= caller.reg_count {
            return None;
        }
        let receiver = read(self.receiver);
        let plan = self.selected(state, Key::parent_numeric(state, self.pc)?, receiver)?;
        let (target, declaration) = state
            .bound_cache
            .preview_instance(&state.module, self.selector)?;
        if target != plan.target || declaration.register_count != plan.registers {
            return None;
        }
        let (value, steps, increments) = scalar_leaf::preview_method(state, target, receiver)?;
        Some((self.dst, value, self.resume, steps, increments, target))
    }
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/graph_method.rs"]
mod tests;
