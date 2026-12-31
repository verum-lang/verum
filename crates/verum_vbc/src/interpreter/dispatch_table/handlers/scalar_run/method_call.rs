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
pub(in super::super) struct Site {
    pc: u32,
    resume: u32,
    receiver: Reg,
    dst: Reg,
    selector: StringId,
    args: RegRange,
}

impl Site {
    pub(super) fn link(pc: usize, resume: usize, inst: I, slots: u16, owner: Reg) -> Maybe<Self> {
        let site = Self::numeric(pc, resume, &inst, slots)?;
        (site.dst != owner && site.receiver != owner).then_some(site)
    }

    pub(in super::super) fn numeric(
        pc: usize,
        resume: usize,
        inst: &I,
        slots: u16,
    ) -> Maybe<Self> {
        let I::CallM {
            dst,
            receiver,
            method_id,
            args,
        } = *inst
        else {
            return None;
        };
        if pc.checked_add(1)? >= resume
            || args.count != 0
            || dst.0 >= slots
            || receiver.0 >= slots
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

    /// Use the same positional ABI as Call, with the receiver at argument 0.
    pub(super) fn bind_operands<T>(self, mut bind: impl FnMut(Reg) -> Maybe<T>) -> Maybe<T> {
        let dst = bind(self.dst)?;
        bind(self.receiver)?;
        Some(dst)
    }

    /// The producer is virtual. The current, verified frame owns the CallM,
    /// while its real PC still points into the constructor. The graph supplies
    /// the independently linked successor, never a fabricated return frame.
    pub(super) fn bind(
        self,
        state: &InterpreterState,
        caller: FunctionId,
        successor: u32,
    ) -> Maybe<scalar_leaf::PrivateCall<'_>> {
        let frame = state.call_stack.current()?;
        let declaration = state.module.get_function(caller)?;
        let depth = state.call_stack.depth();
        let locals = &state.transient.local_lists;
        if frame.function != caller
            || frame.reg_count != declaration.register_count
            || self.receiver.0 >= frame.reg_count
            || self.dst.0 >= frame.reg_count
            || self.resume != successor
            || successor >= declaration.bytecode_length
            || locals.check_direct_frame(depth)
            || locals.check_text_call(depth)
        {
            return None;
        }
        let target = self.preview_target(state, Key::numeric_opcode(state, self.pc)?)?;
        scalar_leaf::PrivateCall::bind_method(state, target, self.receiver, self.dst)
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
        if !receiver.is_float() {
            return None;
        }
        let plan = self.selected(state, Key::numeric_opcode(state, self.pc)?)?;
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

    fn selected(self, state: &InterpreterState, key: Key) -> Maybe<Plan> {
        let plan = state.bound_cache.prefix(&state.module, key)?;
        if plan.entry != Entry::Float(self.selector)
            || self.args.count != 0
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

    fn preview_target(self, state: &InterpreterState, key: Key) -> Maybe<FunctionId> {
        let plan = self.selected(state, key)?;
        let (target, declaration) = state
            .bound_cache
            .preview_instance(&state.module, self.selector)?;
        (target == plan.target && declaration.register_count == plan.registers).then_some(target)
    }

    /// No frame has been installed for this caller. This accepts only
    /// an exact plain CallM previously dispatched at this opcode.
    pub(in super::super) fn projected_target(
        self,
        state: &InterpreterState,
        caller: FunctionId,
        width: u16,
    ) -> Maybe<FunctionId> {
        let f = state.module.get_function(caller)?;
        if f.id != caller || f.register_count != width || self.resume >= f.bytecode_length {
            return None;
        }
        self.preview_target(state, Key::projected_numeric(state, caller, self.pc)?)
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
        if !receiver.is_float() {
            return None;
        }
        let target = self.preview_target(state, Key::parent_numeric(state, self.pc)?)?;
        let (value, steps, increments) = scalar_leaf::preview_method(state, target, receiver)?;
        Some((self.dst, value, self.resume, steps, increments, target))
    }
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/graph_method.rs"]
mod tests;
