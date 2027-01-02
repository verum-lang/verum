//! A shared receiver can be converted to an independent value before
//! dispatch leaves a forwarding frame. Record the non-publication of that
//! first implicit reference, never a permission to release its referent.
//! This is only useful with a separate proof excluding explicit aliases.
use super::{FunctionId, InterpreterState, LastWire, Locals, Maybe, Reg, Value, eligible};
use crate::{bytecode::decode_instruction, instruction::Instruction as I};

#[derive(Default)]
pub(super) struct History {
    first: Maybe<(Reg, u32, FunctionId)>,
    pub(super) by_value: u64,
    forwarder: LastWire<Forwarder, ()>,
}

impl History {
    pub(super) fn resume(&mut self, history: u64) {
        self.first = None;
        self.by_value = history;
    }

    pub(super) fn next_call(&mut self) {
        self.first = None;
    }

    fn grant(&mut self, slot: Reg, first: Maybe<FunctionId>, pc: u32) {
        self.first = None;
        if slot.0 < 64 {
            self.by_value &= !(1 << slot.0);
            if let Some(target) = first {
                self.first = Some((slot, pc, target));
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Forwarder {
    function: FunctionId,
    width: u16,
    resume: u32,
    receiver: Reg,
    output: Reg,
}

impl Forwarder {
    fn prove(module: &crate::VbcModule, site: Self) -> Maybe<()> {
        let desc = module.get_function(site.function)?;
        if desc.id != site.function
            || desc.params.len() != 1
            || !desc.contexts.is_empty()
            || desc.closure_capture_count.is_some()
            || desc.is_generator
            || site.width != desc.register_count
        {
            return None;
        }
        let start = desc.bytecode_offset as usize;
        let body = module
            .bytecode
            .get(start..start.checked_add(desc.bytecode_length as usize)?)?;
        forwards(body, site.width, site.resume, site.receiver, site.output).then_some(())
    }
}

// No exits, side effects or other calls. Track where the argument can be
// forwarded, and require the actual return to originate in the call result.
// Reject any incomplete, widened or unrecognised operand.
fn forwards(body: &[u8], width: u16, resume: u32, receiver: Reg, output: Reg) -> bool {
    if !(1..=64).contains(&width) || body.len() > 128 {
        return false;
    }
    let mut pc = 0;
    let mut aliases = 1u64;
    let mut issued = false;
    while let Ok(op) = decode_instruction(body, &mut pc) {
        match op {
            I::Mov { dst, src } if dst.0 < width && src.0 < width => {
                let copy = aliases >> src.0 & 1;
                aliases = (aliases & !(1 << dst.0)) | (copy << dst.0);
            }
            I::CallM {
                dst,
                receiver: reg,
                args,
                ..
            } if !issued
                && args.count == 0
                && pc == resume as usize
                && dst == output
                && reg == receiver
                && dst.0 < width
                && reg.0 < width
                && aliases & (1 << reg.0) != 0 =>
            {
                issued = true;
                aliases = 1 << dst.0;
            }
            I::Ret { value } => {
                return issued
                    && pc == body.len()
                    && value.0 < width
                    && aliases & (1 << value.0) != 0;
            }
            _ => return false,
        }
    }
    false
}

impl Locals {
    // Called only for a newly formed reference, before setting the
    // monotone receiver bit. Forwarding an existing place does not count.
    pub(in crate::interpreter) fn issuing_receiver(
        state: &mut InterpreterState,
        slot: Reg,
        unary_target: Maybe<FunctionId>,
    ) {
        let first =
            unary_target.filter(|_| !state.call_stack.current_receiver_may_be_borrowed(slot));
        let pc = state.pc();
        state.transient.local_lists.receivers.grant(slot, first, pc);
    }

    // The actual synchronous dispatch below receives one resolved Text
    // value. It never receives the address of the slot used to read it.
    // On failure the nested boundary discards this history as usual.
    pub(in crate::interpreter) fn forwarding_value(
        state: &mut InterpreterState,
        register: Reg,
        dst: Reg,
        value: Value,
    ) {
        let Some((slot, pc, target)) = state.transient.local_lists.receivers.first.take() else {
            return;
        };
        // Tail calls keep the return PC and may replace a frame in place.
        // Prove the originally selected body itself: it cannot contain
        // a tail transfer, even to a second incarnation of the same ID.
        if state
            .call_stack
            .current()
            .is_some_and(|f| f.function == target)
            && Self::forwards_value(state, slot, pc, register, dst, value).is_some()
        {
            state.transient.local_lists.receivers.by_value |= 1 << slot.0;
        }
    }

    fn forwards_value(
        state: &mut InterpreterState,
        slot: Reg,
        pc: u32,
        register: Reg,
        dst: Reg,
        value: Value,
    ) -> Maybe<()> {
        let root = state.call_stack.parent()?;
        let f = state.call_stack.current()?;
        let addr = state.registers.physical_slot(u32::from(slot.0));
        let arg = state.get_reg(register);
        if state.call_stack.depth() != 2
            || root.reg_base != 0
            || slot.0 >= root.reg_count
            || state.transient.local_lists.text_origin() != Some(root.function)
            || root.pc != pc
            || f.return_pc != pc
            || f.caller_base != 0
            || f.reg_base != u32::from(root.reg_count)
            || !f.parameter_convention_checked
            || !eligible(state, f.function)
            || register.0 >= f.reg_count
            || !arg.is_cbgr_regref()
            || arg.cbgr_regref_is_mut()
            || arg.cbgr_regref_abs() != addr
            || arg.cbgr_regref_generation() != state.registers.get_generation(addr)
            || state.registers.get(0, slot).to_bits() != value.to_bits()
            || value.is_cbgr_regref()
        {
            return None;
        }
        let site = Forwarder {
            function: f.function,
            width: f.reg_count,
            resume: f.pc,
            receiver: register,
            output: dst,
        };
        state.transient.local_lists.receivers.forwarder.resolve(
            &state.module,
            site,
            Forwarder::prove,
        )
    }
}

#[cfg(test)]
#[path = "../../../../../../../tests/interpreter/receiver_handoff.rs"]
mod tests;
