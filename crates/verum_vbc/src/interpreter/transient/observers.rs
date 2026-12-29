//! A checked transfer to the graph while a real variant is under observation.
//! This is not permission to fold its allocation. Only the normal selection
//! and discharge hooks can retire the owner's ticket.
use super::{InterpreterState, Maybe, Site, consumer, verified_entry};
use crate::interpreter::{
    dispatch_table::handlers::scalar_run,
    env_flags::{self, Flag},
};

#[derive(Clone, Copy)]
pub(super) struct Edge {
    pc: u32,
    width: u16,
    slot: u8,
}

impl Edge {
    pub(super) fn link(
        reads: &mut scalar_run::ReadCache,
        module: &crate::module::VbcModule,
        site: Site,
        usage: &consumer::Consumption,
    ) -> Maybe<Self> {
        let methods = usage.methods;
        if methods.deferred || methods.witnessed || usage.reads != 3 {
            return None;
        }
        usage.projection?;
        // Never execute the bypass arm under the fallthrough's obligations.
        // Conversely, the first of two observers must not discharge both.
        let pc = match (methods.resumes, methods.skip_edge) {
            ([first, second], None) if first != 0 && second != 0 => usage.end,
            ([first, 0], Some((from, _))) if first != 0 => u32::from(from),
            _ => return None,
        };
        let width = module.get_function(site.caller)?.register_count;
        let slot = reads.link_observers(module, site.caller, pc, site.result, methods.resumes)?;
        Some(Self { pc, width, slot })
    }
}

// Both dispatchers have published the extraction or the actual branch along
// with its instruction count. Never enter on an assumed branch outcome, a
// changed generation, or a continuation with a partially discharged ticket.
#[inline]
pub(super) fn resume(state: &mut InterpreterState) {
    if let Some(slot) = checked_slot(state) {
        scalar_run::run_observers(state, slot);
    }
}

fn checked_slot(state: &InterpreterState) -> Maybe<u8> {
    let active = &state.transient;
    let ticket = active.pending.as_ref()?;
    let (site, plan) = active.selected(ticket.proof)?;
    let edge = plan.observer?;
    let frame = state.call_stack.current()?;
    if frame.pc != edge.pc
        || frame.reg_count != edge.width
        || frame.function != site.caller
        || frame.function != ticket.caller
        || frame.reg_base != ticket.base
        || !frame.parameter_convention_checked
        || frame.operand_end != u32::MAX
        || frame.reg_base.checked_add(u32::from(frame.reg_count))? as usize != state.registers.top()
        || ticket.arity != 1
        || site.result != ticket.result
        || ticket.result.0 >= frame.reg_count
        || ticket.methods.resumes != plan.methods.resumes
        || state.global_instruction_count < ticket.due
        || !verified_entry(state, frame.function)
        || state.config.count_instructions
        || state.config.trace_enabled
        || state.task_may_suspend
        || state.turn_yielded
        || state.hessian_input.is_some()
        || state.pending_deref_receiver.is_some()
        || state.pending_call_witness.is_some()
        || state.method_profile.is_some()
        || env_flags::dispatch_trace_mask() != 0
        || env_flags::is_set(Flag::TrapSelfref)
        || env_flags::is_set(Flag::TraceGvd)
        || env_flags::is_set(Flag::TraceExceptions)
        || ticket.methods.check_receiver && frame.receiver_may_be_borrowed(ticket.result)
        || state
            .registers
            .get_generation_epoch(ticket.base + u32::from(ticket.result.0))
            != active.watching?
    {
        return None;
    }
    let owner = state.get_reg(ticket.result);
    if owner.to_bits() != ticket.bits || !owner.is_regular_ptr() {
        return None;
    }
    let data = owner.as_ptr::<u8>().wrapping_add(super::OBJECT_HEADER_SIZE);
    let live = state.heap.get_object(data)?;
    (live.generation() == ticket.generation && live.epoch() == ticket.epoch).then_some(edge.slot)
}

#[cfg(test)]
#[path = "../../../tests/interpreter/transient_observers.rs"]
mod tests;
