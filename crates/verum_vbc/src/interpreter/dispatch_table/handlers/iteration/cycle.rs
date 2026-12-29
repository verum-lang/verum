//! Link an already executed register region to its own bound call edge.
//! A link lasts for this dispatch only. It carries no values, addresses,
//! borrowed permissions, or predictions about the result of the next test.
use super::super::method_dispatch;
use super::{
    DispatchResult, ExtendedSubOpcode, FunctionId, InterpreterResult, InterpreterState, Maybe,
    Opcode, POLL_MASK, Reg, Step, execute_selected, select, transient,
};
use crate::interpreter::{
    bound_cache::prefix::{Plan, Site},
    dispatch_table::validate_frame_parameter_convention,
    env_flags::{self, Flag},
};

mod batch;
#[cfg(test)]
#[path = "../../../../../tests/interpreter/iteration/batch.rs"]
mod tests;

struct Edge {
    header: u32,
    call: Plan,
}

/// Last successful schedule per producer. This is a bounded prediction,
/// never evidence that the current receiver, ABI or return is admissible.
#[derive(Clone, Copy)]
pub(in super::super) struct Backedge {
    caller: FunctionId,
    header: u32,
    cost: u16,
}

impl Backedge {
    /// Only after an exact cached Bind* match. The prefix handler has
    /// consumed two opcode bytes and paid one logical instruction.
    #[inline]
    pub(in super::super) fn lookup(state: &InterpreterState, call: &Plan) -> Maybe<Self> {
        let slot = call.target.0 as usize % super::Cache::SLOTS;
        let (key, plan) = state.transient.iterations.slots.get(slot)?.as_ref()?;
        if *key != call.target {
            return None;
        }
        let hint = plan.as_ref()?.backedge?;
        let frame = state.call_stack.current()?;
        (frame.function == hint.caller && frame.pc.checked_sub(2) == Some(hint.header))
            .then_some(hint)
    }

    /// A miss has no effect. The original handler enters the resolved
    /// method directly, with its existing Bind charge and no redispatch.
    #[inline(never)]
    pub(in super::super) fn resume(
        self,
        state: &mut InterpreterState,
        call: &Plan,
    ) -> InterpreterResult<bool> {
        let cost = u64::from(self.cost);
        let width = cost.max(2 + super::EXTRA);
        let left = remaining(state) + 1;
        if left < width
            || !super::eligible(state, self.caller)
            || env_flags::dispatch_trace_mask() != 0
            || env_flags::is_set(Flag::TrapSelfref)
            || env_flags::is_set(Flag::TraceMatchtag)
            || env_flags::is_set(Flag::TraceGvd)
        {
            return Ok(false);
        }
        let slot = call.target.0 as usize % super::Cache::SLOTS;
        let edge = Edge {
            header: self.header,
            call: call.clone(),
        };
        // A warmed private loop need not rebuild the whole call frame at
        // every clock tick. Keep the first return within this poll interval.
        // Only the uninterrupted, already admitted scalar path can continue
        // further, with a fresh deadline check before each crossing store.
        // A mutable cancellation flag always requires the dispatcher's poll.
        let turns = if state.config.cancel_flag.is_none()
            && (state.config.timeout_ms == 0 || state.dispatch_deadline.is_some())
        {
            const MAX_TURNS: u64 = 64;
            let limit = match state.config.max_instructions {
                0 => u64::MAX,
                limit => limit,
            };
            let budget = limit
                .saturating_sub(state.global_instruction_count)
                .saturating_add(1);
            MAX_TURNS.min(budget / width)
        } else {
            left / width
        };
        Ok(batch::run(state, &edge, slot, turns, cost, true)?.is_some())
    }
}

#[inline]
fn remaining(state: &InterpreterState) -> u64 {
    let now = state.global_instruction_count;
    let left = POLL_MASK - (now & POLL_MASK);
    match state.config.max_instructions {
        0 => left,
        limit => left.min(limit.saturating_sub(now)),
    }
}

impl Edge {
    fn link(state: &InterpreterState, target: FunctionId, resume: u32) -> Maybe<Self> {
        let frame = state.call_stack.current()?;
        if !frame.parameter_convention_checked
            || frame.operand_end != u32::MAX
            || frame.pc >= resume
            || !transient::verified_entry(state, frame.function)
        {
            return None;
        }
        let f = state.module.get_function(frame.function)?;
        let start = f.bytecode_offset as usize;
        let pc = start.checked_add(frame.pc as usize)?;
        let [opcode, sub] = *state.module.bytecode.get(pc..)?.first_chunk::<2>()?;
        if opcode != Opcode::Extended as u8 {
            return None;
        }
        let protocol = match ExtendedSubOpcode::from_byte(sub)? {
            ExtendedSubOpcode::BindMethodReceiver => false,
            ExtendedSubOpcode::BindProtocolReceiver => true,
            _ => return None,
        };
        let site = Site::header(state, protocol)?;
        let call = state.bound_cache.prefix(&state.module, site)?;
        (call.target == target && call.resume == resume).then_some(Self {
            header: frame.pc,
            call,
        })
    }
}

// The dispatcher has charged and validated the first instruction. A failed
// selection leaves that charge in place for the other executors.
#[inline]
pub(in crate::interpreter::dispatch_table) fn run_selected(
    state: &mut InterpreterState,
    id: FunctionId,
) -> InterpreterResult<Maybe<Step>> {
    let Some((slot, owner)) = select(state, id) else {
        return Ok(None);
    };
    run_cycle(state, id, slot, owner)
}

#[inline(never)]
fn run_cycle(
    state: &mut InterpreterState,
    id: FunctionId,
    slot: usize,
    owner: Reg,
) -> InterpreterResult<Maybe<Step>> {
    let before = state.global_instruction_count;
    let depth = state.call_stack.depth();
    let resume = state
        .call_stack
        .current()
        .expect("selected frame")
        .return_pc;
    let Some(mut step) = execute_selected(state, slot, owner) else {
        return Ok(None);
    };
    if !matches!(&step.2, Ok(DispatchResult::Continue))
        || state.call_stack.depth() + 1 != depth
        || state.pc() >= resume
    {
        return Ok(Some(step));
    }

    // The first charge and the bound call (including CallM) each cost one.
    // This observed cost only schedules repetitions. Every constituent
    // region still guards and charges its own actual path. Reserve at least
    // the entire producer prefix, even if the first turn took a short arm.
    let now = state.global_instruction_count;
    let cost = now - before + 2;
    let mut left = remaining(state);
    let width = cost.max(2 + super::EXTRA);
    if left < width {
        return Ok(Some(step));
    }
    let Some(edge) = Edge::link(state, id, resume) else {
        return Ok(Some(step));
    };
    if let Some((site, opcode)) = batch::run(state, &edge, slot, left / width, cost, false)? {
        return Ok(Some((site, opcode, Ok(DispatchResult::Continue))));
    }

    // Only the selected producer and its successfully folded consumer can
    // return to this edge. No dispatch, callback, image swap or selection of
    // a different producer can occur between iterations. A changed path
    // hands the exact committed PC and charge back to the dispatcher.
    while left >= width {
        let start = state.global_instruction_count;
        state.global_instruction_count += 1;
        #[cfg(feature = "heap_census")]
        state.heap.census_dispatch(&state.call_stack);
        state.set_pc(edge.call.resume);
        let receiver = state.get_reg(edge.call.receiver);
        let entered = method_dispatch::enter_planned_method(state, receiver, edge.call.clone());
        if !matches!(&entered, Ok(DispatchResult::Continue)) || state.call_stack.depth() != depth {
            return Ok(Some((edge.header as usize, Opcode::Extended, entered)));
        }
        state.global_instruction_count += 1;
        #[cfg(feature = "heap_census")]
        state.heap.census_dispatch(&state.call_stack);
        validate_frame_parameter_convention(state)?;
        let next = if transient::verified_entry(state, id) && !state.transient.observes_branch() {
            execute_selected(state, slot, owner)
        } else {
            None
        };
        let Some(next) = next else {
            // The call has completed. Only the unexecuted first GetF must
            // be charged again. Never reexecute Bind* or the preceding store.
            state.global_instruction_count -= 1;
            return Ok(Some((edge.header as usize, Opcode::Extended, entered)));
        };
        step = next;
        if !matches!(&step.2, Ok(DispatchResult::Continue))
            || state.call_stack.depth() + 1 != depth
            || state.pc() != edge.header
            || state.global_instruction_count - start != cost
        {
            break;
        }
        left -= cost;
    }
    Ok(Some(step))
}
