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
    dispatch_table::{may_publish, validate_frame_parameter_convention},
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
    pub(in super::super) fn lookup(state: &mut InterpreterState, call: &Plan) -> Maybe<Self> {
        let slot = call.target.0 as usize % super::Cache::SLOTS;
        let frame = state.call_stack.current()?;
        let header = frame.pc.checked_sub(2)?;
        let plan = state
            .transient
            .iterations
            .slots
            .get(slot)
            .and_then(Maybe::as_ref)
            .filter(|(key, _)| *key == call.target)
            .and_then(|(_, plan)| plan.as_deref());
        let hint = plan.and_then(|p| p.backedge);
        let hit = hint.filter(|h| h.caller == frame.function && h.header == header);
        #[cfg(feature = "heap_census")]
        {
            // Denominator: exact prefix hits with can_repeat(). The mark is
            // only the admission bit (modulo 24), not proof of a live loan.
            let reason = if hit.is_some() {
                "lookup_hit"
            } else if hint.is_none() {
                if plan.is_some() {
                    "lookup_no_hint"
                } else {
                    "lookup_no_plan"
                }
            } else if frame.receiver_may_be_borrowed(call.receiver) {
                "lookup_conflict_marked"
            } else {
                "lookup_conflict_unmarked"
            };
            state
                .heap
                .census_iteration_probe(frame.function, header, call.target, reason);
        }
        hit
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
        let turns = private_turns(state, width, remaining(state), true);
        if turns == 0
            || !super::eligible(state, self.caller)
            || env_flags::dispatch_trace_mask() != 0
            || env_flags::is_set(Flag::TrapSelfref)
            || env_flags::is_set(Flag::TraceMatchtag)
            || env_flags::is_set(Flag::TraceGvd)
        {
            #[cfg(feature = "heap_census")]
            state.heap.census_iteration_probe(
                self.caller,
                self.header,
                call.target,
                if turns == 0 {
                    "warm_window"
                } else {
                    "warm_mode"
                },
            );
            return Ok(false);
        }
        let slot = call.target.0 as usize % super::Cache::SLOTS;
        let edge = Edge {
            header: self.header,
            call: call.clone(),
        };
        Ok(batch::run(state, &edge, slot, turns, cost, true)?.is_some())
    }
}

/// The first complete return must fit in the current poll window.
/// A quota schedules work, never permission to skip a poll. Only the
/// uninterrupted loan can attempt further turns. Its store and scalar
/// publication paths check each crossing independently via may_publish.
#[inline]
fn private_turns(state: &InterpreterState, width: u64, left: u64, bind_paid: bool) -> u64 {
    const MAX_TURNS: u64 = 64;
    let paid = u64::from(bind_paid);
    let window = left + paid;
    if window < width {
        return 0;
    }
    // A GC poll must run outside the loan. Even a clear cancellation
    // flag can change while the loan is active.
    if state.safepoint_next_threshold != 0
        || state.config.cancel_flag.is_some()
        || (state.config.timeout_ms != 0 && state.dispatch_deadline.is_none())
    {
        return window / width;
    }
    let limit = match state.config.max_instructions {
        0 => u64::MAX,
        limit => limit,
    };
    let budget = limit
        .saturating_sub(state.global_instruction_count)
        .saturating_add(paid);
    MAX_TURNS.min(budget / width)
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

#[cfg(feature = "heap_census")]
fn probe_at(header: u32, state: &mut InterpreterState, target: FunctionId, reason: &'static str) {
    if let Some(frame) = state.call_stack.current() {
        state
            .heap
            .census_iteration_probe(frame.function, header, target, reason);
    }
}

impl Edge {
    #[cfg(feature = "heap_census")]
    fn probe(&self, state: &mut InterpreterState, reason: &'static str) {
        probe_at(self.header, state, self.call.target, reason);
    }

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

/// The previous turn's cost is a scheduling hint, not a fresh loan.
/// A physical Bind can also start in the final part of the window when
/// its complete unchecked prefix (Bind, GetF and EXTRA) fits. After this
/// prefix, constructor, projection and consumer independently guard their
/// actual paths before any publication across a poll. Reserve enough fuel
/// for the observed path and never extend a cancellable or GC window.
#[inline]
fn physical_window(state: &InterpreterState, left: u64, width: u64) -> bool {
    if left >= width {
        return true;
    }
    if left < 2 + super::EXTRA {
        return false;
    }
    let start = state.global_instruction_count;
    let Some(end) = start.checked_add(width) else {
        return false;
    };
    (state.config.max_instructions == 0 || end <= state.config.max_instructions)
        && may_publish(state, start, end)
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
    let turns = private_turns(state, width, left, false);
    if turns == 0 && !physical_window(state, left, width) {
        #[cfg(feature = "heap_census")]
        probe_at(state.pc(), state, id, "physical_window");
        return Ok(Some(step));
    }
    let Some(edge) = Edge::link(state, id, resume) else {
        #[cfg(feature = "heap_census")]
        probe_at(state.pc(), state, id, "physical_link");
        return Ok(Some(step));
    };
    if turns != 0
        && let Some((site, opcode)) = batch::run(state, &edge, slot, turns, cost, false)?
    {
        return Ok(Some((site, opcode, Ok(DispatchResult::Continue))));
    }

    // No batch can start with zero reserved private turns. A physical
    // continuation re-enters its selected producer on a fresh frame.
    // Only the selected producer and its successfully folded consumer can
    // return to this edge. No dispatch, callback, image swap or selection of
    // a different producer can occur between iterations. A changed path
    // hands the exact committed PC and charge back to the dispatcher.
    loop {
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
        // A last turn may have committed a guarded suffix across a poll.
        // Return to the dispatcher before another physical prefix starts.
        left = left.saturating_sub(cost);
        if !physical_window(state, left, width) {
            break;
        }
    }
    Ok(Some(step))
}

pub(in crate::interpreter::dispatch_table::handlers) use batch::closed_route;
