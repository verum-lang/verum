//! Tier 0 consumer of the same verified multi-block loop graph as native OSR.
//! Only an executed backward edge requests verification. A plan belongs to
//! one image, contains no heap or frame pointers and never allocates code.
mod arrays;
mod blocks;
mod execute;
#[cfg(feature = "heap_census")]
mod mix;
mod plan;

use crate::{
    interpreter::{InterpreterState, dispatch_table, env_flags, transient},
    jit::verify::verify_portable_loop_regions,
    module::FunctionId,
};
use plan::Plan;
use verum_common::{Map, Maybe, Shared};

struct Progress {
    next_pc: u32,
    steps: usize,
    #[cfg(feature = "heap_census")]
    mix: mix::Mix,
    #[cfg(feature = "heap_census")]
    published: u32,
}

// Cap both the number of verifications (including misses) and retained IR.
// Nested regions can contain copies of the same inner loop.
const MAX_NODES: usize = 32_768;
const MAX_STEPS: u64 = 65_536;

#[derive(Default)]
pub(in crate::interpreter) struct Cache {
    visited: transient::ProofSlots<FunctionId, (), 128>,
    plans: Map<(FunctionId, u32), Shared<Plan>>,
    nodes: usize,
    headers: u64,
}

impl Cache {
    #[inline]
    fn bit(id: FunctionId, pc: u32) -> u64 {
        1u64 << ((id.0 ^ pc) & 63)
    }

    /// A negative filter only. The exact identity is checked on every hit.
    #[inline]
    pub(in crate::interpreter) fn may_enter(&self, id: FunctionId, pc: u32) -> bool {
        self.headers & Self::bit(id, pc) != 0
    }
}

// The plan may survive a native cache reset. Check ownership again on
// every candidate hit, before touching any guest register or array view.
#[inline]
fn available(state: &InterpreterState, id: FunctionId) -> bool {
    state
        .active_baseline_jit()
        .is_none_or(|cache| cache.declined_function(&state.module, id))
}

#[cold]
pub(super) fn discover(state: &mut InterpreterState, id: FunctionId) {
    if !available(state, id) || !transient::verified_entry(state, id) {
        return;
    }
    let Cache {
        visited,
        plans,
        nodes,
        headers,
    } = &mut state.transient.portable;
    let module = &state.module;
    visited.slot(id.0, id, || {
        if *nodes == MAX_NODES {
            return None;
        }
        for region in verify_portable_loop_regions(module, id, &module.typed_facts) {
            if region.region.instructions.len() > MAX_NODES - *nodes {
                continue;
            }
            let Some(plan) = Plan::lower(module, region) else {
                continue;
            };
            if plan.function != id || plan.steps.len() > MAX_NODES - *nodes {
                continue;
            }
            let key = (id, plan.entry_pc);
            if !plans.contains_key(&key) {
                *nodes += plan.steps.len();
                *headers |= Cache::bit(id, plan.entry_pc);
                plans.insert(key, Shared::new(plan));
            }
        }
        Some(())
    });
}

fn select(state: &InterpreterState, id: FunctionId, code: &[u8], pc: u32) -> Maybe<Shared<Plan>> {
    let plan = state.transient.portable.plans.get(&(id, pc))?;
    if !transient::verified_entry(state, id)
        || !available(state, id)
        || state.config.count_instructions
        || state.cbgr_diagnostics.is_some()
        || state.config.trace_enabled
        || env_flags::is_set(env_flags::Flag::TraceEqRuntime)
        || state.task_may_suspend
        || state.turn_yielded
        || state.hessian_input.is_some()
        || state.call_stack.current_generic_witnesses().is_some()
        || state.pending_call_witness.is_some()
        || state.pending_deref_receiver.is_some()
        || state.cbgr_deref_source.is_some()
        || state.transient.pending_projection()
        || state.transient.observes_branch()
        || state.transient.growth.is_some()
    {
        return None;
    }
    let frame = state.call_stack.current()?;
    let body = state.module.get_function(id)?;
    let start = body.bytecode_offset as usize;
    let end = start.checked_add(body.bytecode_length as usize)?;
    if frame.function != id
        || frame.pc != pc
        || body.id != id
        || !frame.parameter_convention_checked
        || frame.operand_end != u32::MAX
        || frame.reg_count != plan.registers
        || frame.reg_count != body.register_count
        || frame.reg_base.checked_add(u32::from(frame.reg_count))? as usize != state.registers.top()
        || !std::ptr::eq(code, state.module.bytecode.get(start..end)?)
    {
        return None;
    }
    Some(plan.clone())
}

/// The caller already charged the first operation. A failed guard before
/// that operation falls through to its handler with the same charge. Later
/// exits commit the successful prefix and resume at the first unpaid PC.
#[inline(never)]
pub(in crate::interpreter) fn run(
    state: &mut InterpreterState,
    id: FunctionId,
    code: &[u8],
    pc: u32,
) -> bool {
    let Some(plan) = select(state, id, code, pc) else {
        return false;
    };
    let end = match state.config.max_instructions {
        0 => u64::MAX,
        fuel => fuel,
    };
    let remaining = end.saturating_sub(state.global_instruction_count);
    let limit = (1 + remaining.min(MAX_STEPS - 1))
        .min(dispatch_table::live_jit_poll_window(state).unwrap_or(MAX_STEPS));
    let Some(progress) = execute::run(state, &plan, limit as usize) else {
        return false;
    };
    state.global_instruction_count += progress.steps as u64 - 1;
    state.set_pc(progress.next_pc);
    #[cfg(feature = "heap_census")]
    progress.record(&mut state.heap, id, pc);
    #[cfg(feature = "dispatch_samples")]
    crate::interpreter::samples::region("portable_loop");
    true
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/portable_dispatch.rs"]
mod tests;
