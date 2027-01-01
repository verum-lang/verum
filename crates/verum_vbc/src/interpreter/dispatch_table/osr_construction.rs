//! Continue a clean fixed-view exit through the VM's own construction
//! plans. The JIT cache is back in the VM and the old window is gone.
//! A miss returns the exact unpaid PC, never a restart of the old loop.

use super::{
    DispatchResult, FunctionId, InterpreterResult, InterpreterState, NARROW_DISPATCH_TABLE,
    REGION_START, START_OSR, START_READERS, START_SCALAR, charge_step, handlers,
    return_channel::DispatchStatus, take_jit_runtime_error,
};
use crate::{instruction::Opcode, jit::LiveJitStep};
use std::time::Instant;

// Bound handler selections independently of the guest budget. A selected
// scalar prefix or constructor accounts for its own complete wire span.
const MAX_ROUTES: usize = 24;

type Outcome = (usize, u8, InterpreterResult<DispatchResult>);

// Private to this continuation. A borrowed bound can accompany only
// the current charged constructor, never a cached visit or later reentry.
pub(super) struct PostOsrPoll(u64);

impl PostOsrPoll {
    fn capture(state: &InterpreterState, max: u64, deadline: Option<Instant>) -> Option<Self> {
        if deadline.is_none()
            || state.dispatch_deadline != deadline
            || state.config.max_instructions != max
            || state.config.cancel_flag.is_some()
        {
            return None;
        }
        let room = super::live_jit_poll_window(state)?;
        state.global_instruction_count.checked_add(room).map(Self)
    }

    pub(super) fn covers(&self, end: u64) -> bool {
        end < self.0
    }
}

/// The caller owns the active, checked, non-suspending frame and pinned
/// bytecode. Some returns the exact handler outcome to the existing outer
/// error/return path. None requests ordinary dispatch on the published PC.
pub(super) fn advance(
    state: &mut InterpreterState,
    body: &[u8],
    function: FunctionId,
    max: u64,
    deadline: Option<Instant>,
) -> InterpreterResult<Option<Outcome>> {
    let mut filled = false;
    for turn in 0..MAX_ROUTES {
        let pc = state.pc() as usize;
        let Some(&byte) = body.get(pc) else {
            break;
        };
        let routes = REGION_START[byte as usize];
        // These routes have a different priority or a dedicated fault path.
        if routes & START_READERS != 0 || byte == Opcode::Len as u8 {
            break;
        }
        let constructor = byte == Opcode::NewList as u8;
        if !constructor {
            // Allow one ordinary scalar setup before the first constructor.
            // Do not scan ahead, decode a fill or predict its finish address.
            if !filled && !(turn == 0 && routes == START_SCALAR) {
                break;
            }
            if routes == 0
                && !matches!(
                    Opcode::from_byte(byte),
                    Some(Opcode::Inc | Opcode::Dec | Opcode::JmpIf | Opcode::JmpNot)
                )
            {
                break;
            }
        }

        if let Some(stop) = charge_step(state, max, deadline) {
            return Err(stop.error::<true>(state, max));
        }
        if routes & START_OSR != 0 && state.baseline_jit_may_osr(function, pc as u32) {
            // The normal entry point reacquires every view from the current
            // frame, including any owner replaced or created by a constructor.
            match crate::jit::try_execute_live_osr_loop(state, max, deadline)? {
                LiveJitStep::OsrNormal | LiveJitStep::Deopted => break,
                LiveJitStep::RuntimeError { pc, opcode } => {
                    let error = take_jit_runtime_error(state, pc);
                    return Ok(Some((pc as usize, opcode, Err(error))));
                }
                // The first operation is still pending and already charged.
                LiveJitStep::EntryGuard | LiveJitStep::Skipped | LiveJitStep::ReturnedValue(_) => {}
            }
        }
        if routes & START_SCALAR != 0 && handlers::scalar_run::run(state, body, pc) {
            continue;
        }

        let charged = state.global_instruction_count;
        state.set_pc((pc + 1) as u32);
        state.record_instruction();
        let status = if constructor && let Some(poll) = PostOsrPoll::capture(state, max, deadline) {
            let outcome = handlers::memory_collections::new_list(state, Some(&poll));
            state.dispatch_return.record(outcome)
        } else {
            NARROW_DISPATCH_TABLE[byte as usize](state)
        };
        if status != DispatchStatus::Continue {
            return Ok(Some((pc, byte, state.dispatch_return.take(status))));
        }
        if constructor {
            // A short budget, a revoked plan or an ordinary reservation
            // can complete NewList alone. Only a committed prefix advances
            // the wire count beyond this constructor's charge. Both the
            // last-push and completed-loop continuations belong to the VM.
            if state.global_instruction_count == charged {
                break;
            }
            filled = true;
        } else if routes != 0 && !(Opcode::EqI as u8..=Opcode::GeF as u8).contains(&byte) {
            // A declined scalar operation can enter arbitrary VM code
            // (e.g. structural destruction). Rejoin all outer checks.
            return Ok(Some((pc, byte, Ok(DispatchResult::Continue))));
        }
    }
    Ok(None)
}

#[cfg(all(
    test,
    not(any(
        feature = "dispatch_samples",
        feature = "heap_census",
        feature = "portable_loops"
    ))
))]
#[path = "../../../tests/interpreter/osr_construction.rs"]
mod tests;
