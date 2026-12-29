//! Narrow opcode handler return channel (T6604).
//!
//! Current VBC dispatch handlers return `InterpreterResult<DispatchResult>`,
//! which returns a wide multi-word `Result<DispatchResult, InterpreterError>`
//! by value across every indirect function-pointer call even when >99% of
//! opcodes return `Ok(DispatchResult::Continue)`.
//!
//! This module defines the 1-byte [`DispatchStatus`] return channel and its
//! cold side-slot [`PendingDispatchOutcome`] so handlers on the hot path return
//! a single byte in a machine register (`0 = Continue`, `1 = ControlFlow`,
//! `2 = Fault`), writing the rare control-flow value or boxed error only on
//! cold exits.

use super::DispatchResult;
use crate::interpreter::error::{InterpreterError, InterpreterResult};
use crate::value::Value;

/// Single-byte hot-path return code for opcode dispatch handlers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum DispatchStatus {
    /// Normal fall-through to next instruction (hot path: zero payload written).
    Continue = 0,
    /// Non-continue control flow (`Return`, `FinalReturn`, `Yield`, `Rethrow`)
    /// placed in the cold side-slot.
    ControlFlow = 1,
    /// Runtime error placed in the cold side-slot (preserving full error detail).
    Fault = 2,
}

const _: () = assert!(std::mem::size_of::<DispatchStatus>() == 1);

/// Cold non-continue outcome payload stored out-of-line in interpreter state
/// rather than returned on the stack by every `Continue` handler.
#[derive(Debug)]
pub enum PendingDispatchOutcome {
    /// Return from current function with value.
    Return(Value),
    /// Final return from dispatch loop with value.
    FinalReturn(Value),
    /// Yield from generator.
    Yield(Value),
    /// Propagate pending exception without attaching a fresh fault site.
    Rethrow,
    /// Cold interpreter error (boxed to keep slot compact).
    Fault(Box<InterpreterError>),
}

/// Out-of-line side-slot accompanying [`DispatchStatus`].
#[derive(Debug, Default)]
pub struct DispatchReturnSlot {
    pending: Option<PendingDispatchOutcome>,
}

impl DispatchReturnSlot {
    /// Create an empty side-slot.
    pub fn new() -> Self {
        Self { pending: None }
    }

    /// Encode a legacy `InterpreterResult<DispatchResult>` into the narrow
    /// 1-byte [`DispatchStatus`] + cold side-slot without losing any variant
    /// or error detail.
    #[inline]
    pub fn record(&mut self, outcome: InterpreterResult<DispatchResult>) -> DispatchStatus {
        match outcome {
            Ok(DispatchResult::Continue) => DispatchStatus::Continue,
            other => self.record_non_continue(other),
        }
    }

    /// Cold out-of-line encoder for non-`Continue` outcomes so hot opcode
    /// thunks only emit `mov w0, #0; ret` on the common fall-through path.
    #[cold]
    #[inline(never)]
    pub fn record_non_continue(
        &mut self,
        outcome: InterpreterResult<DispatchResult>,
    ) -> DispatchStatus {
        match outcome {
            Ok(DispatchResult::Continue) => DispatchStatus::Continue,
            Ok(DispatchResult::Return(v)) => {
                self.pending = Some(PendingDispatchOutcome::Return(v));
                DispatchStatus::ControlFlow
            }
            Ok(DispatchResult::FinalReturn(v)) => {
                self.pending = Some(PendingDispatchOutcome::FinalReturn(v));
                DispatchStatus::ControlFlow
            }
            Ok(DispatchResult::Yield(v)) => {
                self.pending = Some(PendingDispatchOutcome::Yield(v));
                DispatchStatus::ControlFlow
            }
            Ok(DispatchResult::Rethrow) => {
                self.pending = Some(PendingDispatchOutcome::Rethrow);
                DispatchStatus::ControlFlow
            }
            Err(err) => {
                self.pending = Some(PendingDispatchOutcome::Fault(Box::new(err)));
                DispatchStatus::Fault
            }
        }
    }

    /// Clear any pending cold outcome (used on interpreter reset).
    #[inline]
    pub fn clear(&mut self) {
        self.pending = None;
    }

    /// Decode a non-`Continue` status back into the exact `InterpreterResult<DispatchResult>`.
    #[inline]
    pub fn take(&mut self, status: DispatchStatus) -> InterpreterResult<DispatchResult> {
        match status {
            DispatchStatus::Continue => Ok(DispatchResult::Continue),
            DispatchStatus::ControlFlow => match self.pending.take() {
                Some(PendingDispatchOutcome::Return(v)) => Ok(DispatchResult::Return(v)),
                Some(PendingDispatchOutcome::FinalReturn(v)) => Ok(DispatchResult::FinalReturn(v)),
                Some(PendingDispatchOutcome::Yield(v)) => Ok(DispatchResult::Yield(v)),
                Some(PendingDispatchOutcome::Rethrow) => Ok(DispatchResult::Rethrow),
                Some(PendingDispatchOutcome::Fault(e)) => Err(*e),
                None => Err(InterpreterError::Panic {
                    message: "DispatchStatus::ControlFlow missing pending outcome".into(),
                }),
            },
            DispatchStatus::Fault => match self.pending.take() {
                Some(PendingDispatchOutcome::Fault(e)) => Err(*e),
                _ => Err(InterpreterError::Panic {
                    message: "DispatchStatus::Fault missing pending error".into(),
                }),
            },
        }
    }

    /// True when no cold outcome is queued.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.pending.is_none()
    }
}

/// Measured ABI widths (in bytes) of the current vs narrow handler return channels.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReturnChannelLayoutMetrics {
    /// `size_of::<InterpreterResult<DispatchResult>>()` (current `Handler` return ABI).
    pub legacy_result_bytes: usize,
    /// `size_of::<DispatchResult>()` (current `Ok` variant payload).
    pub dispatch_result_bytes: usize,
    /// `size_of::<InterpreterError>()` (current `Err` variant payload).
    pub interpreter_error_bytes: usize,
    /// `size_of::<DispatchStatus>()` (narrow 1-byte register return ABI).
    pub narrow_status_bytes: usize,
    /// `size_of::<Option<PendingDispatchOutcome>>()` (cold side-slot storage).
    pub cold_slot_bytes: usize,
}

/// Inspect exact ABI byte sizes of current vs narrow dispatch return channels.
pub const fn layout_metrics() -> ReturnChannelLayoutMetrics {
    ReturnChannelLayoutMetrics {
        legacy_result_bytes: std::mem::size_of::<InterpreterResult<DispatchResult>>(),
        dispatch_result_bytes: std::mem::size_of::<DispatchResult>(),
        interpreter_error_bytes: std::mem::size_of::<InterpreterError>(),
        narrow_status_bytes: std::mem::size_of::<DispatchStatus>(),
        cold_slot_bytes: std::mem::size_of::<Option<PendingDispatchOutcome>>(),
    }
}
