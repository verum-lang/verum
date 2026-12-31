//! Exception handling instruction handlers for VBC interpreter.

use super::super::super::env_flags::{self, Flag};
use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::{ExceptionHandler, InterpreterState, PendingException};
use super::super::DispatchResult;
use super::super::format_value_for_print;
use super::bytecode_io::*;
use crate::{TypeRef, Value, interpreter::heap::OwnedPayload};

/// Form an opaque owner only after the ordinary declared destruction plan
/// accepts the actual payload. A raw Throw value cannot issue this evidence.
pub(super) fn own_payload(state: &mut InterpreterState, payload: OwnedPayload)
    -> InterpreterResult<Value>
{
    let plan = payload_plan(state, &payload.declaration)?;
    super::cbgr::validate_typed_drop(state, payload.value, &plan)?;
    let packet = state.heap.alloc_owned_packet(payload)?;
    state.record_allocation();
    Ok(packet)
}

fn payload_plan(state: &InterpreterState, declared: &TypeRef)
    -> InterpreterResult<crate::drop_plan::DropPlan>
{
    crate::drop_plan::build(&state.module, declared).map_err(|message| InterpreterError::InvalidOperand {
        message: message.into_string(),
    })
}

/// Preflight the whole declared plan before consuming the owner. Afterwards
/// the ticket is revoked before the first destructor can reenter a handler.
pub(super) fn discard_payload(state: &mut InterpreterState, packet: Value)
    -> InterpreterResult<()>
{
    let (value, declared) = state.heap.borrow_owned_packet(packet)?;
    if *declared == TypeRef::Concrete(crate::TypeId::TEXT) {
        // A private panic message has one fixed-size cleanup operation. Once
        // issued it can always be retired, even if a later operation exhausted
        // the interpreter's configurable recursive-work budget.
        let text = if value.is_small_string() {
            None
        } else {
            let text = super::text_storage::TextStorage::checked(state, value)?;
            text.validate_release(state)?;
            Some(text)
        };
        state.heap.take_owned_packet(packet)?;
        if let Some(text) = text {
            text.destroy(state)?;
        }
        return Ok(());
    }
    let plan = payload_plan(state, declared)?;
    super::cbgr::validate_typed_drop(state, value, &plan)?;
    let payload = state.heap.take_owned_packet(packet)?;
    super::cbgr::execute_typed_drop(state, payload.value, &plan)
}

pub(in super::super) fn discard_unread_panic(state: &mut InterpreterState) -> InterpreterResult<()> {
    if let Some(PendingException::RuntimePanic(owner)) = &state.current_exception {
        discard_payload(state, owner.ticket)?;
        state.current_exception = None;
    }
    Ok(())
}

pub(in super::super) fn handle_discard_exception(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    if state.current_exception.is_none() {
        return Err(InterpreterError::InvalidOperand {
            message: "no pending exception to discard".into(),
        });
    }
    // A legacy Throw supplies a value without a destruction declaration.
    // Only the panic issuer can authorize destruction of its private packet.
    discard_unread_panic(state)?;
    state.current_exception = None;
    state.set_reg(dst, Value::unit());
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_rethrow_exception(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let pending =
        state
            .current_exception
            .as_mut()
            .ok_or_else(|| InterpreterError::InvalidOperand {
                message: "no pending exception to rethrow".into(),
            })?;
    if let Some(handler) = state.exception_handlers.pop() {
        if let PendingException::RuntimePanic(owner) = pending {
            owner.handler_depth = handler.stack_depth;
        }
        unwind_to_handler(state, handler)?;
        return Ok(DispatchResult::Continue);
    }
    Ok(DispatchResult::Rethrow)
}

pub(in super::super) fn unhandled_throw_error(
    state: &InterpreterState,
    value: Value,
) -> InterpreterError {
    InterpreterError::Panic {
        message: format!("unhandled exception: {}", format_value_for_print(state, value)),
    }
}

pub(in super::super) fn take_unhandled_throw_or_error(
    state: &mut InterpreterState,
) -> InterpreterResult<Result<Value, InterpreterError>> {
    if matches!(state.current_exception, Some(PendingException::Thrown(_))) {
        let Some(PendingException::Thrown(value)) = state.current_exception.take() else {
            unreachable!();
        };
        return Ok(Ok(value));
    }
    take_unhandled_error(state).map(Err)
}

pub(in super::super) fn take_unhandled_error(state: &mut InterpreterState) -> InterpreterResult<InterpreterError> {
    if let Some(PendingException::RuntimePanic(owner)) = state.current_exception.as_ref() {
        let ticket = owner.ticket;
        discard_payload(state, ticket)?;
    }
    let pending = state.current_exception.take().ok_or_else(|| InterpreterError::InvalidOperand {
        message: "no pending exception to propagate".into(),
    })?;
    Ok(match pending {
        PendingException::RuntimePanic(owner) => owner.cause,
        PendingException::Thrown(value) => {
            let error = unhandled_throw_error(state, value);
            // A task leaving its outermost dispatch hands the thrown value to
            // its observer even when lexical cleanup rethrew the exception.
            if state.task_may_suspend && state.executing_task.is_some() {
                state.current_exception = Some(PendingException::Thrown(value));
            }
            error
        }
    })
}

// ============================================================================
// Exception Handling Operations
// ============================================================================

/// Publish an explicit thrown value and unwind to the nearest handler, or
/// return `DispatchResult::Rethrow` when no handler exists in this frame stack.
pub(in super::super) fn dispatch_thrown_value(
    state: &mut InterpreterState,
    error_value: Value,
) -> InterpreterResult<DispatchResult> {
    // Store the exception value
    discard_unread_panic(state)?;
    state.current_exception = Some(PendingException::Thrown(error_value));

    let debug = env_flags::is_set(Flag::TraceExceptions);
    if debug {
        eprintln!(
            "[THROW] pc={} value=0x{:x} stack_depth={} handlers={}",
            state.pc(),
            error_value.to_bits(),
            state.call_stack.depth(),
            state.exception_handlers.len()
        );
    }

    // Find the nearest exception handler
    if let Some(handler) = state.exception_handlers.pop() {
        if debug {
            eprintln!(
                "[THROW] jumping to handler_pc={} (stack_depth={}, func={:?})",
                handler.handler_pc, handler.stack_depth, handler.func_id
            );
        }
        unwind_to_handler(state, handler)?;
        Ok(DispatchResult::Continue)
    } else {
        Ok(DispatchResult::Rethrow)
    }
}

/// Throw (0xD0) - Throw an exception.
///
/// Format: `Throw error_reg`
/// Throws an exception with the value from error_reg.
/// Unwinds the stack to the nearest exception handler or errors if none.
pub(in super::super) fn handle_throw(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let error_reg = read_reg(state)?;
    let error_value = state.get_reg(error_reg);
    dispatch_thrown_value(state, error_value)
}

/// A normal return may skip lexical TryEnd instructions. A tail call
/// replaces the owner at the same depth, even for self recursion. Pop
/// only the departing suffix, without scanning the caller's handlers.
#[inline]
pub(in super::super) fn leave_frame(state: &mut InterpreterState, depth: usize) {
    while state
        .exception_handlers
        .peek()
        .is_some_and(|h| h.stack_depth >= depth)
    {
        state.exception_handlers.pop();
    }
    // A staged witness belongs to the next method in this invocation.
    // Never let it influence the caller or a replacement tail frame.
    if state.pending_call_witness.is_some() {
        state.pending_call_witness = None;
    }
}

fn owns_handler(state: &InterpreterState, handler: &ExceptionHandler) -> bool {
    handler
        .stack_depth
        .checked_sub(1)
        .and_then(|index| state.call_stack.at(index))
        .is_some_and(|frame| {
            frame.function == handler.func_id && frame.reg_base as usize == handler.reg_base
        })
}

/// Restore the same frame-owned state for Throw and caught panic (T1536).
/// Register popping invalidates CBGR slot generations; call-frame popping
/// removes generic witnesses. Context providers end with their owner frame.
pub(in super::super) fn unwind_to_handler(
    state: &mut InterpreterState,
    handler: ExceptionHandler,
) -> InterpreterResult<()> {
    // Validate before changing the tape, register generations or PC.
    if !owns_handler(state, &handler) {
        return Err(InterpreterError::InvalidBytecode {
            pc: state.pc() as usize,
            message: "exception handler does not belong to a live call frame".into(),
        });
    }
    state.transient.cancel();
    let pending = std::mem::take(&mut state.transient.local_lists.deferred);
    state.transient.local_lists.interrupt();
    state.grad_guards.unwind(handler.grad_guard_watermark);
    super::super::super::autodiff_record::restore_hessian(state, handler.hessian_watermark);
    super::super::super::autodiff_record::unwind_recording(state, handler.stack_depth);
    while state.call_stack.depth() > handler.stack_depth {
        let depth = state.call_stack.depth();
        let frame = state.call_stack.pop_frame()?;
        state.context_stack.end_scope(depth);
        state.registers.pop_frame(frame.reg_base);
    }
    // Outer handlers in this same frame remain live.
    state.exception_handlers.unwind_to_depth(handler.stack_depth.saturating_add(1));
    state.pending_call_witness = None;
    state.pending_deref_receiver = None;
    state.call_stack.set_pc(handler.handler_pc as u32);
    pending.resume_caught(state);
    Ok(())
}

/// TryBegin (0xD1) - Begin a try block.
///
/// Format: `TryBegin handler_offset:i32`
/// Sets up an exception handler at the given offset from current PC.
pub(in super::super) fn handle_try_begin(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    // Read the handler offset (signed 32-bit varint)
    let offset = read_branch_offset(state)?;

    // Calculate handler PC relative to current instruction
    let handler_pc = (state.pc() as i64 + offset as i64) as usize;
    push_handler(state, handler_pc);
    Ok(DispatchResult::Continue)
}

pub(super) fn push_handler(state: &mut InterpreterState, handler_pc: usize) {
    // Get current context
    let stack_depth = state.call_stack.depth();
    let reg_base = state.reg_base() as usize;
    let func_id = state
        .call_stack
        .current()
        .map(|f| f.function)
        .unwrap_or(crate::module::FunctionId(0));

    // Push exception handler
    let handler = super::super::super::state::ExceptionHandler {
        grad_guard_watermark: state.grad_guard_sequence,
        hessian_watermark: super::super::super::autodiff_record::hessian_watermark(state),
        handler_pc,
        stack_depth,
        reg_base,
        func_id,
    };
    if env_flags::is_set(Flag::TraceExceptions) {
        eprintln!(
            "[TRY_BEGIN] pc={} handler_pc={} stack_depth={} reg_base={} func={:?}",
            state.pc(),
            handler_pc,
            stack_depth,
            reg_base,
            func_id
        );
    }
    state.exception_handlers.push(handler);
}

/// TryEnd (0xD2) - End a try block.
///
/// Format: `TryEnd`
/// Pops the current exception handler (normal exit from try block).
pub(in super::super) fn handle_try_end(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    if !state.exception_handlers.peek().is_some_and(|handler| {
        handler.stack_depth == state.call_stack.depth() && owns_handler(state, handler)
    }) {
        return Err(InterpreterError::InvalidBytecode {
            pc: state.pc() as usize,
            message: "TryEnd without a matching TryBegin in this frame".into(),
        });
    }
    state.exception_handlers.pop();
    crate::interpreter::transient::Deferred::try_end(state);
    // A completed scope can also find an earlier result whose binding
    // was dropped and whose temporary has since been overwritten.
    super::memory_collections::Locals::after_cleanup(state);
    Ok(DispatchResult::Continue)
}

/// GetException (0xD3) - Get the current exception value.
///
/// Format: `GetException dst`
/// Gets the current exception value (set by Throw) into dst register.
pub(in super::super) fn handle_get_exception(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;

    // Get the current exception value (or unit if none)
    let exception = match &state.current_exception {
        Some(PendingException::Thrown(value)) => *value,
        Some(PendingException::RuntimePanic(owner)) => state.heap.publish_panic_record(owner.ticket)?,
        None => Value::unit(),
    };
    state.current_exception = None;
    if env_flags::is_set(Flag::TraceExceptions) {
        eprintln!(
            "[GET_EXC] pc={} dst={:?} value=0x{:x}",
            state.pc(),
            dst,
            exception.to_bits()
        );
    }
    state.set_reg(dst, exception);

    Ok(DispatchResult::Continue)
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/owned_exception_payloads.rs"]
mod owned_payload_tests;

#[cfg(test)]
#[path = "../../../../tests/interpreter/handler_owners.rs"]
mod handler_owners;
