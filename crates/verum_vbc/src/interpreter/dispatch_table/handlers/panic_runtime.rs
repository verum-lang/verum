//! VBC interpreter intercepts for the `core.base.panic` surface:
//! `catch_unwind(f)` and the low-level `panic_impl(msg, file, line, col)`.
//!
//! `core/base/panic.vr` declares:
//! ```verum
//! @intrinsic("catch_unwind")
//! public fn catch_unwind<T, F: fn() -> T>(f: F) -> Result<T, PanicInfo>
//! ```
//! (`core/intrinsics/control.vr` declares a second spelling returning
//! `Result<T, IntrinsicPanicInfo>` — same field shape `{message,
//! location}`, same intercept.)
//!
//! The interpreter's bytecode handler stack catches panic-class errors
//! (T1536). New intrinsic bodies use that shared path and materialize their
//! declared nominal error. The name intercept remains for legacy archives
//! whose catch function has no intrinsic metadata or executable body.
//!
//! ## Why `call_function_sync`, NOT `execute_table_with_args` (T0619)
//!
//! `execute_table_with_args` is the TOP-LEVEL entry primitive: it pushes the
//! entry frame with `return_pc = 0` and does not preserve the caller's r0.
//! That is correct only when the callee's final `Ret` empties the stack
//! (`do_return` hits its `is_empty()` → `FinalReturn` arm before touching a
//! caller). `catch_unwind` runs the closure NESTED inside the live `main`
//! frame, so a NORMAL-returning closure's `Ret` reaches `do_return`'s
//! caller-return tail instead: it writes the result into `main`'s r0 and
//! restores `main`'s pc to the entry frame's bogus `return_pc = 0` — `main`
//! restarts from the top and spins until `InstructionLimitExceeded`. (The
//! panic path dodged it: an `Err` unwinds without running `do_return`.)
//! `call_function_sync` is the CANONICAL nested-execution primitive — it
//! captures the real `return_pc = state.pc()` and saves/restores the
//! caller's r0 (`CALLSYNC-R0-CLOBBER-1`), so the closure returns to `main`'s
//! true resume point with r0 intact.
//!
//! ## Closure shapes (CATCH-UNWIND-CLOSURE-1, T0148)
//!
//! Since #110 the codegen emits `NewClosure` heap objects for EVERY
//! lambda and named-fn reference — including zero-capture ones — so the
//! argument is virtually never a bare `FuncRef`. The pre-fix intercept
//! gated on `is_func_ref()` and therefore never fired on real code:
//! every panic escaped `catch_unwind`, failing the whole
//! assert_panics/catch_unwind conformance surface (base/panic 20+ red).
//! Both shapes are handled now:
//!   * bare `FuncRef` (NaN-boxed function id) — zero captures;
//!   * heap closure `[ObjectHeader][func_id:u32][capture_count:u32]
//!     [captures…]` (TypeId 0xC000) — captures are seeded into the
//!     callee frame's registers 0.. exactly like `handle_call_closure`.
//!
//! ## Catchable error class (PANIC-CLASS-1)
//!
//! The panic SURFACE maps to three interpreter errors:
//!   * `Panic`            — `Instruction::Panic` (builtin `panic("…")`,
//!                          stdlib assert_* via `panic(msg)`);
//!   * `AssertionFailed`  — `Instruction::Assert` (builtin `assert`);
//!   * `Unreachable`      — `Instruction::Unreachable` (builtin
//!                          `unreachable()`).
//! All three are catchable — they ARE panics in language terms.
//! Runtime faults (NullPointerAt, TypeMismatch, FunctionNotFound,
//! StackOverflow, …) and `ProcessExit` (`exit(code)` is termination,
//! not a panic) propagate unchanged: catchability there would be a
//! language-semantics decision, not an interpreter convenience.
//!
//! ## Result shapes
//!
//!   - Normal return → `Result.Ok(return_value)`  (variant tag 0)
//!   - Caught panic  → `Result.Err(PanicInfo { message, location: None })`
//!     (tag 1; PanicInfo layout: [0] message: Text, [1] location:
//!     Maybe<Location> — declaration order in panic.vr)

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;

use super::heap_helpers::{alloc_record_n_fields, extract_text_arg, wrap_in_variant};
use super::string_helpers::alloc_string_value;
use crate::instruction::Reg;
use crate::module::{FunctionDescriptor, FunctionId, VbcModule};
use crate::value::Value;

/// The panic-class subset of interpreter errors — the errors
/// `catch_unwind` converts to `Result.Err(PanicInfo)`. ONE authority
/// for "what is a panic" on the Tier-0 catch path.
pub(in super::super) fn panic_class_message(err: &InterpreterError) -> Option<&str> {
    match err {
        InterpreterError::Panic { message } | InterpreterError::LocatedPanic { message, .. }
        | InterpreterError::CbgrPanic { message, .. }
        | InterpreterError::AssertionFailed { message, .. } => Some(message),
        InterpreterError::Unreachable { .. } => Some("entered unreachable code"),
        _ => None,
    }
}

/// The v64 exception carrier owns one Text. GetException can hand the
/// same allocation to bytecode with its original one-field layout.
pub(in super::super) fn panic_packet(
    state: &mut InterpreterState,
    message: &str,
) -> InterpreterResult<Value> {
    let message = alloc_string_value(state, message)?;
    let payload = crate::interpreter::heap::OwnedPayload {
        value: message,
        declaration: crate::TypeRef::Concrete(crate::TypeId::TEXT),
    };
    match super::exceptions::own_payload(state, payload) {
        Ok(ticket) => Ok(ticket),
        Err(error) => {
            if !message.is_small_string() {
                super::text_storage::TextStorage::checked(state, message)?.destroy(state)?;
            }
            Err(error)
        }
    }
}

/// Legacy bytecode can name its defining module in the descriptor or in the
/// packed function name. An explicitly conflicting origin is never an alias.
fn canonical_panic_function(module: &VbcModule, function: &FunctionDescriptor, leaf: &str) -> bool {
    let Some(name) = module.get_string(function.name) else { return false; };
    let Ok(origin) = crate::module::declaration_origin(&module.name, function.origin_module, |id| module.get_string(id))
        else { return false; };
    let (owner, declared) = match name.rsplit_once('.') {
        Some((owner, declared)) if function.origin_module.is_none() || origin == owner => (owner, declared),
        Some(_) => return false,
        None => (origin, name),
    };
    declared == leaf && matches!(owner, "core.base.panic" | "core.intrinsics.control")
}

/// Decode the source operands before an exception owns either string.
pub(super) fn raise_at(state: &InterpreterState, message: Reg, file: Reg, line: Reg, column: Reg)
    -> InterpreterResult<super::super::DispatchResult>
{
    fn text(state: &InterpreterState, register: Reg) -> InterpreterResult<String> {
        let value = super::cbgr_helpers::resolve_arg_value(state, state.get_reg(register))?;
        if !value.is_small_string() { super::text_storage::TextStorage::checked(state, value)?; }
        state.read_text(value).ok_or_else(|| InterpreterError::InvalidOperand {
            message: "panic site requires UTF-8 Text".into(),
        })
    }
    let number = |register| {
        let value = super::cbgr_helpers::resolve_arg_value(state, state.get_reg(register))?;
        value.try_as_i64().ok_or_else(|| InterpreterError::InvalidOperand {
            message: "panic site coordinate must be an Int".into(),
        })
    };
    let message = text(state, message)?;
    let file = text(state, file)?;
    let (line, column) = (number(line)?, number(column)?);
    if file.is_empty() { return Err(InterpreterError::Panic { message }); }
    Err(InterpreterError::LocatedPanic {
        message, site: crate::interpreter::error::PanicSite { file: file.into(), line, column },
    })
}

/// Only an exception issued as a runtime panic may enter a panic catcher.
/// Validate the issuer before transferring any result.
pub(super) fn take_panic(state: &mut InterpreterState, message: Reg, file: Reg, line: Reg, column: Reg)
    -> InterpreterResult<super::super::DispatchResult>
{
    use crate::interpreter::state::PendingException;
    let operands = [message, file, line, column];
    if operands.iter().enumerate().any(|(index, register)| operands[..index].contains(register)) {
        return Err(InterpreterError::InvalidOperand { message: "panic site results overlap".into() });
    }
    let (ticket, location) = match state.current_exception.as_ref() {
        Some(PendingException::RuntimePanic(owner)) => (owner.ticket, match &owner.cause {
            InterpreterError::LocatedPanic { site, .. } => Some(site.clone()),
            _ => None,
        }),
        Some(PendingException::Thrown(_)) => return super::exceptions::handle_rethrow_exception(state),
        None => return Err(InterpreterError::InvalidOperand { message: "no panic to recover".into() }),
    };
    state.heap.borrow_owned_packet(ticket)?;
    let (name, row, col) = match location {
        Some(site) => (alloc_string_value(state, &site.file)?, site.line, site.column),
        None => (Value::from_small_string("").expect("empty inline Text"), 0, 0),
    };
    let payload = state.heap.take_owned_packet(ticket)?;
    state.current_exception = None;
    state.set_reg(message, payload.value);
    state.set_reg(file, name);
    state.set_reg(line, Value::from_i64(row));
    state.set_reg(column, Value::from_i64(col));
    Ok(super::super::DispatchResult::Continue)
}

pub(super) fn catches_unwind(module: &VbcModule, f: &FunctionDescriptor, count: u8) -> bool {
    count == 1 && f.bytecode_length == 0 && !f.has_source_body && match f.intrinsic_name {
        Some(id) => module.get_string(id) == Some("catch_unwind"),
        None => canonical_panic_function(module, f, "catch_unwind"),
    }
}

/// Try to intercept a `catch_unwind(f)` call.
///
/// Returns `Some(Result<T, PanicInfo>)` when the call is recognised,
/// `None` otherwise.
pub(in super::super) fn try_intercept_catch_unwind(
    state: &mut InterpreterState,
    callee_id: FunctionId,
    args_start_reg: u16,
    arg_count: u8,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let Some(function) = state.module.get_function(callee_id) else { return Ok(None); };
    if !catches_unwind(&state.module, function, arg_count) { return Ok(None); }

    // Retrieve the closure argument. Two callable shapes reach us
    // (CATCH-UNWIND-CLOSURE-1): bare FuncRef and heap closure.
    let closure_val = state
        .registers
        .get(caller_base, Reg(args_start_reg));
    if !closure_val.is_func_ref() {
        if !closure_val.is_regular_ptr() || !state.heap.contains(closure_val.as_ptr()) {
            return Ok(None);
        }
        let header = unsafe { super::super::super::heap::ObjectHeader::ref_or_stub(closure_val.as_ptr::<u8>()) };
        if header.type_id != crate::types::TypeId(0xC000) { return Ok(None); }
    }

    // Snapshot both stacks so a caught panic unwinds cleanly
    // (CTOR-UNWIND discipline: frames AND register windows — popping
    // call frames without releasing register windows desyncs the
    // register file; `Registers::pop_frame` also bumps generations so
    // CBGR refs into the dead windows go stale instead of dangling).
    let saved_depth = state.call_stack.depth();
    let saved_reg_top = state.registers.top();

    // Use the same environment and lexical witnesses as ordinary callbacks.
    let inner_result = super::super::call_closure_sync(state, closure_val, &[]);

    match inner_result {
        Ok(val) => {
            // Wrap in Result.Ok (tag 0).
            let ok = wrap_in_variant(state, "Result", 0, &[val])?;
            Ok(Some(ok))
        }
        Err(err) => {
            // Unwind BOTH stacks back to the pre-call snapshot before
            // building the result or re-propagating.
            while state.call_stack.depth() > saved_depth {
                if state.call_stack.pop_frame().is_err() {
                    break;
                }
            }
            if state.registers.top() > saved_reg_top {
                state.registers.pop_frame(saved_reg_top as u32);
            }

            match panic_class_message(&err) {
                Some(message) => {
                    // Build PanicInfo { message, location: None }.
                    let msg_val = alloc_string_value(state, message)?;
                    let none_loc = wrap_in_variant(state, "Maybe", 0, &[])?;
                    let panic_info =
                        alloc_record_n_fields(state, "PanicInfo", &[msg_val, none_loc])?;

                    // Wrap in Result.Err (tag 1).
                    let err_val = wrap_in_variant(state, "Result", 1, &[panic_info])?;
                    Ok(Some(err_val))
                }
                None => {
                    // Non-panic interpreter errors (StackOverflow,
                    // ProcessExit, BadOpcode, …) are not catchable by
                    // user code — propagate them.
                    Err(err)
                }
            }
        }
    }
}

pub(super) fn raises_panic(module: &VbcModule, f: &FunctionDescriptor, count: u8) -> bool {
    count == 4 && module.header.version_minor < crate::format::PANIC_SITE_VERSION
        && canonical_panic_function(module, f, "panic_impl")
}

/// Try to intercept a `panic_impl(msg, file, line, column)` call
/// (PANIC-IMPL-EXIT-1, T0148).
///
/// The stdlib body (`core/base/panic.vr::panic_impl`) writes the
/// message to stderr and calls `exit_process(101)` — the right
/// behaviour for a TOP-LEVEL panic at Tier 1, but under the
/// interpreter it turned every `panic_at(...)` / `resume_unwind(...)`
/// into `InterpreterError::ProcessExit(101)`: uncatchable by
/// `catch_unwind` (a panic MUST be catchable) and lethal to the whole
/// per-file test batch (quarantine collateral for every sibling test).
/// Direct `panic("literal")` calls never reach the body — codegen
/// compiles the bare name to `Instruction::Panic` — so this intercept
/// closes exactly the qualified/indirect callers: `panic_at`,
/// `resume_unwind`, and both `panic_impl` spellings (base.panic and
/// intrinsics.control).
///
/// Raises `InterpreterError::Panic` with the same `msg at
/// file:line:column` rendering the stdlib body writes to stderr; the
/// harness prints uncaught panics, so no diagnostic is lost.
pub(in super::super) fn try_intercept_panic_impl(
    state: &mut InterpreterState,
    callee_id: FunctionId,
    args_start_reg: u16,
    arg_count: u8,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    let Some(function) = state.module.get_function(callee_id) else { return Ok(None); };
    if !raises_panic(&state.module, function, arg_count) {
        return Ok(None);
    }

    let msg = extract_text_arg(state, args_start_reg, caller_base)?;
    let file = extract_text_arg(state, args_start_reg + 1, caller_base)?;
    let line = state
        .registers
        .get(caller_base, Reg(args_start_reg + 2))
        .as_i64();
    let column = state
        .registers
        .get(caller_base, Reg(args_start_reg + 3))
        .as_i64();

    let message = if file.is_empty() {
        msg
    } else {
        format!("{msg} at {file}:{line}:{column}")
    };
    Err(InterpreterError::Panic { message })
}
