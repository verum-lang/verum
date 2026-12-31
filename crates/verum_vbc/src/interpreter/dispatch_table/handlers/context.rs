//! Context system and capability operation handlers for VBC interpreter dispatch.
//!
//! Handles: CtxGet (0xB0), CtxProvide (0xB1), CtxEnd (0xB2), PushContext (0xB3),
//! PopContext (0xB4), Attenuate (0xB5), HasCapability (0xB6), RequireCapability (0xB7)
//!
//! Verum context system: capability-based dependency injection via `using [Ctx]` / `provide`.
//! Contexts are runtime-varying dependencies stored in task-local storage (theta). Functions
//! declare required contexts with `using [Logger, Database]`; providers are installed with
//! `provide Context = impl`. Lookup cost is ~5-30ns via vtable in task-local context stack.
//! This is NOT algebraic effects -- it is pure dependency injection with lexical scoping.

use super::super::super::error::{CbgrViolationKind, InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::bytecode_io::*;
use super::cbgr_helpers::{
    decode_cbgr_ref, is_cbgr_ref, is_cbgr_ref_mutable, strip_cbgr_ref_mutability,
};
use crate::bytecode::{decode_context_key, decode_context_member, decode_context_offset};
use crate::value::Value;
use verum_common::cbgr::caps;

// ============================================================================
// Context System Operations (0xB0-0xB4)
// ============================================================================

/// CtxGet (0xB0) - Retrieve a context value by type.
///
/// Panics with `Context X not provided` when the context is missing.
/// Accessing a context that was never provided is a programming error —
/// the caller's `using [X]` clause is a hard requirement, and the
/// previous fallback to `nil` silently propagated a null through the
/// next method call, producing a much less informative
/// `NullPointerDereference` downstream. The panic carries the actual
/// context name so `@expected-panic: Context X not provided` tests
/// can match against it.
pub(in super::super) fn handle_ctx_get(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let ctx_type = read_operand(state, decode_context_key)?;

    // CTX-STORE-AUTHORITY-1: key the ContextStack by the dense slot from
    // the module-level ONE authority — the SAME slot the CtxProvide path
    // and the user-callable `ctx_get(slot)` surface use — so the raw
    // string-id namespace no longer forks from Tier-1 / the slot surface.
    let slot = state.ctx_dense_slot(ctx_type)?;

    // Look up the context value from the stack
    match state.context_stack.get(slot) {
        Some(value) => {
            state.set_reg(dst, value);
        }
        None => {
            // Diagnostics still resolve the human-readable name from the
            // ORIGINAL string-id, not the dense slot.
            let ctx_name = state
                .module
                .strings
                .get(crate::types::StringId(ctx_type))
                .unwrap_or("unknown");
            return Err(InterpreterError::Panic {
                message: format!("Context {} not provided", ctx_name),
            });
        }
    }

    Ok(DispatchResult::Continue)
}

/// CtxProvide (0xB1) - Provide a context value for a scope.
pub(in super::super) fn handle_ctx_provide(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let ctx_type = read_operand(state, decode_context_key)?;
    let value_reg = read_reg(state)?;
    let _body_offset = read_operand(state, decode_context_offset)?;

    // CTX-STORE-AUTHORITY-1: install under the dense slot (see handle_ctx_get).
    let slot = state.ctx_dense_slot(ctx_type)?;
    let value = state.get_reg(value_reg);
    let stack_depth = state.call_stack.depth();
    state.context_stack.provide(slot, value, stack_depth);

    Ok(DispatchResult::Continue)
}

pub(super) fn provide_methods(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    let invalid = |message: &str| InterpreterError::InvalidOperand { message: message.to_owned() };
    let context = u32::try_from(read_varint(state)?).map_err(|_| invalid("invalid context slot"))?;
    let value = read_reg(state)?;
    let _end = read_operand(state, decode_context_offset)?;
    let receiver = read_type_ref(state)?;
    let receiver = state.resolve_generic_witness(&receiver)?;
    let count = read_varint(state)?;
    if count > crate::module::MAX_CONTEXT_METHODS as u64 { return Err(invalid("too many structural context methods")); }
    let mut targets = verum_common::List::with_capacity(count as usize);
    for _ in 0..count {
        let id = u32::try_from(read_varint(state)?).map_err(|_| invalid("invalid context target"))?;
        targets.push(crate::module::FunctionId(id));
    }
    state.module.validate_context_methods(context, &receiver, &targets).map_err(|message| invalid(&message))?;
    let slot = state.ctx_dense_slot(context)?;
    let table = crate::interpreter::state::ContextMethodTable { receiver, targets };
    state.context_stack.provide_lexical(slot, state.get_reg(value), state.call_stack.depth(), Some(table));
    Ok(DispatchResult::Continue)
}

pub(super) fn call_method(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    let invalid = |message: &str| InterpreterError::InvalidOperand { message: message.to_owned() };
    let dst = read_reg(state)?;
    let receiver = read_reg(state)?;
    let context = u32::try_from(read_varint(state)?).map_err(|_| invalid("invalid context slot"))?;
    let member = usize::from(read_operand(state, decode_context_member)?);
    let args = read_reg_range(state)?;
    let slot = state.ctx_dense_slot(context)?;
    let value = state.get_reg(receiver);
    let table = state.context_stack.context_methods(slot, value)
        .ok_or_else(|| invalid("active structural context lacks its checked method table"))?;
    let target = *table.targets.get(member).ok_or_else(|| invalid("invalid structural context method ordinal"))?;
    let context = state.module.structural_context(context).map_err(|message| invalid(&message))?;
    let witnesses = state.module.context_method_arguments(context, member, &table.receiver, target).map_err(|message| invalid(&message))?;
    if state.module.get_function(target).is_none_or(|f| f.params.len() != usize::from(args.count) + 1) {
        return Err(invalid("structural context call arity differs from its selected method"));
    }
    super::method_dispatch::enter_resolved_method(state, target, value, receiver, args, dst,
        (!witnesses.is_empty()).then(|| {
            crate::interpreter::WitnessTable::Owned(witnesses.into_iter().collect())
        }))
}

/// Enforce negative context exclusion (`using [!Context]`): panic iff the
/// excluded context is currently provided on the task-local context stack.
pub(super) fn check_negative(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    let ctx_type = read_operand(state, decode_context_key)?;
    let func_name_id = read_operand(state, decode_context_key)?;
    let slot = state.ctx_dense_slot(ctx_type)?;
    if state.context_stack.get(slot).is_some() {
        let ctx_name = state
            .module
            .strings
            .get(crate::types::StringId(ctx_type))
            .unwrap_or("unknown");
        let fn_name = state
            .module
            .strings
            .get(crate::types::StringId(func_name_id))
            .unwrap_or("unknown");
        return Err(InterpreterError::Panic {
            message: format!(
                "Negative context violation: context '{}' is present but excluded via using [!{}] in function '{}'",
                ctx_name, ctx_name, fn_name
            ),
        });
    }
    Ok(DispatchResult::Continue)
}

/// End the innermost lexical context.
pub(in super::super) fn handle_ctx_pop(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    state.context_stack.pop_one();
    Ok(DispatchResult::Continue)
}

/// PushContext carries an interned name followed by the handler register.
pub(in super::super) fn handle_ctx_push(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let name = read_operand(state, decode_context_key)?;
    let handler = read_reg(state)?;
    let slot = state.ctx_dense_slot(name)?;
    state.context_stack.provide(slot, state.get_reg(handler), state.call_stack.depth());
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_ctx_pop_named(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let name = read_operand(state, decode_context_key)?;
    let slot = state.ctx_dense_slot(name)?;
    state.context_stack.end_lexical_by_type(slot);
    Ok(DispatchResult::Continue)
}

// ============================================================================
// Capability Operations (0xB5-0xB7)
// ============================================================================

/// Attenuate (0xB5) - Attenuate reference capabilities monotonically (never widens).
pub(in super::super) fn handle_attenuate(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let mask = read_varint(state)? as u32;

    let can_write = crate::instruction::validate_attenuate_mask(mask).map_err(|message| {
        InterpreterError::InvalidOperand {
            message: message.into_string(),
        }
    })?;

    let src_val = state.get_reg(src);

    if can_write {
        // Write-preserving attenuation never widens an already read-only carrier.
        state.set_reg(dst, src_val);
    } else if src_val.is_thin_ref() {
        let allowed = !(crate::value::Capabilities::WRITE | crate::value::Capabilities::EXCLUSIVE);
        let attenuated = state.heap.attenuate_reference(src_val, allowed)?;
        state.set_reg(dst, attenuated);
    } else if src_val.is_fat_ref() {
        let removed = crate::value::Capabilities::WRITE | crate::value::Capabilities::EXCLUSIVE;
        let view = src_val.as_fat_ref().attenuate(removed);
        state.set_reg(dst, Value::from_fat_ref(view));
    } else if is_cbgr_ref(&src_val) {
        let attenuated = strip_cbgr_ref_mutability(src_val);
        state.set_reg(dst, attenuated);
    } else if src_val.is_regular_ptr() && !src_val.is_nil() {
        let ptr_addr = src_val.as_ptr::<u8>() as usize;
        if let Some(view) = state
            .heap
            .borrow_exposed_field(ptr_addr, crate::value::Capabilities::READ_ONLY.0)?
        {
            state.set_reg(dst, view);
        } else {
            state.cbgr_mutable_ptrs.remove(&ptr_addr);
            state.set_reg(dst, src_val);
        }
    } else {
        state.set_reg(dst, src_val);
    }

    Ok(DispatchResult::Continue)
}

/// HasCapability (0xB6) - Check if reference has specific capability.
pub(in super::super) fn handle_has_capability(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let ref_reg = read_reg(state)?;
    let cap_mask = read_varint(state)? as u32;

    let ref_val = state.get_reg(ref_reg);

    let has_all_caps = if is_cbgr_ref(&ref_val) {
        let is_mut = is_cbgr_ref_mutable(ref_val);
        check_capabilities_for_mutability(cap_mask, is_mut)
    } else if ref_val.is_regular_ptr() {
        let ptr_addr = ref_val.as_ptr::<u8>() as usize;
        let is_mut = state.cbgr_mutable_ptrs.contains(&ptr_addr);
        check_capabilities_for_mutability(cap_mask, is_mut)
    } else {
        !ref_val.is_nil()
    };

    state.set_reg(dst, Value::from_bool(has_all_caps));
    Ok(DispatchResult::Continue)
}

/// Check if all requested capabilities are satisfied given mutability status.
#[inline(always)]
pub(in super::super) fn check_capabilities_for_mutability(cap_mask: u32, is_mut: bool) -> bool {
    if (cap_mask & caps::WRITE) != 0 && !is_mut {
        return false;
    }
    if (cap_mask & caps::MUTABLE) != 0 && !is_mut {
        return false;
    }
    if (cap_mask & caps::REVOKE) != 0 && !is_mut {
        return false;
    }
    true
}

/// RequireCapability (0xB7) - Require capability, panic if not present.
pub(in super::super) fn handle_require_capability(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let ref_reg = read_reg(state)?;
    let cap_mask = read_varint(state)? as u32;

    let ref_val = state.get_reg(ref_reg);

    let (has_caps, ptr_addr) = if is_cbgr_ref(&ref_val) {
        let is_mut = is_cbgr_ref_mutable(ref_val);
        let (abs_index, _) = decode_cbgr_ref(ref_val);
        (
            check_capabilities_for_mutability(cap_mask, is_mut),
            abs_index as usize,
        )
    } else if ref_val.is_regular_ptr() {
        let ptr_addr = ref_val.as_ptr::<u8>() as usize;
        let is_mut = state.cbgr_mutable_ptrs.contains(&ptr_addr);
        (
            check_capabilities_for_mutability(cap_mask, is_mut),
            ptr_addr,
        )
    } else if ref_val.is_nil() {
        (false, 0)
    } else {
        (true, 0)
    };

    if !has_caps {
        return Err(InterpreterError::CbgrViolation {
            kind: CbgrViolationKind::CapabilityDenied,
            ptr: ptr_addr,
        });
    }

    Ok(DispatchResult::Continue)
}
