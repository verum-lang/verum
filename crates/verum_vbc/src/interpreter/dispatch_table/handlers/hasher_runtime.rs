//! Scalar dispatch for legacy DefaultHasher calls. Bulk write runs the
//! declared VBC implementation, including its ordinary receiver checks.

use super::super::super::error::InterpreterResult;
use super::super::super::heap;
use super::super::super::state::InterpreterState;
use super::cbgr_helpers::is_cbgr_ref;
use super::method_dispatch::fxhash_bytes;
use crate::instruction::Reg;
use crate::value::Value;

/// Try to intercept a DefaultHasher instance-method call by qualified
/// name.  Returns `Some(value)` when the interception fires, `None`
/// otherwise.  `func_name` is the canonical qualified form
/// (`DefaultHasher.write_byte`, `core.base.protocols.DefaultHasher.finish`, …);
/// names that don't end in `DefaultHasher.<method>` short-circuit.
pub(in super::super) fn try_intercept_default_hasher(
    state: &mut InterpreterState,
    func_name: &str,
    args_start_reg: u16,
    arg_count: u8,
    caller_base: u32,
) -> InterpreterResult<Option<Value>> {
    // Accept both bare (`DefaultHasher.<method>`) and module-prefixed
    // (`core.base.protocols.DefaultHasher.<method>`) forms.
    let method = if let Some(idx) = func_name.rfind(".DefaultHasher.") {
        &func_name[idx + ".DefaultHasher.".len()..]
    } else if let Some(m) = func_name.strip_prefix("DefaultHasher.") {
        m
    } else {
        return Ok(None);
    };

    if !matches!((method, arg_count), ("write_int" | "write_byte", 2) | ("finish", 1)) {
        return Ok(None);
    }

    // arg[0] is `self` (or `&self` / `&mut self`).  Deref CBGR refs +
    // ThinRefs so we land on the heap-record Value.
    let self_raw = state.registers.get(caller_base, Reg(args_start_reg));
    let self_val = super::heap_helpers::unwrap_ref(state, self_raw)?;
    if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceHasher) {
        let k = |v: &Value| -> &'static str {
            if is_cbgr_ref(v) { "cbgr-ref" }
            else if v.is_thin_ref() { "thin-ref" }
            else if v.is_ptr() { "ptr" }
            else if v.is_int() { "int" }
            else { "other" }
        };
        eprintln!(
            "[hasher] method={} raw={} val={} arg_reg={} base={}",
            method, k(&self_raw), k(&self_val), args_start_reg, caller_base
        );
    }

    // The DefaultHasher record is allocated as a single-field heap
    // object `[ObjectHeader][state: Value(i64)]`.  If we don't see a
    // heap pointer, the receiver isn't a DefaultHasher value — let the
    // stdlib body handle it (it can't fail any worse than the current
    // state).
    if !self_val.is_ptr() || self_val.is_nil() {
        return Ok(None);
    }
    let base = self_val.as_ptr::<u8>();
    if base.is_null()
        || !(base as usize).is_multiple_of(std::mem::align_of::<heap::ObjectHeader>())
    {
        return Ok(None);
    }
    let header = unsafe { heap::ObjectHeader::ref_or_stub(base) };
    if header.size as usize != std::mem::size_of::<Value>() {
        return Ok(None);
    }
    let state_ptr = unsafe { base.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
    let mut state_i64 = unsafe { (*state_ptr).as_i64() };

    match method {
        "write_byte" if arg_count == 2 => {
            let b_arg = state.registers.get(caller_base, Reg(args_start_reg + 1));
            let b: u8 = if b_arg.is_int() {
                (b_arg.as_i64() & 0xFF) as u8
            } else {
                0
            };
            state_i64 = fxhash_bytes(state_i64, &[b]);
            unsafe { *state_ptr = Value::from_i64(state_i64) };
            Ok(Some(Value::unit()))
        }
        "write_int" if arg_count == 2 => {
            let n_arg = state.registers.get(caller_base, Reg(args_start_reg + 1));
            let n: i64 = if n_arg.is_int() { n_arg.as_i64() } else { 0 };
            state_i64 = fxhash_bytes(state_i64, &n.to_le_bytes());
            unsafe { *state_ptr = Value::from_i64(state_i64) };
            Ok(Some(Value::unit()))
        }
        "finish" if arg_count == 1 => Ok(Some(Value::from_i64(state_i64))),
        _ => Ok(None),
    }
}
