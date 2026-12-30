//! Control flow and logic operation handlers for VBC interpreter dispatch.

use super::super::super::error::InterpreterResult;
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::super::do_return;
use super::arith_helpers::inline_int_i64;
use super::bytecode_io::*;
use super::string_helpers::deep_value_eq;
use crate::value::Value;

// ============================================================================
// Handler Implementations - Logic Operations
// ============================================================================

pub(in super::super) fn handle_land(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let a = read_reg(state)?;
    let b = read_reg(state)?;
    let result = state.get_reg(a).as_bool() && state.get_reg(b).as_bool();
    state.set_reg(dst, Value::from_bool(result));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_lor(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let a = read_reg(state)?;
    let b = read_reg(state)?;
    let result = state.get_reg(a).as_bool() || state.get_reg(b).as_bool();
    state.set_reg(dst, Value::from_bool(result));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_lnot(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;
    let val = state.get_reg(src);
    // `assert_ne` is `EqG` then `Not` then `Assert`, so the memo the
    // comparison left behind is addressed to the register THIS
    // instruction is about to overwrite. Forward it, or the negated
    // form would be the one shape that still reports no values.
    let after_not = state.pc();
    if let Some((reg, _, _, _)) = state.last_generic_eq
        && reg == src
    {
        if let Some(entry) = state.last_generic_eq.as_mut() {
            entry.0 = dst;
            entry.3 = after_not;
        }
    }
    // **Logical NOT** — always returns a Bool, never a bitwise complement.
    // Pre-fix the non-Bool branch fell through to integer bitwise NOT
    // (`!1i64 = -2`), which an `if` then evaluated as truthy and took
    // the wrong branch. Surface symptom: `if !is_valid_page_size(4096)`
    // when `is_valid_page_size` returns Bool true that wasn't NaN-boxed
    // as `is_bool()=true` (cross-module Call return path stores 1 as
    // Int) — pager_open_memory_with_size(4096) fails on a perfectly-
    // valid 4 KiB page.
    //

    // The bitwise complement is a separate operator (`UnOp::BitNot`)
    // that emits a different opcode (Bitwise::Not). `Opcode::Not`
    // (handle_lnot) is unconditionally logical: truthy → false,
    // falsy → true. This matches Verum's source-level semantics
    // ("`!` is logical, `~` is bitwise") and AOT codegen — which
    // already emits a `select` against the truthiness of the value,
    // not a bitwise xor.
    let result = !val.is_truthy();
    state.set_reg(dst, Value::from_bool(result));
    Ok(DispatchResult::Continue)
}

/// Logical XOR: dst = a ^^ b
pub(in super::super) fn handle_lxor(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let a = read_reg(state)?;
    let b = read_reg(state)?;
    let result = state.get_reg(a).as_bool() ^ state.get_reg(b).as_bool();
    state.set_reg(dst, Value::from_bool(result));
    Ok(DispatchResult::Continue)
}

// ============================================================================
// Handler Implementations - Jump/Branch Instructions
// ============================================================================

#[inline]
fn commit_branch(state: &mut InterpreterState, offset: i32, taken: bool) {
    let end = state.pc();
    let next = if taken {
        let target = end.wrapping_add_signed(offset);
        state.set_pc(target);
        target
    } else {
        end
    };
    crate::interpreter::transient::conditional_edge(state, end, next);
}

pub(in super::super) fn handle_jump(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let offset = read_branch_offset(state)?;
    state.set_pc(state.pc().wrapping_add_signed(offset));
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_jump_if(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let cond = read_reg(state)?;
    let offset = read_branch_offset(state)?;
    let taken = state.get_reg(cond).is_truthy();
    commit_branch(state, offset, taken);
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn handle_jump_if_not(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let cond = read_reg(state)?;
    let offset = read_branch_offset(state)?;
    let taken = !state.get_reg(cond).is_truthy();
    commit_branch(state, offset, taken);
    Ok(DispatchResult::Continue)
}

/// Fused compare-and-jump: if a == b then jump
pub(in super::super) fn handle_jump_eq(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (a, b) = read_reg2(state)?;
    let offset = read_branch_offset(state)?;
    let va = state.get_reg(a);
    let vb = state.get_reg(b);
    let is_eq = if va.is_inline_int() && vb.is_inline_int() {
        va.to_bits() == vb.to_bits()
    } else {
        deep_value_eq(&va, &vb, state)?
    };
    if is_eq {
        let new_pc = (state.pc() as i64 + offset as i64) as u32;
        state.set_pc(new_pc);
    }
    Ok(DispatchResult::Continue)
}

/// Fused compare-and-jump: if a != b then jump
pub(in super::super) fn handle_jump_ne(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (a, b) = read_reg2(state)?;
    let offset = read_branch_offset(state)?;
    let va = state.get_reg(a);
    let vb = state.get_reg(b);
    let is_ne = if va.is_inline_int() && vb.is_inline_int() {
        va.to_bits() != vb.to_bits()
    } else {
        !deep_value_eq(&va, &vb, state)?
    };
    if is_ne {
        let new_pc = (state.pc() as i64 + offset as i64) as u32;
        state.set_pc(new_pc);
    }
    Ok(DispatchResult::Continue)
}

/// Fused compare-and-jump: if a < b then jump
pub(in super::super) fn handle_jump_lt(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (a, b) = read_reg2(state)?;
    let offset = read_branch_offset(state)?;
    let va = state.get_reg(a);
    let vb = state.get_reg(b);
    let cond = if va.is_inline_int() && vb.is_inline_int() {
        inline_int_i64(va) < inline_int_i64(vb)
    } else {
        va.as_i64() < vb.as_i64()
    };
    if cond {
        let new_pc = (state.pc() as i64 + offset as i64) as u32;
        state.set_pc(new_pc);
    }
    Ok(DispatchResult::Continue)
}

/// Fused compare-and-jump: if a <= b then jump
pub(in super::super) fn handle_jump_le(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (a, b) = read_reg2(state)?;
    let offset = read_branch_offset(state)?;
    let va = state.get_reg(a);
    let vb = state.get_reg(b);
    let cond = if va.is_inline_int() && vb.is_inline_int() {
        inline_int_i64(va) <= inline_int_i64(vb)
    } else {
        va.as_i64() <= vb.as_i64()
    };
    if cond {
        let new_pc = (state.pc() as i64 + offset as i64) as u32;
        state.set_pc(new_pc);
    }
    Ok(DispatchResult::Continue)
}

/// Fused compare-and-jump: if a > b then jump
pub(in super::super) fn handle_jump_gt(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (a, b) = read_reg2(state)?;
    let offset = read_branch_offset(state)?;
    let va = state.get_reg(a);
    let vb = state.get_reg(b);
    let cond = if va.is_inline_int() && vb.is_inline_int() {
        inline_int_i64(va) > inline_int_i64(vb)
    } else {
        va.as_i64() > vb.as_i64()
    };
    if cond {
        let new_pc = (state.pc() as i64 + offset as i64) as u32;
        state.set_pc(new_pc);
    }
    Ok(DispatchResult::Continue)
}

/// Fused compare-and-jump: if a >= b then jump
pub(in super::super) fn handle_jump_ge(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let (a, b) = read_reg2(state)?;
    let offset = read_branch_offset(state)?;
    let va = state.get_reg(a);
    let vb = state.get_reg(b);
    let cond = if va.is_inline_int() && vb.is_inline_int() {
        inline_int_i64(va) >= inline_int_i64(vb)
    } else {
        va.as_i64() >= vb.as_i64()
    };
    if cond {
        let new_pc = (state.pc() as i64 + offset as i64) as u32;
        state.set_pc(new_pc);
    }
    Ok(DispatchResult::Continue)
}

// ============================================================================
// Handler Implementations - Return
// ============================================================================

pub(in super::super) fn handle_return(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let src = read_reg(state)?;
    let value = state.get_reg(src);
    // Capture any tape binding while the callee frame is still current;
    // `do_return` re-attaches it in the caller's frame.
    super::super::super::autodiff_record::capture_return(state, src);
    do_return(state, value)
}

pub(in super::super) fn handle_return_unit(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    do_return(state, Value::unit())
}

// ============================================================================
// Native 1-Byte DispatchStatus Hot Handlers (T6604)
// ============================================================================

use super::super::return_channel::DispatchStatus;

pub(in super::super) fn handle_jump_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some(offset) = read_branch_offset1_fast(state) {
        state.set_pc(state.pc().wrapping_add_signed(offset));
        return DispatchStatus::Continue;
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_jump(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_jump_if_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((cond, offset)) = read_reg_branch1_fast(state) {
        let taken = state.get_reg(cond).is_truthy();
        commit_branch(state, offset, taken);
        return DispatchStatus::Continue;
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_jump_if(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_jump_if_not_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((cond, offset)) = read_reg_branch1_fast(state) {
        let taken = !state.get_reg(cond).is_truthy();
        commit_branch(state, offset, taken);
        return DispatchStatus::Continue;
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_jump_if_not(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

macro_rules! define_narrow_cmp_jump {
    ($narrow:ident, $legacy:ident, $cmp:expr) => {
        pub(in super::super) fn $narrow(state: &mut InterpreterState) -> DispatchStatus {
            if let Some((a, b, offset)) = read_reg2_branch1_fast(state) {
                let va = state.get_reg(a);
                let vb = state.get_reg(b);
                if va.is_inline_int() && vb.is_inline_int() {
                    if ($cmp)(va, vb) {
                        let new_pc = (state.pc() as i64 + offset as i64) as u32;
                        state.set_pc(new_pc);
                    }
                    return DispatchStatus::Continue;
                }
                let prev = state.pc().wrapping_sub(3);
                state.call_stack.set_pc(prev);
            }
            #[cold]
            #[inline(never)]
            fn slow(state: &mut InterpreterState) -> DispatchStatus {
                let res = $legacy(state);
                state.dispatch_return.record(res)
            }
            slow(state)
        }
    };
}

define_narrow_cmp_jump!(handle_jump_eq_narrow, handle_jump_eq, |va: Value, vb: Value| va.to_bits() == vb.to_bits());
define_narrow_cmp_jump!(handle_jump_ne_narrow, handle_jump_ne, |va: Value, vb: Value| va.to_bits() != vb.to_bits());
define_narrow_cmp_jump!(handle_jump_lt_narrow, handle_jump_lt, |va: Value, vb: Value| inline_int_i64(va) < inline_int_i64(vb));
define_narrow_cmp_jump!(handle_jump_le_narrow, handle_jump_le, |va: Value, vb: Value| inline_int_i64(va) <= inline_int_i64(vb));
define_narrow_cmp_jump!(handle_jump_gt_narrow, handle_jump_gt, |va: Value, vb: Value| inline_int_i64(va) > inline_int_i64(vb));
define_narrow_cmp_jump!(handle_jump_ge_narrow, handle_jump_ge, |va: Value, vb: Value| inline_int_i64(va) >= inline_int_i64(vb));

pub(in super::super) fn handle_land_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, a, b)) = read_reg3_fast(state) {
        let result = state.get_reg(a).as_bool() && state.get_reg(b).as_bool();
        state.set_reg(dst, Value::from_bool(result));
        return DispatchStatus::Continue;
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_land(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_lor_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, a, b)) = read_reg3_fast(state) {
        let result = state.get_reg(a).as_bool() || state.get_reg(b).as_bool();
        state.set_reg(dst, Value::from_bool(result));
        return DispatchStatus::Continue;
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_lor(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_lxor_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if let Some((dst, a, b)) = read_reg3_fast(state) {
        let result = state.get_reg(a).as_bool() ^ state.get_reg(b).as_bool();
        state.set_reg(dst, Value::from_bool(result));
        return DispatchStatus::Continue;
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_lxor(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}

pub(in super::super) fn handle_lnot_narrow(state: &mut InterpreterState) -> DispatchStatus {
    if state.last_generic_eq.is_none()
        && let Some((dst, src)) = read_reg2_fast(state)
    {
        let result = !state.get_reg(src).is_truthy();
        state.set_reg(dst, Value::from_bool(result));
        return DispatchStatus::Continue;
    }
    #[cold]
    #[inline(never)]
    fn slow(state: &mut InterpreterState) -> DispatchStatus {
        let res = handle_lnot(state);
        state.dispatch_return.record(res)
    }
    slow(state)
}
