//! Direct runtime ABI, before enabling any new verifier or emitter path.
use super::*;
use crate::{FunctionId, VbcModule, copy_plan::CopyFailure};
use std::sync::Arc;

const PC: u32 = 17;
const SENTINEL: i64 = -42;

fn frame() -> InterpreterState {
    let mut state = InterpreterState::new(Arc::new(VbcModule::new("clone.bridge".into())));
    state
        .call_stack
        .push_frame(FunctionId(0), 2, 0, Reg(0))
        .unwrap();
    state.registers.push_frame(2);
    state.set_reg(Reg(1), Value::unit());
    state.set_pc(3);
    state
}

fn call(state: &mut InterpreterState, value: Value, steps: u64) -> (u32, JitRuntimeContext) {
    let mut ctx = JitRuntimeContext::new(state, 0, &mut [], &[], steps, 0, true, None);
    ctx.out_value = SENTINEL;
    let meta = pack_pc_meta(u16::from(TEXT_OP_CLONE), PC);
    // SAFETY: the context has exclusive access to the live state for this call.
    let code = unsafe { jit_rt_text_op(&mut ctx, meta, value.to_bits() as i64, 0) };
    (code, ctx)
}

#[test]
fn independent_heap_clone_survives_either_release_order_without_vm_reset() {
    let mut state = frame();
    let base = state.heap.allocated();
    for input in [b"".as_slice(), b"a long\0operand", "éπ文𝄞".as_bytes()] {
        let charge = size_of::<[Value; 3]>() + input.len() + usize::from(!input.is_empty());
        state.config.typed_copy_limits.max_allocation_bytes = charge;
        for first in [Reg(0), Reg(1)] {
            let source = Value::from_ptr(state.heap.alloc_text(input).unwrap().as_ptr());
            state.set_reg(Reg(0), source);
            let (code, ctx) = call(&mut state, source, 1);
            assert_eq!(code, BRIDGE_OK);
            assert_eq!(ctx.stats.allocated_bytes, charge as u64);
            assert_eq!(ctx.stats.runtime_calls, 1);
            assert_eq!(ctx.stats.native_continuations, 1);
            assert!(ctx.pending_error.is_none());
            assert_eq!(state.pc(), PC);
            assert_eq!(state.get_reg(Reg(0)).to_bits(), source.to_bits());
            assert!(state.get_reg(Reg(1)).is_unit());
            let result = Value::from_bits(ctx.out_value as u64);
            assert_ne!(result.to_bits(), source.to_bits());
            assert!(text_storage::eq_checked(&state, source, result).unwrap());
            state.set_reg(Reg(1), result);
            let second = if first == Reg(0) { Reg(1) } else { Reg(0) };
            cbgr::drop_typed_text(&mut state, first).unwrap();
            let remaining =
                text_storage::TextStorage::checked(&state, state.get_reg(second)).unwrap();
            assert_eq!(remaining.read_extent(&state).unwrap(), input.len());
            cbgr::drop_typed_text(&mut state, second).unwrap();
            assert_eq!(state.heap.allocated(), base);
        }
    }
}

#[test]
fn invalid_or_stale_source_and_interrupted_call_bail_before_guest_effects() {
    let mut state = frame();
    let src = Value::from_ptr(state.heap.alloc_text(b"still live").unwrap().as_ptr());
    state.set_reg(Reg(0), src);
    let base = state.heap.allocated();
    let generation = state.registers.get_generation(0);
    let reject = |state: &mut InterpreterState, value: Value, steps| {
        let (code, ctx) = call(state, value, steps);
        assert_eq!(code, BRIDGE_DEOPT_AT_PC);
        assert_eq!(ctx.out_value, SENTINEL);
        assert!(ctx.pending_error.is_none());
        assert_eq!(
            ctx.stats,
            RuntimeBridgeStats {
                reentries: 1,
                ..Default::default()
            }
        );
        assert_eq!(state.pc(), 3);
        assert_eq!(state.registers.get_generation(0), generation);
        assert_eq!(state.get_reg(Reg(0)).to_bits(), src.to_bits());
        assert!(state.get_reg(Reg(1)).is_unit());
        assert_eq!(state.heap.allocated(), base);
    };
    reject(&mut state, src, 0);
    for value in [
        Value::unit(),
        Value::nil(),
        Value::from_f64(0.0),
        Value::cbgr_regref(0, generation, false),
    ] {
        reject(&mut state, value, 1);
    }
    state.grad_recording = true;
    reject(&mut state, src, 1);
    state.grad_recording = false;
    state.heap.advance_epoch();
    reject(&mut state, src, 1);
    cbgr::drop_typed_text(&mut state, Reg(0)).unwrap();
}

#[test]
fn typed_limits_are_exact_failures_and_never_retry_a_published_owner() {
    let mut state = frame();
    let small = Value::from_small_string("short").unwrap();
    let large = Value::from_ptr(state.heap.alloc_text(b"long text").unwrap().as_ptr());
    state.set_reg(Reg(0), large);
    let base = state.heap.allocated();
    state.config.typed_copy_limits.max_allocation_bytes = 0;
    let (code, ctx) = call(&mut state, small, 1);
    assert_eq!(code, BRIDGE_OK);
    assert_eq!(ctx.out_value as u64, small.to_bits());
    assert_eq!(ctx.stats.allocated_bytes, 0);
    for (value, work, failure) in [
        (small, 0, CopyFailure::WorkLimit),
        (large, 0, CopyFailure::WorkLimit),
        (large, 1, CopyFailure::AllocationLimit),
    ] {
        state.set_pc(3);
        state.config.typed_copy_limits.max_work = work;
        let (code, ctx) = call(&mut state, value, 1);
        assert_eq!(code, BRIDGE_ERROR);
        assert_eq!(ctx.pending_error_opcode, Opcode::Extended as u8);
        assert_eq!(ctx.pending_error_pc, PC);
        assert!(matches!(ctx.pending_error,
            Some(InterpreterError::InvalidOperand { message }) if message == failure.message()));
        assert_eq!(
            ctx.stats,
            RuntimeBridgeStats {
                runtime_calls: 1,
                errors: 1,
                ..Default::default()
            }
        );
        assert_eq!(ctx.out_value, SENTINEL);
        assert_eq!(state.heap.allocated(), base);
        assert_eq!(state.get_reg(Reg(0)).to_bits(), large.to_bits());
        assert!(state.get_reg(Reg(1)).is_unit());
    }
    cbgr::drop_typed_text(&mut state, Reg(0)).unwrap();
}
