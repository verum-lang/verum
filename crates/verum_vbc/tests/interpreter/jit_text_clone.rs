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
    let mut ctx = JitRuntimeContext::new(state, 0, &[], &[], &mut [], &[], steps, 0, true, None);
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

#[test]
fn text_queries_read_inline_operands_without_overwriting_cached_heap_bytes() {
    let mut state = frame();
    let heap_text = "猫xy猫";
    let record = Value::from_ptr(state.heap.alloc_text(heap_text.as_bytes()).unwrap().as_ptr());
    let before = state.heap.stats().total_allocs;
    let mut ctx = JitRuntimeContext::new(&mut state, 0, &[], &[], &mut [], &[], 1, 0, true, None);
    let inputs = ["", "x", "xy", "猫", "猫x", "猫xy", "猫猫", heap_text];
    let encode = |s: &str| Value::from_small_string(s).unwrap_or(record).to_bits() as i64;
    for a in inputs.into_iter().rev() {
        for b in inputs {
            for (op, expected) in [
                (TEXT_OP_BYTE_LEN, a.len() as i64),
                (TEXT_OP_HAS_PREFIX, i64::from(a.starts_with(b))),
                (TEXT_OP_HAS_SUFFIX, i64::from(a.ends_with(b))),
                (TEXT_OP_EQ, i64::from(a == b)),
            ] {
                let meta = pack_pc_meta(u16::from(op), PC);
                // SAFETY: ctx exclusively borrows this live VM for the call.
                let status = unsafe { jit_rt_text_op(&mut ctx, meta, encode(a), encode(b)) };
                assert_eq!(status, BRIDGE_OK);
                assert_eq!(ctx.out_value, expected, "op={op}, a={a:?}, b={b:?}");
                assert_eq!(ctx.text_cache[0].bits, record.to_bits());
                assert_eq!(ctx.text_cache[1].bits, 0);
            }
        }
    }
    assert_eq!(ctx.stats.runtime_calls, 256);
    assert_eq!(ctx.stats.native_continuations, 256);
    assert_eq!(state.heap.stats().total_allocs, before);
    state.set_reg(Reg(0), record);
    cbgr::drop_typed_text(&mut state, Reg(0)).unwrap();
}

#[test]
fn inline_queries_preserve_raw_nul_gaps_and_partial_utf8_bytes() {
    use crate::value::nanbox::NAN_SMALL_STRING_HEADER;

    let mut state = frame();
    let mut ctx = JitRuntimeContext::new(&mut state, 0, &[], &[], &mut [], &[], 1, 0, true, None);
    // Build the expected slices independently, without as_small_string or a
    // UTF-8 renderer. Only trailing padding disappears on an inline read.
    let payloads: [&[u8]; 10] = [
        b"",
        b"a",
        b"\0a",
        b"a\0b",
        b"a\0c",
        b"a\0\0\0\0b",
        b"\xff",
        b"\xfe",
        b"\xc3",
        b"\xc3\xa9",
    ];
    let raw = |bytes: &[u8]| {
        let mut padded = [0; 8];
        padded[..bytes.len()].copy_from_slice(bytes);
        Value::from_bits(NAN_SMALL_STRING_HEADER | u64::from_le_bytes(padded))
    };
    for left in payloads {
        let a = raw(left);
        assert_eq!(a.to_bits(), raw(a.as_small_string().as_bytes()).to_bits());
        assert!(!Value::from_bits(a.to_bits() | (1u64 << 63)).is_small_string());
        for right in payloads {
            let b = raw(right);
            assert_eq!(text_storage::eq_checked(&state, a, b).unwrap(), left == right);
            for (op, expected) in [
                (TEXT_OP_BYTE_LEN, left.len() as i64),
                (TEXT_OP_EQ, i64::from(left == right)),
                (TEXT_OP_HAS_PREFIX, i64::from(left.starts_with(right))),
                (TEXT_OP_HAS_SUFFIX, i64::from(left.ends_with(right))),
            ] {
                let meta = pack_pc_meta(u16::from(op), PC);
                // SAFETY: only the context accesses this live VM during the call.
                let status = unsafe {
                    jit_rt_text_op(&mut ctx, meta, a.to_bits() as i64, b.to_bits() as i64)
                };
                assert_eq!(status, BRIDGE_OK);
                assert_eq!(ctx.out_value, expected, "op={op}, a={left:?}, b={right:?}");
            }
        }
    }
    assert!(ctx.text_cache.iter().all(|slot| slot.bits == 0));
}
