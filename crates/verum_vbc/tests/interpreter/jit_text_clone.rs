//! Direct runtime ABI, before enabling any new verifier or emitter path.
use super::*;
use crate::interpreter::dispatch_table::handlers::method_dispatch;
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

#[test]
fn maybe_drop_underfunded_after_call_keeps_owner_and_generation_for_retry() {
    use verum_common::well_known_types::{maybe_none_tag, maybe_success_tag};

    let mut state = frame();
    let initial = state.heap.allocated();
    for (some, required) in [(false, 2), (true, 3)] {
        // Allocate exactly as jit_rt_direct_method does after Map.get.
        let value = if some {
            method_dispatch::alloc_variant_with_payload(
                &mut state,
                TypeId::MAYBE,
                maybe_success_tag(),
                Value::from_i64(17),
            )
        } else {
            method_dispatch::alloc_unit_variant(&mut state, TypeId::MAYBE, maybe_none_tag())
        }
        .unwrap();
        state.set_reg(Reg(0), value);
        let bytes = state.heap.allocated();
        let generation = state.registers.get_generation(0);
        for work in 0..=required {
            state.config.typed_copy_limits.max_work = work;
            let mut ctx =
                JitRuntimeContext::new(&mut state, 0, &[], &[], &mut [], &[], 0, 0, false, None);
            ctx.out_value = SENTINEL;
            // SAFETY: the context owns the live frame for this call. Every
            // refused attempt must leave the same variant intact for retry.
            let code = unsafe {
                jit_rt_drop_typed_maybe_scalar(
                    &mut ctx,
                    pack_pc_meta(0, PC),
                    value.to_bits() as i64,
                    i64::from(TypeId::MAYBE.0),
                )
            };
            assert!(ctx.pending_error.is_none());
            if work < required {
                assert_eq!(code, BRIDGE_DEOPT_AT_PC, "some={some}, work={work}");
                assert_eq!(ctx.out_value, SENTINEL);
                assert_eq!(state.pc(), 3);
                assert_eq!(state.get_reg(Reg(0)).to_bits(), value.to_bits());
                assert_eq!(state.registers.get_generation(0), generation);
                assert_eq!(state.heap.allocated(), bytes);
                assert!(state.heap.contains(value.as_ptr()));
            } else {
                assert_eq!(code, BRIDGE_OK);
                assert_eq!(ctx.out_value as u64, Value::unit().to_bits());
                assert!(state.get_reg(Reg(0)).is_unit());
                assert_ne!(state.registers.get_generation(0), generation);
                assert_eq!(state.heap.allocated(), initial);
            }
        }
    }
}

#[test]
fn direct_unwrap_respects_the_same_budget_as_the_variant_drop() {
    use verum_common::well_known_types::{maybe_none_tag, maybe_success_tag};

    let mut state = frame();
    state.config.max_instructions = 0;
    let before = state.heap.allocated();
    for (some, work) in [(false, 2), (true, 3)] {
        let value = if some {
            method_dispatch::alloc_variant_with_payload(
                &mut state,
                TypeId::MAYBE,
                maybe_success_tag(),
                Value::from_i64(17),
            )
        } else {
            method_dispatch::alloc_unit_variant(&mut state, TypeId::MAYBE, maybe_none_tag())
        }
        .unwrap();
        let bytes = state.heap.allocated();
        state.config.typed_copy_limits.max_work = work;
        // Even with enough work, an incompatible native slot or unwrap
        // without a default must leave the receiver live for the retry.
        let refused = map_probe::try_direct_maybe_unwrap_scalar(
            &mut state,
            value,
            None::<Value>,
            TypeId::MAYBE,
            |_| None,
        );
        assert!(refused.is_none());
        assert_eq!(state.heap.allocated(), bytes);
        assert!(state.heap.contains(value.as_ptr()));
        for budget in 0..=work {
            state.config.typed_copy_limits.max_work = budget;
            let result = map_probe::try_direct_maybe_unwrap_scalar(
                &mut state,
                value,
                Some(Value::from_i64(91)),
                TypeId::MAYBE,
                Some,
            );
            if budget == work {
                assert_eq!(result.unwrap().try_as_i64(), Some(if some { 17 } else { 91 }));
                assert_eq!(state.heap.allocated(), before);
            } else {
                assert!(result.is_none(), "some={some}, work={budget}");
                assert!(state.heap.contains(value.as_ptr()));
                assert_eq!(state.heap.allocated(), bytes);
            }
        }
    }
}

#[test]
fn scalar_consumption_distinguishes_tagged_quiet_nan_from_a_live_pointer() {
    use verum_common::well_known_types::maybe_success_tag;
    let mut state = frame();
    let text = Value::from_ptr(state.heap.alloc_text(b"live").unwrap().as_ptr());
    for payload in [
        Value::from_f64(f64::from_bits(0x7ff8_0000_0000_0042)),
        Value::from_f64(f64::from_bits(0xfff8_0000_0000_0042)),
        text,
    ] {
        let before = state.heap.allocated();
        let owner = method_dispatch::alloc_variant_with_payload(
            &mut state,
            TypeId::MAYBE,
            maybe_success_tag(),
            payload,
        )
        .unwrap();
        let bytes = state.heap.allocated();
        for work in [2, 3] {
            state.config.typed_copy_limits.max_work = work;
            let result = map_probe::consume_scalar_maybe(
                &mut state,
                owner,
                None,
                TypeId::MAYBE,
                |value| Some(value.to_bits()),
            );
            if work == 3 && payload.to_bits() != text.to_bits() {
                assert!(payload.is_nan_float());
                assert_eq!(result, Some(payload.to_bits()));
                assert_eq!(state.heap.allocated(), before);
            } else {
                assert!(result.is_none());
                assert!(state.heap.contains(owner.as_ptr()));
                assert_eq!(state.heap.allocated(), bytes);
            }
            assert!(state.heap.contains(text.as_ptr()));
        }
    }
}
