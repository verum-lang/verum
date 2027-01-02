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

#[test]
fn clone_bridge_requires_a_concrete_text_declaration() {
    use crate::{
        instruction::Instruction,
        jit::backend::runtime_text_args,
        types::{TypeParamId, TypeRef},
    };
    let op = |type_ref| Instruction::CloneTyped {
        dst: Reg(1),
        src: Reg(0),
        type_ref,
    };
    assert_eq!(
        runtime_text_args(&op(TypeRef::Concrete(TypeId::TEXT))),
        Some((TEXT_OP_CLONE, Reg(1), Reg(0), None))
    );
    for other in [
        TypeRef::Generic(TypeParamId(0)),
        TypeRef::Concrete(TypeId::INT),
    ] {
        assert_eq!(runtime_text_args(&op(other)), None);
    }
}

// Use a real, checked store to an independent register. The fixture cannot
// classify its own writes as disjoint or renew the Text owner's epoch.
fn mutation_frame() -> InterpreterState {
    use crate::{
        bytecode::encode_instruction, instruction::Instruction, module::FunctionDescriptor,
    };
    let mut image = VbcModule::new("clone.mutation".into());
    let mut entry = FunctionDescriptor::new(image.intern_string("tick"));
    entry.id = FunctionId(0);
    entry.register_count = 5;
    encode_instruction(
        &Instruction::DerefMut {
            ref_reg: Reg(2),
            value: Reg(3),
        },
        &mut image.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(4) }, &mut image.bytecode);
    entry.bytecode_length = image.bytecode.len() as u32;
    image.functions.push(entry);
    let mut state = InterpreterState::new(Arc::new(image));
    state
        .call_stack
        .push_frame(FunctionId(0), 5, 0, Reg(0))
        .unwrap();
    state.registers.push_frame(5);
    state.config.cbgr_enabled = true;
    state.set_reg(Reg(1), Value::unit());
    state
}

fn register_store(state: &mut InterpreterState) {
    use crate::interpreter::dispatch_table::DISPATCH_TABLE;
    let epoch = state.heap.epoch();
    let generation = state.registers.get_generation(4);
    state.set_reg(Reg(2), Value::cbgr_regref(4, generation, true));
    state.set_reg(Reg(3), Value::from_i64(epoch as i64));
    state.set_pc(1);
    DISPATCH_TABLE[Opcode::DerefMut as usize](state).unwrap();
    assert_eq!(state.get_reg(Reg(4)).try_as_i64(), Some(epoch as i64));
    assert_eq!(state.heap.epoch(), epoch + 1);
}

fn refuse_clone(state: &mut InterpreterState, value: Value) {
    let pc = state.pc();
    let bytes = state.heap.allocated();
    let allocs = state.heap.stats().total_allocs;
    let regs = [0, 1].map(|i| {
        (
            state.get_reg(Reg(i)).to_bits(),
            state.registers.get_generation(u32::from(i)),
        )
    });
    let (code, ctx) = call(state, value, 1);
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
    assert_eq!(state.pc(), pc);
    assert_eq!(state.heap.allocated(), bytes);
    assert_eq!(state.heap.stats().total_allocs, allocs);
    assert_eq!(
        regs,
        [0, 1].map(|i| (
            state.get_reg(Reg(i)).to_bits(),
            state.registers.get_generation(u32::from(i))
        ))
    );
}

#[test]
fn disjoint_store_preserves_only_a_complete_immutable_inline_clone_source() {
    let mut state = mutation_frame();
    let input = b"source\0bytes";
    let bytes = size_of::<[Value; 3]>() + input.len() + 1;
    let start = state.heap.allocated();
    for first in [Reg(0), Reg(1)] {
        let source = state.heap.alloc_text(input).unwrap();
        let value = Value::from_ptr(source.as_ptr());
        state.set_reg(Reg(0), value);
        let issued = (source.generation(), source.epoch());
        register_store(&mut state);
        register_store(&mut state);
        assert_ne!(source.epoch(), state.heap.current_epoch());
        let before = state.heap.allocated();
        for (work, limit, reason) in [
            (0, bytes, CopyFailure::WorkLimit),
            (1, bytes - 1, CopyFailure::AllocationLimit),
        ] {
            state.config.typed_copy_limits.max_work = work;
            state.config.typed_copy_limits.max_allocation_bytes = limit;
            let (code, ctx) = call(&mut state, value, 1);
            assert_eq!(code, BRIDGE_ERROR);
            assert_eq!(ctx.pending_error_pc, PC);
            assert_eq!(ctx.pending_error_opcode, Opcode::Extended as u8);
            assert!(
                matches!(ctx.pending_error, Some(InterpreterError::InvalidOperand { message }) if message == reason.message())
            );
            assert_eq!(ctx.out_value, SENTINEL);
            assert_eq!(
                ctx.stats,
                RuntimeBridgeStats {
                    runtime_calls: 1,
                    errors: 1,
                    ..Default::default()
                }
            );
            assert_eq!(state.heap.allocated(), before);
            assert_eq!(state.get_reg(Reg(0)).to_bits(), value.to_bits());
            assert!(state.get_reg(Reg(1)).is_unit());
        }
        state.config.typed_copy_limits.max_allocation_bytes = bytes;
        let (code, ctx) = call(&mut state, value, 1);
        assert_eq!(code, BRIDGE_OK);
        assert_eq!(
            ctx.stats,
            RuntimeBridgeStats {
                runtime_calls: 1,
                native_continuations: 1,
                allocated_bytes: bytes as u64,
                ..Default::default()
            }
        );
        assert_eq!((source.generation(), source.epoch()), issued);
        let result = Value::from_bits(ctx.out_value as u64);
        assert_ne!(value.to_bits(), result.to_bits());
        assert!(text_storage::eq_checked(&state, value, result).unwrap());
        state.set_reg(Reg(1), result);
        register_store(&mut state);
        // The fresh clone has writable reservation, unlike the input.
        assert_eq!(
            text_storage::TextStorage::checked(&state, result)
                .unwrap()
                .capacity,
            input.len()
        );
        refuse_clone(&mut state, result);
        let second = if first == Reg(0) { Reg(1) } else { Reg(0) };
        cbgr::drop_typed_text(&mut state, first).unwrap();
        let retained = text_storage::TextStorage::checked(&state, state.get_reg(second)).unwrap();
        assert_eq!(retained.read_extent(&state).unwrap(), input.len());
        cbgr::drop_typed_text(&mut state, second).unwrap();
        assert_eq!(state.heap.allocated(), start);
    }
}

#[test]
fn disjoint_store_cannot_restore_mutable_revoked_or_partial_clone_authority() {
    use crate::value::Capabilities;
    let mut state = mutation_frame();
    let source = state.heap.alloc_text(b"source bytes").unwrap();
    let owner = source.as_ptr().addr();
    let value = Value::from_ptr(source.as_ptr());
    state.set_reg(Reg(0), value);
    register_store(&mut state);
    let storage = text_storage::TextStorage::checked(&state, value).unwrap();
    for address in [owner, storage.data.addr(), owner + 8, storage.data.addr() + 1] {
        assert!(state.cbgr_mutable_ptrs.insert(address));
        refuse_clone(&mut state, value);
        assert!(state.cbgr_mutable_ptrs.remove(&address));
    }
    let rights = source.header().capabilities;
    // SAFETY: the fixture restricts its own live allocation before the call.
    unsafe { (*source.as_ptr()).capabilities = Capabilities::WRITE };
    refuse_clone(&mut state, value);
    // SAFETY: a refused clone has left the same allocation live.
    unsafe { (*source.as_ptr()).capabilities = rights };
    // A shorter prefix remains a readable Text. It no longer covers the
    // complete allocation, so there is no cross-epoch certificate.
    let fields = source.data_ptr().cast::<Value>();
    // SAFETY: the owned Text header contains a checked three-word record.
    let length = unsafe { fields.add(1).replace(Value::from_i64(2)) };
    assert_eq!(
        text_storage::TextStorage::checked(&state, value)
            .unwrap()
            .len,
        2
    );
    refuse_clone(&mut state, value);
    // SAFETY: the rejected operation left the original field live.
    unsafe { fields.add(1).write(length) };
    cbgr::drop_typed_text(&mut state, Reg(0)).unwrap();
}

#[test]
fn raw_text_address_export_outlives_ticket_revocation_for_clone_admission() {
    use crate::value::Capabilities;
    for direct in [false, true] {
        let mut state = mutation_frame();
        let source = state.heap.alloc_text(b"exported text").unwrap();
        let owner = source.as_ptr().addr();
        let value = Value::from_ptr(source.as_ptr());
        state.set_reg(Reg(0), value);
        register_store(&mut state);
        if direct {
            state.heap.expose_object_field(owner, 0).unwrap();
        } else {
            let ticket = state
                .heap
                .project_object_field(owner, 0, Capabilities::READ_ONLY)
                .unwrap();
            refuse_clone(&mut state, value);
            assert!(state.heap.projection_address(ticket).unwrap().is_some());
        }
        state.heap.revoke_projections(owner);
        assert!(!state.heap.has_projections(owner));
        register_store(&mut state);
        refuse_clone(&mut state, value);
        cbgr::drop_typed_text(&mut state, Reg(0)).unwrap();
    }
}

#[test]
fn later_disjoint_store_cannot_erase_an_unknown_write_or_clock_wrap() {
    let mut state = mutation_frame();
    let source = state.heap.alloc_text(b"old bytes").unwrap();
    let value = Value::from_ptr(source.as_ptr());
    state.set_reg(Reg(0), value);
    state.heap.advance_epoch();
    register_store(&mut state);
    refuse_clone(&mut state, value);
    while state.heap.epoch() < u64::from(source.epoch()) + (1 << 16) {
        state.heap.advance_epoch();
    }
    assert_eq!(source.epoch(), state.heap.current_epoch());
    refuse_clone(&mut state, value);
    cbgr::drop_typed_text(&mut state, Reg(0)).unwrap();
}
