//! Clone one borrowed element per turn. A conditional cold exit consumes
//! the fresh owner in Tier 0, otherwise native code uses it and drops it.
use super::*;
use verum_vbc::{
    bytecode::decode_instruction, instruction::UnaryIntOp, jit::verify::ScalarSlotKind,
};

fn fixture(dst: Reg, src: Reg, ty: TypeId) -> (VbcModule, FunctionId, [u32; 23]) {
    let mut m = VbcModule::new("clone.osr".into());
    let drop_text = |src| I::DropTyped {
        src,
        type_ref: TypeRef::Concrete(TypeId::TEXT),
    };
    #[rustfmt::skip]
    let body = [
        I::LoadSmallI { dst: Reg(2), value: 0 }, // index
        I::LoadSmallI { dst: Reg(3), value: 0 }, // sum
        I::Len { dst: Reg(4), arr: Reg(0), type_hint: 1 },
        I::CmpI { op: CompareOp::Lt, dst: Reg(5), a: Reg(2), b: Reg(4) },
        I::JmpNot { cond: Reg(5), offset: 13 }, // 4 -> 17
        I::GetE { dst: Reg(6), arr: Reg(0), idx: Reg(2) },
        I::CloneTyped { dst, src, type_ref: TypeRef::Concrete(ty) },
        I::JmpCmp { op: CompareOp::Ne, a: Reg(2), b: Reg(1), offset: 3 }, // 7 -> 10
        I::Concat { dst: Reg(8), a: Reg(7), b: Reg(7) },
        I::Jmp { offset: 9 }, // 9 -> 18
        text_binary(TextSubOpcode::ByteLen, Reg(9), Reg(7)),
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(3), a: Reg(3), b: Reg(9) },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(2), src: Reg(2) },
        I::CmpI { op: CompareOp::Lt, dst: Reg(5), a: Reg(2), b: Reg(4) },
        drop_text(Reg(7)), // a call can clobber flags between compare and branch
        I::JmpNot { cond: Reg(5), offset: 2 },
        I::Jmp { offset: -14 }, // 16 -> 2
        I::Ret { value: Reg(3) },
        drop_text(Reg(7)),
        text_binary(TextSubOpcode::ByteLen, Reg(9), Reg(8)),
        drop_text(Reg(8)),
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(3), a: Reg(3), b: Reg(9) },
        I::Ret { value: Reg(3) },
    ];
    let mut f = FunctionDescriptor::new(m.intern_string("sum"));
    f.id = FunctionId(0);
    f.params.push(list_text_param(&mut m, "rows"));
    f.params.push(ParamDescriptor {
        name: m.intern_string("stop"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    f.register_count = 10;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
    let id = m.add_function(f);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let mut offset = 0;
    let pcs = body.map(|_| {
        let pc = offset as u32;
        decode_instruction(&m.bytecode, &mut offset).unwrap();
        pc
    });
    (m, id, pcs)
}

#[test]
fn clone_is_a_guarded_call_in_both_abis_and_never_a_scalar_move() {
    let (m, id, pcs) = fixture(Reg(7), Reg(6), TypeId::TEXT);
    let loops = verify_osr_loop_regions(&m, id, &m.typed_facts);
    assert_eq!(loops.len(), 1);
    let region = &loops[0].region;
    let at = |i: usize| &region.instructions[region.pc_to_index[&pcs[i]]];
    assert!(region.has_runtime_ops && !at(6).deopt_to_tier0 && at(8).deopt_to_tier0);
    assert_eq!(at(6).in_slot_kinds[6], ScalarSlotKind::TaggedValue);
    assert_eq!(at(8).in_slot_kinds[7], ScalarSlotKind::TaggedValue);
    assert!(emit_aarch64(region).unwrap().deopt_pcs.contains(&pcs[6]));
    for abi in [X86CallingConv::SysV, X86CallingConv::Win64] {
        for metered in [false, true] {
            assert!(
                emit_region_for_abi(region, metered, abi)
                    .deopt_pcs
                    .contains(&pcs[6])
            );
        }
    }
    for (dst, src, ty) in [
        (6, 6, TypeId::TEXT),
        (7, 3, TypeId::TEXT),
        (7, 6, TypeId::INT),
    ] {
        let (invalid, id, _) = fixture(Reg(dst), Reg(src), ty);
        assert!(verify_osr_loop_regions(&invalid, id, &invalid.typed_facts).is_empty());
    }
}

#[test]
fn copy_is_committed_once_across_native_drop_and_cold_resume() {
    if !host_supports_native_jit() {
        return;
    }
    let (mut m, id, _) = fixture(Reg(7), Reg(6), TypeId::TEXT);
    let bytes = serialize_interpreter_cache(&mut m).unwrap();
    let input = ["heap text", "short", "a long\0line"];
    for limit in [0, 10000] {
        let mut vm = instantiate(&bytes, true, limit);
        let mut oracle = instantiate(&bytes, false, limit);
        let rows = alloc_text_list(&mut vm, &input);
        let control = alloc_text_list(&mut oracle, &input);
        let baseline = (vm.state.heap.object_count(), vm.state.heap.allocated());
        for stop in [0, 3, 2, 1, 3, 0] {
            let trigger = Value::from_i64(stop);
            let expected = oracle
                .execute_function_with_args(id, &[control, trigger])
                .unwrap();
            let prior = vm
                .state
                .baseline_jit()
                .map(|c| c.runtime_bridge_stats())
                .unwrap_or_default();
            assert_eq!(
                vm.execute_function_with_args(id, &[rows, trigger]).unwrap(),
                expected
            );
            let stats = vm.state.baseline_jit().unwrap().runtime_bridge_stats();
            let count = (stop as usize + 1).min(input.len());
            let charge: usize = input[..count]
                .iter()
                .filter(|s| s.len() > 6)
                .map(|s| size_of::<[Value; 3]>() + s.len() + 1)
                .sum();
            assert_eq!(stats.allocated_bytes - prior.allocated_bytes, charge as u64);
            assert_eq!((stats.errors, stats.reentries), (0, 0));
            assert_eq!(
                (vm.state.heap.object_count(), vm.state.heap.allocated()),
                baseline
            );
            if limit != 0 {
                assert_eq!(
                    vm.state.global_instruction_count,
                    oracle.state.global_instruction_count
                );
            }
        }
    }
}

#[test]
fn rejected_word_resumes_at_clone_but_copy_budget_failure_is_final() {
    if !host_supports_native_jit() {
        return;
    }
    let (mut m, id, _) = fixture(Reg(7), Reg(6), TypeId::TEXT);
    let bytes = serialize_interpreter_cache(&mut m).unwrap();
    for bad_word in [true, false] {
        let mut errors = [None, None];
        for (i, native) in [false, true].into_iter().enumerate() {
            let mut vm = instantiate(&bytes, native, 10000);
            let rows = if bad_word {
                alloc_bad_list(&mut vm)
            } else {
                vm.state.config.typed_copy_limits.max_allocation_bytes = 0;
                alloc_text_list(&mut vm, &["long enough"])
            };
            let before = vm.state.heap.allocated();
            let err = vm
                .execute_function_with_args(id, &[rows, Value::from_i64(1)])
                .unwrap_err();
            assert_eq!(vm.state.heap.allocated(), before);
            errors[i] = Some((err.to_string(), vm.state.global_instruction_count));
            if native {
                let stats = vm.state.baseline_jit().unwrap().runtime_bridge_stats();
                assert_eq!(stats.allocated_bytes, 0);
                assert_eq!(
                    (stats.reentries, stats.errors),
                    if bad_word { (1, 0) } else { (0, 1) }
                );
            }
        }
        assert_eq!(errors[0], errors[1]);
    }
}

/// Tier 0 owns the method in both graphs. Move the same branch across a
/// heap clone to require a cold resume before, then after, the copy.
#[test]
fn cold_push_uses_the_single_restored_text_and_resumes_after_publication() {
    use verum_vbc::{instruction::RegRange, interpreter::InterpreterError};

    for clone_first in [false, true] {
        let mut m = VbcModule::new("push_boundary".into());
        let method_id = m.intern_string("core.collections.list.List.push").0;
        let text = TypeRef::Concrete(TypeId::TEXT);
        #[rustfmt::skip]
        let mut body = [
            I::LoadSmallI { dst: Reg(3), value: 0 },
            I::Len { dst: Reg(4), arr: Reg(0), type_hint: 1 },
            I::CmpI { op: CompareOp::Lt, dst: Reg(5), a: Reg(3), b: Reg(4) },
            I::JmpNot { cond: Reg(5), offset: 12 }, // 3 -> 15
            I::GetE { dst: Reg(6), arr: Reg(0), idx: Reg(3) },
            // Infer the element on the hot path even when the clone is deferred.
            text_binary(TextSubOpcode::ByteLen, Reg(5), Reg(6)),
            I::CloneTyped { dst: Reg(7), src: Reg(6), type_ref: text.clone() },
            I::JmpCmp { op: CompareOp::Ne, a: Reg(3), b: Reg(2), offset: 5 }, // 7 -> 12
            I::RefLocal { dst: Reg(8), src: Reg(1) },
            I::SetCallWitness { type_args: vec![text.clone()] },
            I::CallM { dst: Reg(9), receiver: Reg(8), method_id, args: RegRange::new(Reg(7), 1) },
            I::Jmp { offset: 4 }, // 11 -> 15
            I::DropTyped { src: Reg(7), type_ref: text },
            I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(3), src: Reg(3) },
            I::Jmp { offset: -13 }, // 14 -> 1
            I::Len { dst: Reg(4), arr: Reg(1), type_hint: 1 },
            I::Ret { value: Reg(4) },
        ];
        if !clone_first {
            body.swap(6, 7);
            body[6] = I::JmpCmp { op: CompareOp::Ne, a: Reg(3), b: Reg(2), offset: 7 }; // 6 -> 13
            body[12] = I::Nop;
        }
        let mut f = FunctionDescriptor::new(m.intern_string("append_one"));
        f.id = FunctionId(0);
        f.params.push(list_text_param(&mut m, "rows"));
        f.params.push(list_text_param(&mut m, "out"));
        f.params.push(ParamDescriptor {
            name: m.intern_string("stop"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
        f.register_count = 10;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        let id = m.add_function(f);
        m.header.function_table_count = 1;
        m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
        let mut offset = 0;
        let pcs = body.map(|_| {
            let pc = offset as u32;
            decode_instruction(&m.bytecode, &mut offset).unwrap();
            pc
        });
        let loops = verify_osr_loop_regions(&m, id, &m.typed_facts);
        assert_eq!(loops.len(), 1, "clone_first={clone_first}");
        let region = &loops[0].region;
        let first_exit = if clone_first { 8 } else { 7 };
        assert!(region.instructions[region.pc_to_index[&pcs[first_exit]]].deopt_to_tier0);
        let bytes = serialize_interpreter_cache(&mut m).unwrap();
        for limit in [0_u64, 8, 9, 10, 11, 10000] {
            let mut reference = None;
            for native in [false, true] {
                if native && !host_supports_native_jit() {
                    continue;
                }
                let mut vm = instantiate(&bytes, native, limit);
                let rows = alloc_text_list(&mut vm, &["long incoming text"]);
                let out = alloc_text_list(&mut vm, &["old"]); // full, must grow
                let before = vm.state.heap.stats().total_allocs;
                let result = vm.execute_function_with_args(id, &[rows, out, Value::from_i64(0)]);
                let stopped = (8..=11).contains(&limit);
                let committed = !stopped || limit == 11;
                if stopped {
                    assert!(matches!(result, Err(InterpreterError::InstructionLimitExceeded {
                        count, limit: cap
                    }) if count == limit + 1 && cap == limit));
                    assert_eq!(vm.state.call_stack.current().unwrap().pc, pcs[limit as usize]);
                    // A stopped top-level host call clears its pending witness.
                    // The actual register loan survives for the debugger.
                    assert!(vm.state.pending_call_witness.is_none());
                    if limit >= 9 {
                        let loan = vm.state.get_reg(Reg(8));
                        assert!(loan.is_cbgr_regref() && loan.cbgr_regref_is_mut());
                        let slot = loan.cbgr_regref_abs();
                        let regs = &vm.state.registers;
                        assert_eq!(regs.get_absolute(slot).to_bits(), out.to_bits());
                        assert_eq!(loan.cbgr_regref_generation(), regs.get_generation(slot));
                    }
                } else {
                    assert_eq!(result.unwrap().try_as_i64(), Some(2));
                    if native {
                        let cache = vm.state.baseline_jit().unwrap();
                        assert!(cache.live_frame_exits().deoptimized > 0);
                        assert_eq!(cache.runtime_bridge_stats().allocated_bytes > 0, clone_first);
                    }
                }
                let values = vm.state.list_elements(out).unwrap();
                assert_eq!(values.len(), 1 + usize::from(committed));
                assert_eq!(guest_text_to_string(&vm, values[0]), "old");
                let copy = if committed { values[1] } else { vm.state.get_reg(Reg(7)) };
                assert_ne!(copy.to_bits(), vm.state.list_elements(rows).unwrap()[0].to_bits());
                assert_eq!(guest_text_to_string(&vm, copy), "long incoming text");
                if stopped && committed {
                    assert_eq!(vm.state.get_reg(Reg(7)).to_bits(), copy.to_bits());
                    assert_eq!(vm.state.get_reg(Reg(9)), Value::unit());
                }
                let outcome = (
                    vm.state.heap.stats().total_allocs - before,
                    (limit != 0).then_some(vm.state.global_instruction_count),
                );
                assert_eq!(*reference.get_or_insert(outcome), outcome);
            }
        }
    }
}
