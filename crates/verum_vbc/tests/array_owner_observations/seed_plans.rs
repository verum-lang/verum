//! A decoded fill site belongs to one image. Its loop bound, OSR eligibility
//! and allocation rights still belong to the current invocation.
use super::*;
use verum_vbc::{jit::JitPolicy, typed_facts::TypedExecutionFacts};

fn body(word: i64) -> VbcModule {
    let mut m = VbcModule::new("seed".into());
    let literal = I::LoadI {
        dst: Reg(4),
        value: word,
    };
    assert_eq!(append_fill(&mut m, "fill", literal), ID);
    m.header.function_table_count = 1;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    m
}

fn append_fill(m: &mut VbcModule, name: &str, literal: I) -> FunctionId {
    let mut f = FunctionDescriptor::new(m.intern_string(name));
    f.id = FunctionId(m.functions.len() as u32);
    f.bytecode_offset = m.bytecode.len() as u32;
    f.register_count = 6;
    f.params.push(ParamDescriptor {
        name: m.intern_string("limit"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    f.return_type = TypeRef::Concrete(TypeId::INT);
    let mut ops = repeat_ops(49, 0);
    ops[2] = literal;
    // r5 changes on the first iteration, before the next read of r0.
    ops[7] = I::CloneTyped {
        dst: Reg(5),
        src: Reg(2),
        type_ref: TypeRef::Concrete(TypeId::INT),
    };
    ops[8] = I::ListPush {
        list: ARRAY,
        val: Reg(5),
    };
    f.bytecode_length = encode_instructions_with_fixup(&ops.as_slice()[1..], &mut m.bytecode) as u32;
    m.add_function(f)
}

fn call(vm: &mut Interpreter, n: i64) -> *mut u8 {
    let steps = vm.state.global_instruction_count;
    let raw = vm
        .execute_function_with_args(ID, &[Value::from_i64(n)])
        .unwrap();
    assert_eq!(
        vm.state.global_instruction_count - steps,
        8 + 6 * n.max(0) as u64
    );
    raw.try_as_i64().unwrap() as *mut u8
}

fn warm(vm: &mut Interpreter) -> *mut u8 {
    vm.state.config.jit_policy = JitPolicy::Disabled;
    vm.state.config.timeout_ms = 0;
    vm.state.config.max_instructions = 0;
    let data = call(vm, 49);
    assert_contents(vm, data, 64, 49);
    assert_eq!(vm.state.heap.stats().elided_allocs, 2);
    data
}

#[test]
fn rebinding_an_identical_site_drops_the_plan_but_keeps_exported_backings() {
    let replacement = InterpreterImage::from_linked(body(74).into()).unwrap();
    for mut vm in module_machines(body(73)).into_iter().skip(1) {
        let first = warm(&mut vm);
        let original = vm.state.module.clone();
        vm.state.module = replacement.module().clone();
        let second = call(&mut vm, 49);
        vm.state.module = original;
        let third = call(&mut vm, 49);
        assert_ne!(first, third);
        for data in [first, third] {
            assert_contents(&vm, data, 64, 49);
        }
        let buffer = vm.state.heap.get_object(second).unwrap();
        for slot in buffer.data_slice()[..49 * size_of::<Value>()].chunks_exact(size_of::<Value>())
        {
            assert_eq!(slot, Value::from_i64(74).to_bits().to_ne_bytes());
        }
        // Direct host rebinding does not admit even the original image again.
        assert_eq!(vm.state.heap.stats().elided_allocs, 2);
    }
}

#[test]
fn changing_one_opcode_through_make_mut_cannot_reuse_a_warm_fill() {
    use std::sync::Arc;
    use verum_vbc::{bytecode::decode_instruction, instruction::Opcode};

    for mut vm in module_machines(body(0)).into_iter().skip(1) {
        vm.state.config.jit_policy = JitPolicy::Disabled;
        vm.state.config.timeout_ms = 0;
        vm.state.config.max_instructions = 0;
        let original = call(&mut vm, 49);
        let elided = vm.state.heap.stats().elided_allocs;
        assert_eq!(elided, 2);
        let id = Arc::as_ptr(&vm.state.module);
        let code = &vm.state.module.bytecode;
        let mut pc = vm.state.module.get_function(ID).unwrap().bytecode_offset as usize;
        assert!(matches!(
            decode_instruction(code, &mut pc).unwrap(),
            I::NewList { dst: ARRAY, .. }
        ));
        let site = pc;
        assert!(matches!(
            decode_instruction(code, &mut pc).unwrap(),
            I::LoadI {
                dst: Reg(4),
                value: 0
            }
        ));
        // Zero and r0 share the same wire operand. Keep every PC and
        // descriptor unchanged. Hold no second strong Arc in this test.
        Arc::make_mut(&mut vm.state.module).bytecode[site] = Opcode::Mov.to_byte();
        assert_ne!(Arc::as_ptr(&vm.state.module), id);
        let mut changed_pc = site;
        assert!(matches!(
            decode_instruction(&vm.state.module.bytecode, &mut changed_pc).unwrap(),
            I::Mov {
                dst: Reg(4),
                src: Reg(0)
            }
        ));
        assert_eq!(changed_pc, pc);
        let changed = call(&mut vm, 49);
        let changed_limit = call(&mut vm, 17);
        Arc::make_mut(&mut vm.state.module).bytecode[site] = Opcode::LoadI.to_byte();
        let restored = call(&mut vm, 49);
        assert_eq!(vm.state.heap.stats().elided_allocs, elided);
        for (data, count, word) in [
            (original, 49, 0),
            (changed, 49, 49),
            (changed_limit, 17, 17),
            (restored, 49, 0),
        ] {
            let buffer = vm.state.heap.get_object(data).expect("exported backing");
            let bytes = &buffer.data_slice()[..count * size_of::<Value>()];
            for slot in bytes.chunks_exact(size_of::<Value>()) {
                assert_eq!(slot, Value::from_i64(word).to_bits().to_ne_bytes());
            }
        }
    }
}

#[test]
fn a_nested_host_entry_cannot_publish_the_outer_frames_warm_fill() {
    for mut vm in module_machines(body(73)).into_iter().skip(1) {
        let old = warm(&mut vm);
        let start = vm.state.global_instruction_count;
        vm.state.config.max_instructions = start;
        let limit = Value::from_i64(49);
        assert!(matches!(
            vm.execute_function_with_args(ID, &[limit]),
            Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == start + 1
        ));
        assert_eq!(vm.state.call_stack.depth(), 1);
        assert_eq!(vm.state.pc(), 0);
        vm.state.config.max_instructions = 0;
        vm.state.global_instruction_count = start;
        let before = vm.state.heap.stats().elided_allocs;
        let inner = call(&mut vm, 17);
        assert_eq!(vm.state.call_stack.depth(), 1);
        assert_eq!(vm.state.pc(), 0);
        assert_eq!(vm.state.heap.stats().elided_allocs, before);

        // The host receives the inner result. The stopped frame keeps its own bound.
        assert_eq!(vm.state.get_reg(Reg(0)), limit);
        let result = dispatch_loop_table(&mut vm.state).unwrap();
        let outer = result.try_as_i64().unwrap() as *mut u8;
        assert_eq!(vm.state.call_stack.depth(), 0);
        assert_eq!(vm.state.heap.stats().elided_allocs - before, 2);
        assert_ne!(outer, old);
        assert_contents(&vm, old, 64, 49);
        assert_contents(&vm, inner, 32, 17);
        assert_contents(&vm, outer, 64, 49);
    }
}

#[test]
fn a_warm_limit_may_be_negative_indirect_or_expired() {
    for mut vm in module_machines(body(73)).into_iter().skip(1) {
        let first = warm(&mut vm);
        let empty = call(&mut vm, -1);
        assert_contents(&vm, empty, 16, 0);
        vm.state.config.cbgr_enabled = true;
        let frame = |vm: &mut Interpreter| {
            vm.state.call_stack.push_frame(ID, 6, 0, Reg(0)).unwrap();
            let slot = vm.state.registers.push_frame(6) + 5;
            vm.state.set_reg(Reg(5), Value::from_i64(59));
            (slot, vm.state.registers.get_generation(slot))
        };
        let (slot, generation) = frame(&mut vm);
        let alias = Value::cbgr_regref(slot, generation, false);
        vm.state.set_reg(Reg(0), alias);
        let before = vm.state.global_instruction_count;
        let raw = dispatch_loop_table(&mut vm.state).unwrap();
        // The bound is 59 at the first comparison and 73 thereafter.
        assert_eq!(vm.state.global_instruction_count - before, 8 + 6 * 73);
        let indirect = raw.try_as_i64().unwrap() as *mut u8;
        let (reused, current) = frame(&mut vm);
        assert_eq!(slot, reused);
        assert_ne!(current, generation);
        vm.state.set_reg(Reg(0), alias);
        let err = dispatch_loop_table(&mut vm.state).unwrap_err();
        assert!(matches!(err, InterpreterError::CbgrPanic { failure,.. }
             if failure.kind == CbgrViolationKind::GenerationMismatch
             && failure.target == CbgrTarget::Register(slot)
             && failure.expected == Some(u64::from(generation))
             && failure.actual == Some(u64::from(current))));
        assert_contents(&vm, observe_backing(&vm, 0), 16, 0);
        assert_contents(&vm, indirect, 128, 73);
        assert_contents(&vm, first, 64, 49);
        assert_eq!(vm.state.heap.stats().elided_allocs, 2);
    }
}

#[test]
fn a_warm_seed_yields_the_first_header_to_a_new_osr_lookup() {
    let mut vm = InterpreterImage::from_linked(body(73).into())
        .unwrap()
        .instantiate(InterpreterConfig {
            jit_policy: JitPolicy::AllowNative,
            ..Default::default()
        })
        .unwrap();
    assert!(vm.state.baseline_jit().is_some());
    let first = warm(&mut vm);
    for (policy, fuel, skips) in [
        (JitPolicy::AllowNative, 0, 1),
        (JitPolicy::Disabled, 0, 2),
        (JitPolicy::AllowNative, 10_000, 1),
        (JitPolicy::Disabled, 0, 2),
    ] {
        vm.state.config.jit_policy = policy;
        vm.state.config.max_instructions = fuel;
        let before = vm.state.heap.stats().elided_allocs;
        let data = call(&mut vm, 49);
        assert_contents(&vm, data, 64, 49);
        assert_contents(&vm, first, 64, 49);
        // After changing metering the JIT must reconsider the loop.
        // Dispatching its first push preserves the original reservation.
        assert_eq!(vm.state.heap.stats().elided_allocs - before, skips);
    }
}

#[test]
fn a_full_width_seed_rechecks_the_first_and_last_literal_after_each_call() {
    use verum_vbc::module::Constant;

    let mut m = VbcModule::new("loadk".into());
    let first = m.add_constant(Constant::Int(72)).0;
    let last = m.add_constant(Constant::Int(73)).0;
    let mut code = repeat_ops(49, 0);
    // Twenty-one loads, Mov, counter initialization, comparison. The
    // twenty-fourth instruction is the final slot inspected by schedule.
    code[2] = I::LoadK {
        dst: Reg(4),
        const_id: last,
    };
    for _ in 0..20 {
        code.insert(
            2,
            I::LoadK {
                dst: Reg(4),
                const_id: first,
            },
        );
    }
    let mut f = FunctionDescriptor::new(m.intern_string("fill"));
    f.id = ID;
    f.register_count = 6;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.constant_pool_count = m.constants.len() as u32;
    for mut vm in module_machines(m).into_iter().skip(1) {
        vm.state.config.timeout_ms = 0;
        vm.state.config.max_instructions = 0;
        for changed in [None, Some(last), None, Some(first), None] {
            vm.state.literal_cache.clear();
            if let Some(id) = changed {
                vm.state.literal_cache.resize(id as usize + 1, None);
                vm.state.literal_cache[id as usize] = Some(Value::from_i64(74));
            }
            let before = vm.state.heap.stats().elided_allocs;
            let ptr = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
            let buffer = vm.state.heap.get_object(ptr).unwrap();
            let word = if changed == Some(last) { 74 } else { 73 };
            for slot in
                buffer.data_slice()[..49 * size_of::<Value>()].chunks_exact(size_of::<Value>())
            {
                assert_eq!(slot, Value::from_i64(word).to_bits().to_ne_bytes());
            }
            assert_eq!(
                vm.state.heap.stats().elided_allocs - before,
                if changed.is_some() { 0 } else { 2 }
            );
        }
    }
}

#[cfg(feature = "dispatch_samples")]
#[test]
fn a_counted_seed_reaches_the_loop_exit_from_the_constructor() {
    use verum_vbc::interpreter::samples;

    for mut vm in module_machines(body(73)).into_iter().skip(1) {
        vm.state.config.jit_policy = JitPolicy::Disabled;
        vm.state.config.timeout_ms = 0;
        vm.state.config.max_instructions = 0;
        for n in [7, 16, 0, 49, 7] {
            let before = vm.state.heap.stats().elided_allocs;
            let (data, report) = samples::observe(1, 1, || call(&mut vm, n)).unwrap();
            if n == 49 {
                assert_contents(&vm, data, 64, 49);
                assert_eq!(vm.state.heap.stats().elided_allocs - before, 2);
            } else {
                assert_eq!(vm.state.heap.stats().elided_allocs, before);
                assert_eq!(
                    vm.state.heap.get_object(data).unwrap().type_id(),
                    TypeId::LIST
                );
                assert_contents(&vm, data, 16, n as usize);
            }
            if n > 0 {
                // One constructor including the exit edge, then GetF and Ret.
                let report = serde_json::to_value(report).unwrap();
                assert!(report["physical_steps"].as_u64().unwrap() <= 3);
            }
        }
    }
}

#[test]
fn a_warm_fill_preserves_copied_versions_and_slot_generations_at_the_last_push() {
    let mut ops = repeat_ops(49, 0);
    // R3 supplies R2 before becoming the counter. The clone replaces
    // the comparison in R4. Neither earlier value may leak at the push.
    ops[2] = I::LoadF {
        dst: Reg(3),
        value: -0.0,
    };
    ops[3] = I::Mov {
        dst: Reg(2),
        src: Reg(3),
    };
    ops[7] = I::CloneTyped {
        dst: Reg(4),
        src: Reg(2),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
    };
    // Push 49 is paid at 297. Inc, Jmp, final comparison and exit cost
    // one step apiece. Repeat with only the u64 counter limiting progress.
    for (fuel, capacity_hint, overflow) in
        (295u64..=301).flat_map(|n| [(n, 0, false), (n, 49, false), (n, 0, true)])
    {
        ops[1] = I::NewList {
            dst: ARRAY,
            capacity_hint,
        };
        let [_, mut fast, mut stepped] = machines(&ops, TypeId::INT);
        let stop = |vm: &mut Interpreter, counted| {
            vm.state.config.jit_policy = JitPolicy::Disabled;
            vm.state.config.count_instructions = counted;
            vm.state.config.timeout_ms = 0;
            vm.state.config.max_instructions = 0;
            vm.execute_function(ID).unwrap();
            let before = vm.state.heap.stats().elided_allocs;
            let stop_count = if overflow {
                vm.state.global_instruction_count = u64::MAX - fuel;
                u64::MAX
            } else {
                vm.state.config.max_instructions = vm.state.global_instruction_count + fuel;
                vm.state.config.max_instructions + 1
            };
            assert!(matches!(
                vm.execute_function(ID),
                Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == stop_count
            ));
            assert_eq!(vm.state.global_instruction_count, stop_count);
            assert_eq!(
                vm.state.heap.stats().elided_allocs - before,
                if !counted && fuel >= 297 && capacity_hint == 0 {
                    2
                } else {
                    0
                }
            );
            let len = if fuel >= 297 { 49 } else { 48 };
            let data = observe_backing(vm, len);
            let buffer = vm.state.heap.get_object(data).unwrap();
            let neg = Value::from_f64(-0.0).to_bits();
            assert!(
                buffer.data_slice()[..len as usize * size_of::<Value>()]
                    .chunks_exact(8)
                    .all(|word| word == neg.to_ne_bytes())
            );
            let s = &vm.state;
            assert_eq!(s.get_reg(Reg(2)).to_bits(), neg);
            let counter = if fuel >= 298 { 49 } else { 48 };
            assert_eq!(s.get_reg(Reg(3)).try_as_i64(), Some(counter));
            let result = match fuel {
                295 => Value::from_bool(true).to_bits(),
                296..=299 => neg,
                _ => Value::from_bool(false).to_bits(),
            };
            assert_eq!(s.get_reg(Reg(4)).to_bits(), result);
            (
                s.pc(),
                [2, 3, 4].map(|r| s.registers.get_generation_epoch(r)),
            )
        };
        assert_eq!(stop(&mut fast, false), stop(&mut stepped, true));
    }
}

#[test]
fn an_interrupted_reserved_fill_exposes_only_the_paid_prefix() {
    // First push at step 8, seventh at 44. A failed CloneTyped precedes both.
    for (fuel, work, steps, length) in [(43, 1, 44, 6), (44, 1, 45, 7), (0, 0, 7, 0)] {
        for mut vm in module_machines(body(73)).into_iter().skip(1) {
            let old = warm(&mut vm);
            vm.state.global_instruction_count = 0;
            vm.state.config.max_instructions = fuel;
            vm.state.config.typed_copy_limits.max_work = work;
            let error = vm
                .execute_function_with_args(ID, &[Value::from_i64(7)])
                .unwrap_err();
            if work == 0 {
                assert!(matches!(error, InterpreterError::InvalidOperand { .. }));
            } else {
                assert!(
                    matches!(error, InterpreterError::InstructionLimitExceeded { count, .. } if count == steps)
                );
            }
            assert_eq!(vm.state.global_instruction_count, steps);
            let data = observe_backing(&vm, length);
            assert_contents(&vm, data, 16, length as usize);
            let buffer = vm.state.heap.get_object(data).unwrap();
            assert_eq!(buffer.type_id(), TypeId::LIST);
            assert!(
                buffer.data_slice()[length as usize * size_of::<Value>()..]
                    .iter()
                    .all(|b| *b == 0)
            );
            assert_contents(&vm, old, 64, 49);
            assert_eq!(vm.state.heap.stats().elided_allocs, 2);
        }
    }
}

#[test]
fn filling_in_place_preserves_only_proven_return_tickets() {
    for (case, frees) in [(ReturnedArray::Plain, 6), (ReturnedArray::CallerAlias, 0)] {
        let mut m = returned_module(case, &[], &[]);
        let producer = FunctionId(1);
        let offset = m.get_function(producer).unwrap().bytecode_offset as usize;
        m.bytecode.truncate(offset);
        let mut ops = repeat_ops(2, 0);
        ops.truncate(ops.len() - 2);
        ops.extend([
            I::Mov {
                dst: Reg(3),
                src: ARRAY,
            },
            I::Ret { value: Reg(3) },
        ]);
        encode_instructions_with_fixup(&ops, &mut m.bytecode);
        let len = m.bytecode.len() - offset;
        m.get_function_mut(producer).unwrap().bytecode_length = len as u32;
        for mut vm in module_machines(m).into_iter().skip(1) {
            vm.state.config.jit_policy = JitPolicy::Disabled;
            vm.state.config.timeout_ms = 0;
            vm.state.config.max_instructions = 0;
            for _ in 0..2 {
                let before = vm.state.heap.stats().clone();
                assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(73));
                let after = vm.state.heap.stats();
                assert_eq!(after.total_allocs - before.total_allocs, 6);
                assert_eq!(after.total_frees - before.total_frees, frees);
                assert_eq!(after.elided_allocs, before.elided_allocs);
            }
        }
    }
}

#[test]
fn equal_seed_pcs_follow_function_identity_across_sorted_insertions_and_overflow() {
    use verum_vbc::module::Constant;

    // All sites start with the same NewList r1, hint 0. Only the function
    // distinguishes them at the PC after the constructor. Build one image.
    const HIGH: u32 = 129;
    let mut module = VbcModule::new("many_seed_sites".into());
    let literal = |id: u32| 700 + i64::from(id);
    for id in 0..=HIGH {
        let const_id = module.add_constant(Constant::Int(literal(id))).0;
        assert_eq!(const_id, id);
        let load = I::LoadK { dst: Reg(4), const_id };
        let added = append_fill(&mut module, &format!("fill_{id}"), load);
        assert_eq!(added, FunctionId(id));
    }
    module.header.function_table_count = HIGH + 1;
    module.header.constant_pool_count = HIGH + 1;
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);

    for mut vm in module_machines(module).into_iter().skip(1) {
        vm.state.config.jit_policy = JitPolicy::Disabled;
        vm.state.config.max_instructions = 0;
        vm.state.config.timeout_ms = 0;
        vm.state.config.cbgr_enabled = true;
        let mut exports = List::new();
        let mut previous = None;
        // Inserting 0 shifts HIGH. Every following insertion is between
        // them. After 128 distinct visits, sites 2 and 1 are cold misses.
        let warm = [(HIGH, 49, None), (0, 7, None), (HIGH, 3, None), (0, 17, None)];
        let pressure = (1..HIGH).rev().map(|id| (id, 2, None));
        let revisit = [
            (2, 49, None),
            (1, 17, None),
            (0, 33, Some(HIGH)),
            (HIGH, 9, Some(HIGH)),
            (1, 5, Some(1)),
            (HIGH, 65, None),
            (0, 11, None),
            (2, 7, None),
        ];
        for (id, n, changed) in warm.into_iter().chain(pressure).chain(revisit) {
            // A live override of this very literal forces ordinary dispatch.
            // Overriding a sibling must leave the current plan usable.
            vm.state.literal_cache.clear();
            if let Some(index) = changed {
                vm.state.literal_cache.resize(index as usize + 1, None);
                vm.state.literal_cache[index as usize] = Some(Value::from_i64(-91));
            }
            let word = if changed == Some(id) { -91 } else { literal(id) };
            let before = vm.state.heap.stats().clone();
            let live = vm.state.heap.object_count();
            let steps = vm.state.global_instruction_count;
            let result = vm
                .execute_function_with_args(FunctionId(id), &[Value::from_i64(n)])
                .unwrap();
            let data = result.try_as_i64().unwrap() as *mut u8;
            let capacity = (n as usize).max(16).next_power_of_two();
            let growth = u64::from((capacity / 16).trailing_zeros());
            let after = vm.state.heap.stats();
            assert_eq!(vm.state.global_instruction_count - steps, 8 + 6 * n as u64);
            assert_eq!(vm.state.heap.object_count() - live, 2);
            assert_eq!(after.total_allocs - before.total_allocs, growth + 2);
            assert_eq!(after.total_frees - before.total_frees, growth);
            assert_eq!(after.elided_allocs - before.elided_allocs, growth);
            let buffer = vm.state.heap.get_object(data).unwrap();
            let generation = buffer.generation();
            if let Some(last) = previous {
                assert_eq!(generation, last + 2 + growth as u32);
            }
            previous = Some(generation);
            exports.push((data, generation, buffer.epoch(), n as usize, capacity, word));
        }

        // Every earlier observation remains valid after cold insertions,
        // fallback, and repeated warm hits on a single VM.
        for (data, generation, epoch, n, capacity, word) in exports {
            let buffer = vm.state.heap.get_object(data).unwrap();
            vm.state.heap.validate_reference(&buffer, generation, epoch).unwrap();
            assert_eq!(buffer.size() as usize, capacity * size_of::<Value>());
            let expected = Value::from_i64(word).to_bits().to_ne_bytes();
            for (i, slot) in buffer.data_slice().chunks_exact(size_of::<Value>()).enumerate() {
                assert_eq!(slot, if i < n { expected } else { [0; 8] });
            }
        }
    }
}
