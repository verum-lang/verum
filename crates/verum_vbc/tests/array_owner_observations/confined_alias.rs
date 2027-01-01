//! The same Call can replace its result twice while a local still reads
//! the first pair. A returned or published alias outlives the caller.
use super::*;
use verum_vbc::{instruction::BinaryIntOp, jit::JitPolicy};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Use {
    Read,
    Replace,
    Capture,
    Return,
    Store,
}

const SAVED: Reg = Reg(10);
const BOXED: Reg = Reg(14);
const CAPTURED: Reg = Reg(14);

// Keep the loop and the conditional copy visible as one instruction per line.
#[rustfmt::skip]
fn variants(usage: Use) -> [Interpreter; 3] {
    let mut m = VbcModule::new("confined_alias".into());
    let mut caller = FunctionDescriptor::new(m.intern_string("select_pair"));
    caller.id = ID;
    caller.register_count = 15;
    let argument = if usage == Use::Replace { "turns" } else { "selected" };
    for name in ["x", argument] {
        caller.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
    }
    let mut ops = List::from_iter([
        I::LoadI { dst: Reg(11), value: -99 },
        I::LoadUnit { dst: SAVED },
        I::LoadI { dst: Reg(13), value: 0 },
        I::LoadI { dst: Reg(2), value: 1 },
        I::LoadI { dst: Reg(7), value: 0 },
        if usage == Use::Replace { I::Mov { dst: Reg(8), src: Reg(1) } }
        else { I::LoadI { dst: Reg(8), value: 3 } },
        I::LoadI { dst: Reg(12), value: 0 },
    ]);
    if usage == Use::Capture {
        ops.push(I::LoadUnit { dst: CAPTURED });
    }
    if usage == Use::Store {
        ops.push(I::NewList { dst: BOXED, capacity_hint: 1 });
    }
    // r0 = x + turn, r12 = turn. Replace saves a new pair on every trip.
    let head = ops.len();
    ops.extend([
        I::Call { dst: Reg(3), func_id: 1, args: RegRange::new(Reg(0), 1) },
        I::Mov { dst: Reg(4), src: Reg(3) },
        I::GetE { dst: Reg(5), arr: Reg(4), idx: Reg(13) },
        I::GetE { dst: Reg(6), arr: Reg(4), idx: Reg(2) },
    ]);
    if usage == Use::Capture {
        // SAVED is overwritten every turn, including after the capture.
        ops.extend([
            I::Mov { dst: SAVED, src: Reg(4) },
            I::GetE { dst: Reg(11), arr: SAVED, idx: Reg(13) },
        ]);
    }
    if usage != Use::Replace {
        ops.extend([
            I::CmpI { op: CompareOp::Eq, dst: Reg(9), a: Reg(12), b: Reg(1) },
            I::JmpNot { cond: Reg(9), offset: if usage == Use::Store { 4 } else { 2 } },
        ]);
    }
    ops.push(if usage == Use::Capture {
        I::Mov { dst: CAPTURED, src: SAVED }
    } else {
        I::Mov { dst: SAVED, src: Reg(4) }
    });
    if usage == Use::Store {
        // The list is now the only witness to the escape beyond the drop.
        ops.extend([
            I::ListPush { list: BOXED, val: SAVED },
            I::LoadUnit { dst: SAVED },
        ]);
    }
    ops.extend([
        I::DropTyped { src: Reg(4), type_ref: array_type() },
        I::BinaryI { op: BinaryIntOp::Sub, dst: Reg(5), a: Reg(5), b: Reg(6) },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(7), a: Reg(7), b: Reg(5) },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(0), src: Reg(0) },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(12), src: Reg(12) },
        I::CmpI { op: CompareOp::Lt, dst: Reg(9), a: Reg(12), b: Reg(8) },
    ]);
    let offset = head as i32 - ops.len() as i32;
    ops.push(I::JmpIf { cond: Reg(9), offset });
    caller.return_type = match usage {
        Use::Read | Use::Replace => {
            ops.extend([
                I::GetE { dst: Reg(11), arr: SAVED, idx: Reg(13) },
                I::BinaryI { op: BinaryIntOp::Add, dst: Reg(7), a: Reg(7), b: Reg(11) },
                I::Ret { value: Reg(7) },
            ]);
            TypeRef::Concrete(TypeId::INT)
        }
        Use::Return | Use::Capture => {
            let value = if usage == Use::Capture { CAPTURED } else { SAVED };
            ops.push(I::Ret { value });
            array_type()
        }
        Use::Store => {
            ops.push(I::Ret { value: BOXED });
            TypeRef::Concrete(TypeId::LIST)
        }
    };
    caller.bytecode_length = encode_instructions_with_fixup(&ops, &mut m.bytecode) as u32;
    assert_eq!(m.add_function(caller), ID);

    let mut make = FunctionDescriptor::new(m.intern_string("make"));
    make.id = FunctionId(1);
    make.params.push(ParamDescriptor {
        name: m.intern_string("x"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    make.register_count = 5;
    make.return_type = array_type();
    make.bytecode_offset = m.bytecode.len() as u32;
    encode_instructions_with_fixup(&[
        I::LoadI { dst: Reg(2), value: 19 },
        I::NewList { dst: Reg(1), capacity_hint: 2 },
        I::ListPush { list: Reg(1), val: Reg(0) },
        I::ListPush { list: Reg(1), val: Reg(2) },
        I::Mov { dst: Reg(3), src: Reg(1) },
        I::Mov { dst: Reg(4), src: Reg(3) },
        I::Ret { value: Reg(4) },
    ], &mut m.bytecode);
    make.bytecode_length = m.bytecode.len() as u32 - make.bytecode_offset;
    assert_eq!(m.add_function(make), FunctionId(1));
    module_machines(m)
}

fn run(vm: &mut Interpreter, x: i64, selected: i64) -> Value {
    vm.execute_function_with_args(ID, &[Value::from_i64(x), Value::from_i64(selected)])
        .unwrap()
}

#[test]
fn a_read_only_alias_keeps_the_selected_pair_until_the_last_read() {
    for (image, mut vm) in variants(Use::Read).into_iter().enumerate() {
        vm.state.config.jit_policy = JitPolicy::Disabled;
        vm.state.config.cbgr_enabled = true;
        vm.state.config.timeout_ms = 0;
        vm.state.config.max_instructions = 0;
        // The first successful call establishes the ordinary call route.
        assert_eq!(run(&mut vm, 5, 0).try_as_i64(), Some(-34));
        for (x, selected) in [(-8, 2), (41, 0), (3, 2), (0, 0)] {
            let live = vm.state.heap.object_count();
            let before = vm.state.heap.stats().clone();
            let result = run(&mut vm, x, selected);
            // Sum (x + turn - 19) for all three turns, then add saved[0].
            assert_eq!(result.try_as_i64(), Some(4 * x + selected - 54));
            if image != 0 {
                let after = vm.state.heap.stats();
                assert_eq!(after.total_allocs - before.total_allocs, 6);
                assert_eq!(
                    after.total_frees - before.total_frees,
                    6,
                    "image {image}, selected {selected}"
                );
                assert_eq!(vm.state.heap.object_count(), live);
            }
        }
    }
}

#[test]
fn returned_and_listed_aliases_remain_live_across_later_calls() {
    for usage in [Use::Return, Use::Store] {
        for mut vm in variants(usage) {
            let mut escaped = List::new();
            for (x, selected) in [(5, 0), (-8, 2), (41, 0), (3, 2)] {
                let result = run(&mut vm, x, selected);
                escaped.push((result, x + selected));
                for &(outer, first) in &escaped {
                    let pair = if usage == Use::Store {
                        let data = backing_of(&vm, outer, 1);
                        assert!(vm.state.heap.get_object(data).is_some());
                        vm.state.list_elements(outer).unwrap()[0]
                    } else {
                        outer
                    };
                    let data = backing_of(&vm, pair, 2);
                    assert!(vm.state.heap.get_object(data).is_some());
                    assert_eq!(
                        vm.state.list_elements(pair).unwrap().as_slice(),
                        &[Value::from_i64(first), Value::from_i64(19)],
                        "{usage:?}"
                    );
                }
            }
        }
    }
}

fn last_pair_sum(x: i64, turns: i64) -> i64 {
    let sum: i64 = (0..turns).map(|i| x + i - 19).sum();
    sum + (x + turns - 1)
}

#[test]
fn overwriting_one_reader_does_not_consume_a_ticket_per_iteration() {
    for (image, mut vm) in variants(Use::Replace).into_iter().enumerate() {
        vm.state.config.jit_policy = JitPolicy::Disabled;
        vm.state.config.cbgr_enabled = true;
        vm.state.config.timeout_ms = 0;
        vm.state.config.max_instructions = 0;
        assert_eq!(run(&mut vm, 5, 17).try_as_i64(), Some(last_pair_sum(5, 17)));
        // Each turn drops the ordinary binding. Only the final reader
        // survives to GetE, even when the call site is reused many times.
        for (x, turns) in [(-8, 17), (41, 33), (3, 19)] {
            let live = vm.state.heap.object_count();
            let before = vm.state.heap.stats().clone();
            let result = run(&mut vm, x, turns);
            assert_eq!(result.try_as_i64(), Some(last_pair_sum(x, turns)));
            if image != 0 {
                let after = vm.state.heap.stats();
                let charges = 2 * turns as u64;
                assert_eq!(after.total_allocs - before.total_allocs, charges);
                assert_eq!(after.total_frees - before.total_frees, charges);
                assert_eq!(vm.state.heap.object_count(), live);
            }
        }
    }
}

#[test]
fn fuel_stop_before_the_last_gete_exposes_the_last_pair() {
    use verum_vbc::bytecode::decode_instruction;

    for mut vm in variants(Use::Replace) {
        vm.state.config.jit_policy = JitPolicy::Disabled;
        vm.state.config.cbgr_enabled = true;
        vm.state.config.timeout_ms = 0;
        vm.state.config.max_instructions = 0;
        run(&mut vm, 5, 17);
        let (x, turns) = (-8, 17);
        // Seven setup instructions. Each iteration executes twelve in
        // the caller (including Call and JmpIf) and seven in make.
        let limit = vm.state.global_instruction_count + 7 + 19 * turns as u64;
        vm.state.config.max_instructions = limit;
        let stop = vm.execute_function_with_args(ID, &[Value::from_i64(x), Value::from_i64(turns)]);
        assert!(
            matches!(stop, Err(InterpreterError::InstructionLimitExceeded { count, limit: cap })
            if (count, cap) == (limit + 1, limit))
        );
        let frame = vm.state.call_stack.current().unwrap();
        assert_eq!(frame.function, ID);
        let caller = vm.state.module.get_function(ID).unwrap();
        let mut pc = (caller.bytecode_offset + frame.pc) as usize;
        assert!(matches!(
            decode_instruction(&vm.state.module.bytecode, &mut pc).unwrap(),
            I::GetE {
                dst: Reg(11),
                arr: SAVED,
                idx: Reg(13)
            }
        ));
        assert_eq!(vm.state.get_reg(Reg(11)).try_as_i64(), Some(-99));
        assert!(vm.state.get_reg(Reg(4)).is_unit());
        let pair = vm.state.get_reg(SAVED);
        let check = |vm: &Interpreter| {
            let data = backing_of(vm, pair, 2);
            assert!(vm.state.heap.get_object(data).is_some());
            assert_eq!(
                vm.state.list_elements(pair).unwrap().as_slice(),
                &[Value::from_i64(x + turns - 1), Value::from_i64(19)]
            );
        };
        check(&vm);
        vm.state.config.max_instructions = 0;
        let value = dispatch_loop_table(&mut vm.state).unwrap();
        assert_eq!(value.try_as_i64(), Some(last_pair_sum(x, turns)));
        // The host observed the owner at the stop. Resuming must not
        // reinstate the revoked permission to retire it.
        check(&vm);
    }
}

#[test]
fn a_second_slot_can_return_the_first_reader_after_two_handoffs() {
    check_handoffs(variants(Use::Capture), |_, pair, _| pair);
}

fn identities(vm: &Interpreter, array: Value, len: i64) -> [(*mut u8, u32, u16); 2] {
    let owner = array.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE);
    let backing = backing_of(vm, array, len);
    [owner, backing].map(|address| {
        let live = vm.state.heap.get_object(address).unwrap();
        (address, live.generation(), live.epoch())
    })
}

fn check_handoffs(machines: [Interpreter; 3], extract: impl Fn(&Interpreter, Value, i64) -> Value) {
    for mut vm in machines {
        vm.state.config.jit_policy = JitPolicy::Disabled;
        vm.state.config.cbgr_enabled = true;
        vm.state.config.timeout_ms = 0;
        vm.state.config.max_instructions = 0;
        let mut escaped = List::new();
        // Capture on turn zero survives a second return into the same
        // output and a third return after the reader itself was replaced.
        for (x, selected) in [(5, 2), (41, 0), (-8, 1), (99, 0)] {
            let result = run(&mut vm, x, selected);
            let pair = extract(&vm, result, x);
            escaped.push((pair, identities(&vm, pair, 2), x + selected));
            for &(old, expected, first) in &escaped {
                assert_eq!(identities(&vm, old, 2), expected);
                assert_eq!(
                    vm.state.list_elements(old).unwrap().as_slice(),
                    &[Value::from_i64(first), Value::from_i64(19)]
                );
            }
        }
    }
}

// Both arms feed one Ret at the same Call site. Only the producer publishes
// the selected pair. The caller replaces its read-only slot on every turn.
#[rustfmt::skip]
fn branched_returns() -> [Interpreter; 3] {
    let mut m = VbcModule::new("branched_return".into());
    let mut define = |id: FunctionId, name: &str, params: usize, result: TypeRef, code: &[I]| {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = id;
        for arg in ["x", "selected", "turn", "outer"].into_iter().take(params) {
            f.params.push(ParamDescriptor {
                name: m.intern_string(arg),
                type_ref: TypeRef::Concrete(if arg == "outer" { TypeId::LIST } else { TypeId::INT }),
                ..Default::default()
            });
        }
        f.register_count = 11;
        f.return_type = result;
        f.bytecode_offset = m.bytecode.len() as u32;
        encode_instructions_with_fixup(code, &mut m.bytecode);
        f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
        assert_eq!(m.add_function(f), id);
    };
    let outer = Reg(3);
    define(ID, "read", 2, TypeRef::Concrete(TypeId::LIST), &[
        I::LoadI { dst: Reg(2), value: 0 },
        I::NewList { dst: outer, capacity_hint: 2 },
        I::LoadI { dst: Reg(7), value: 0 },
        I::LoadI { dst: Reg(8), value: 0 },
        I::LoadI { dst: Reg(9), value: 3 },
        I::Call { dst: Reg(4), func_id: 1, args: RegRange::new(Reg(0), 4) },
        I::Mov { dst: Reg(5), src: Reg(4) },
        I::Mov { dst: SAVED, src: Reg(5) },
        I::DropTyped { src: Reg(5), type_ref: array_type() },
        I::GetE { dst: Reg(6), arr: SAVED, idx: Reg(7) },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(8), a: Reg(8), b: Reg(6) },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(0), src: Reg(0) },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(2), src: Reg(2) },
        I::CmpI { op: CompareOp::Lt, dst: Reg(6), a: Reg(2), b: Reg(9) },
        I::JmpIf { cond: Reg(6), offset: -9 },
        I::ListPush { list: outer, val: Reg(8) },
        I::Ret { value: outer },
    ]);
    define(FunctionId(1), "make", 4, array_type(), &[
        I::LoadI { dst: Reg(5), value: 19 },
        I::LoadI { dst: Reg(7), value: 0 },
        I::NewList { dst: Reg(4), capacity_hint: 2 },
        I::ListPush { list: Reg(4), val: Reg(0) },
        I::ListPush { list: Reg(4), val: Reg(5) },
        I::CmpI { op: CompareOp::Eq, dst: Reg(6), a: Reg(2), b: Reg(1) },
        I::JmpIf { cond: Reg(6), offset: 3 },
        I::Mov { dst: Reg(8), src: Reg(4) },
        I::Jmp { offset: 3 },
        I::ListPush { list: outer, val: Reg(4) },
        I::GetE { dst: Reg(8), arr: outer, idx: Reg(7) },
        I::Ret { value: Reg(8) },
    ]);
    module_machines(m)
}

fn selected_pair(vm: &Interpreter, result: Value, x: i64) -> Value {
    let elements = vm.state.list_elements(result).unwrap();
    assert_eq!(elements.len(), 2);
    assert_eq!(elements[1].try_as_i64(), Some(3 * x + 3));
    elements[0]
}

#[test]
fn a_pair_returned_through_a_container_survives_later_direct_returns() {
    check_handoffs(branched_returns(), selected_pair);
}

#[test]
fn a_published_pair_survives_budget_stops_and_caller_reentry() {
    use verum_vbc::bytecode::decode_instruction;

    let pending = |vm: &Interpreter, id| {
        let frame = vm.state.call_stack.current().unwrap();
        assert_eq!(frame.function, id);
        let f = vm.state.module.get_function(id).unwrap();
        let mut pc = (f.bytecode_offset + frame.pc) as usize;
        decode_instruction(&vm.state.module.bytecode, &mut pc).unwrap()
    };
    for mut vm in branched_returns() {
        vm.state.config.jit_policy = JitPolicy::Disabled;
        vm.state.config.cbgr_enabled = true;
        vm.state.config.timeout_ms = 0;
        vm.state.config.max_instructions = 0;
        run(&mut vm, 5, 2);
        let start = vm.state.global_instruction_count;
        let x = 41;
        // Five setup instructions, three turns of ten caller and ten
        // producer instructions, then ListPush and Ret. Each failed charge
        // advances the counter once and leaves the current PC unpaid.
        let stopped = |err, paid: u64| {
            assert!(
                matches!(err, InterpreterError::InstructionLimitExceeded { count, limit }
                if (count, limit) == (start + paid + 1, start + paid))
            );
        };
        vm.state.config.max_instructions = start + 14;
        let args = [Value::from_i64(x), Value::from_i64(0)];
        stopped(vm.execute_function_with_args(ID, &args).unwrap_err(), 14);
        assert!(matches!(
            pending(&vm, FunctionId(1)),
            I::GetE {
                dst: Reg(8),
                arr: Reg(3),
                idx: Reg(7)
            }
        ));
        let outer = vm.state.get_reg(Reg(3));
        let old = vm.state.get_reg(Reg(4));
        let expected = identities(&vm, old, 2);
        let outer_ids = identities(&vm, outer, 1);
        let slot = vm.state.reg_base() + 4;
        let (generation, epoch) = vm.state.registers.get_generation_epoch(slot);
        let check = |vm: &Interpreter, len| {
            assert_eq!(identities(vm, outer, len), outer_ids);
            assert_eq!(vm.state.list_elements(outer).unwrap()[0], old);
            assert_eq!(identities(vm, old, 2), expected);
            assert_eq!(
                vm.state.list_elements(old).unwrap().as_slice(),
                &[Value::from_i64(x), Value::from_i64(19)]
            );
        };
        check(&vm, 1);

        // The second producer has reused r4 and is returning directly.
        vm.state.config.max_instructions = start + 35 + 1;
        stopped(dispatch_loop_table(&mut vm.state).unwrap_err(), 36);
        assert!(matches!(
            pending(&vm, FunctionId(1)),
            I::Ret { value: Reg(8) }
        ));
        assert_eq!(vm.state.reg_base() + 4, slot);
        assert!(!vm.state.registers.validate_ref(slot, generation, epoch));
        let direct = vm.state.get_reg(Reg(8));
        assert_eq!(direct, vm.state.get_reg(Reg(4)));
        assert_ne!(direct, old);
        let direct_ids = identities(&vm, direct, 2);
        check(&vm, 1);

        // Both ordinary aliases have been replaced. The container alone
        // preserves the original pair in the guest at this point.
        vm.state.config.max_instructions = start + 39 + 2;
        stopped(dispatch_loop_table(&mut vm.state).unwrap_err(), 41);
        assert!(matches!(
            pending(&vm, ID),
            I::GetE {
                dst: Reg(6),
                arr: SAVED,
                idx: Reg(7)
            }
        ));
        assert_eq!(vm.state.get_reg(SAVED), direct);
        assert!(vm.state.get_reg(Reg(5)).is_unit());
        assert_eq!(vm.state.get_reg(Reg(8)).try_as_i64(), Some(x));
        check(&vm, 1);

        vm.state.config.max_instructions = start + 67 + 3;
        let result = dispatch_loop_table(&mut vm.state).unwrap();
        assert_eq!(vm.state.global_instruction_count, start + 70);
        assert_eq!(result, outer);
        check(&vm, 2);
        assert_eq!(selected_pair(&vm, result, x), old);

        vm.state.config.max_instructions = 0;
        let next = run(&mut vm, -8, 1);
        let fresh = selected_pair(&vm, next, -8);
        assert_eq!(
            vm.state.list_elements(fresh).unwrap()[0].try_as_i64(),
            Some(-7)
        );
        check(&vm, 2);
        assert_eq!(identities(&vm, direct, 2), direct_ids);
        assert_eq!(
            vm.state.list_elements(direct).unwrap().as_slice(),
            &[Value::from_i64(x + 1), Value::from_i64(19)]
        );
    }
}
