//! A late fault must replay the two real borrows exactly once, retaining
//! the successful first return and the second child's actual fault PC.
use super::tests::{ARG, LEAF, ROOT, ROW, WRAPPER, module, wire};
use crate::{
    Value,
    instruction::{BinaryIntOp, Instruction as I, Reg, RegRange, UnaryIntOp},
    interpreter::{Interpreter, InterpreterConfig, InterpreterError, InterpreterImage},
    jit::{JitPolicy, host_supports_native_jit},
    types::{Mutability, TypeId},
};

const OTHER: TypeId = TypeId(TypeId::FIRST_USER + 1);

fn machine(bytes: &[u8], jit_policy: JitPolicy) -> Interpreter {
    let mut image = InterpreterImage::decode_cache(bytes).unwrap();
    image.prepare_dispatch();
    image
        .instantiate(InterpreterConfig {
            jit_policy,
            max_instructions: 0,
            timeout_ms: 0,
            count_instructions: false,
            cancel_flag: None,
            ..Default::default()
        })
        .unwrap()
}

fn row(vm: &mut Interpreter, kind: TypeId, value: i64) -> Value {
    let bytes = Value::from_i64(value).to_bits().to_ne_bytes();
    let object = vm
        .state
        .heap
        .alloc_with_init(kind, bytes.len(), |data| {
            data.copy_from_slice(&bytes);
        })
        .unwrap();
    Value::from_ptr(object.as_ptr())
}

fn hits(vm: &Interpreter) -> (u64, u64) {
    let cache = vm.state.baseline_jit().unwrap();
    (
        cache.borrowed_sequence_exits(),
        cache.borrowed_sequence_calls(),
    )
}

fn run(vm: &mut Interpreter, kind: TypeId, field: i64) -> i64 {
    let input = row(vm, kind, field);
    let before = vm.state.stats.cbgr_stats.tier0_refs;
    let actual = vm.execute_function_with_args(ROOT, &[input]).unwrap();
    assert_eq!(vm.state.stats.cbgr_stats.tier0_refs - before, 2);
    assert!(vm.state.call_stack.is_empty());
    actual.try_as_i64().unwrap()
}

fn succeeds(vm: &mut Interpreter, field: i64) {
    assert_eq!(run(vm, ROW, field), 12 / (field - 1));
}

fn fails(vm: &mut Interpreter) {
    let input = row(vm, ROW, 1);
    let before = vm.state.stats.cbgr_stats.tier0_refs;
    assert!(matches!(
        vm.execute_function_with_args(ROOT, &[input]),
        Err(InterpreterError::DivisionByZero)
    ));
    assert_eq!(vm.state.stats.cbgr_stats.tier0_refs - before, 2);
    let stack = &vm.state.call_stack;
    assert_eq!(stack.depth(), 2);
    assert_eq!(stack.current().unwrap().function, WRAPPER);
    let caller = stack.iter().next().unwrap();
    assert_eq!(caller.function, ROOT);
    let regs = &vm.state.registers;
    assert_eq!(regs.get(caller.reg_base, Reg(4)).try_as_i64(), Some(1));
    let loan = regs.get(caller.reg_base, ARG);
    assert!(loan.is_cbgr_regref() && !loan.cbgr_regref_is_mut());
    assert_eq!(loan.cbgr_regref_abs(), caller.reg_base);
    assert_eq!(
        loan.cbgr_regref_generation(),
        regs.get_generation(caller.reg_base)
    );
}

fn image() -> verum_common::List<u8> {
    image_for(&wire())
}

fn division_module(ops: &[I]) -> crate::VbcModule {
    // The first child's nonzero result must already be visible at the
    // fault. The second reader divides by the field minus one.
    let divide = [
        I::Call {
            dst: Reg(1),
            func_id: LEAF.0,
            args: RegRange::new(Reg(0), 1),
        },
        I::UnaryI {
            op: UnaryIntOp::Dec,
            dst: Reg(1),
            src: Reg(1),
        },
        I::LoadI {
            dst: Reg(2),
            value: 12,
        },
        I::BinaryI {
            op: BinaryIntOp::Div,
            dst: Reg(3),
            a: Reg(2),
            b: Reg(1),
        },
        I::Ret { value: Reg(3) },
    ];
    module(ops, Mutability::Immutable, &divide, 4)
}

fn image_for(ops: &[I]) -> verum_common::List<u8> {
    let mut m = division_module(ops);
    let mut other = m.types[0].clone();
    other.id = OTHER;
    other.name = m.intern_string("OtherRow");
    m.types.push(other);
    m.finalize_header();
    crate::serialize::serialize_interpreter_cache(&mut m).unwrap()
}

#[test]
fn warm_second_child_division_fault_does_not_publish_a_group_or_duplicate_loans() {
    if !host_supports_native_jit() {
        return;
    }
    let bytes = image();
    let mut tier0 = machine(&bytes, JitPolicy::Disabled);
    let mut native = machine(&bytes, JitPolicy::AllowNative);
    for value in [3, 4] {
        succeeds(&mut tier0, value);
        succeeds(&mut native, value);
    }
    let before = hits(&native);
    assert!(before.0 > 0);
    assert_eq!(before.1, 2 * before.0);
    fails(&mut tier0);
    fails(&mut native);
    assert_eq!(
        native.state.call_stack.stack_trace(),
        tier0.state.call_stack.stack_trace()
    );
    assert_eq!(hits(&native), before);

    // A VM error leaves live frames. Reset those frames and the heap,
    // then provide a fresh owner to the same image and installed group.
    tier0.state.reset();
    native.state.reset();
    assert_eq!(hits(&native), before);
    succeeds(&mut tier0, 7);
    succeeds(&mut native, 7);
    assert_eq!(hits(&native), (before.0 + 1, before.1 + 2));
}

const DIVIDE: crate::module::FunctionId = crate::module::FunctionId(5);

fn nested_image(ops: &[I], width: u16) -> (verum_common::List<u8>, u32) {
    use crate::{
        bytecode::encode_instructions_with_fixup,
        instruction::CompareOp,
        module::{FunctionDescriptor, FunctionId, ParamDescriptor},
        typed_facts::TypedExecutionFacts,
        types::TypeRef,
    };
    const SIGN: FunctionId = FunctionId(3);
    const ZERO: FunctionId = FunctionId(4);
    let call = |id: FunctionId, dst| I::Call {
        dst: Reg(dst),
        func_id: id.0,
        args: RegRange::new(Reg(1), 1),
    };
    // The first two leaves share their expanded scratch slice. At the
    // third Call the destination still owns the first leaf's Float.
    let wrapper = [
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        call(SIGN, 2),
        call(ZERO, 3),
        call(DIVIDE, 2),
        I::Ret { value: Reg(2) },
    ];
    let call_pc = encode_instructions_with_fixup(&wrapper[..3], &mut Default::default()) as u32;
    let mut m = module(ops, Mutability::Immutable, &wrapper, width);
    let sign = [
        I::LoadI {
            dst: Reg(2),
            value: 0,
        },
        I::CmpI {
            op: CompareOp::Gt,
            dst: Reg(1),
            a: Reg(0),
            b: Reg(2),
        },
        I::JmpNot {
            cond: Reg(1),
            offset: 3,
        },
        I::LoadF {
            dst: Reg(1),
            value: 17.25,
        },
        I::Ret { value: Reg(1) },
        I::LoadF {
            dst: Reg(1),
            value: -37.5,
        },
        I::Ret { value: Reg(1) },
    ];
    let zero = [
        I::LoadI {
            dst: Reg(1),
            value: 0,
        },
        I::CmpI {
            op: CompareOp::Eq,
            dst: Reg(1),
            a: Reg(0),
            b: Reg(1),
        },
        I::Ret { value: Reg(1) },
    ];
    let divide = [
        I::LoadI {
            dst: Reg(1),
            value: 12,
        },
        I::BinaryI {
            op: BinaryIntOp::Div,
            dst: Reg(2),
            a: Reg(1),
            b: Reg(0),
        },
        I::Ret { value: Reg(2) },
    ];
    for (id, name, ty, width, body) in [
        (SIGN, "sign", TypeId::FLOAT, 3, sign.as_slice()),
        (ZERO, "zero", TypeId::BOOL, 2, zero.as_slice()),
        // The out-of-line call must reserve more guest slots than either
        // inline leaf uses. Only the three inline slots widen the wrapper.
        (DIVIDE, "divide", TypeId::INT, 9, divide.as_slice()),
    ] {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = id;
        f.params.push(ParamDescriptor {
            name: m.intern_string("n"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
        f.return_type = TypeRef::Concrete(ty);
        f.register_count = width;
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(body, &mut m.bytecode) as u32;
        assert_eq!(m.add_function(f), id);
    }
    m.finalize_header();
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let bytes = crate::serialize::serialize_interpreter_cache(&mut m).unwrap();
    (bytes, call_pc)
}

#[test]
fn failed_nested_call_keeps_pre_call_float_and_bool_after_inline_slot_reuse() {
    use crate::jit::{JitArrayView, JitSlot, NativeExit, verify::ScalarSlotKind};
    if !host_supports_native_jit() {
        return;
    }
    let (bytes, call_pc) = nested_image(&wire(), 4);
    let mut slow = machine(&bytes, JitPolicy::Disabled);
    let mut native = machine(&bytes, JitPolicy::AllowNative);
    for n in [3, 4, -3] {
        assert_eq!(run(&mut slow, ROW, n), 12 / n);
        assert_eq!(run(&mut native, ROW, n), 12 / n);
    }
    let before = hits(&native);
    assert!(before.0 > 0);
    assert_eq!(before.1, 2 * before.0);

    // Observe the native transfer before Tier 0 can overwrite either slot.
    let cache = native.state.baseline_jit().unwrap();
    let JitSlot::Compiled(entry) = &cache.slots[WRAPPER.0 as usize] else {
        panic!("missing compiled wrapper");
    };
    assert_eq!(entry.register_count(), 4 + 3);
    assert!(matches!(
        cache.slots[DIVIDE.0 as usize],
        JitSlot::Compiled(_)
    ));
    let mut word = Value::from_i64(0).to_bits();
    let view = JitArrayView {
        data: &mut word,
        len: 1,
    };
    let NativeExit::DeoptToTier0 {
        vbc_pc,
        regs,
        remaining_fuel,
    } = entry.execute_with_views(&[0], &[view], 17).unwrap()
    else {
        panic!("nested division must resume at the wrapper Call");
    };
    assert_eq!((vbc_pc, remaining_fuel), (call_pc, 17));
    let kinds = entry.slot_kinds_at_pc(vbc_pc);
    assert_eq!(
        &kinds[1..4],
        &[
            ScalarSlotKind::Int,
            ScalarSlotKind::Float,
            ScalarSlotKind::Bool
        ]
    );
    assert!(kinds[4..].iter().all(|k| !k.is_live_value()));
    assert_eq!(&regs.as_slice()[1..4], &[0, (-37.5f64).to_bits() as i64, 1]);
    assert_eq!(word, Value::from_i64(0).to_bits());

    for vm in [&mut slow, &mut native] {
        let owner = row(vm, ROW, 0);
        assert!(matches!(
            vm.execute_function_with_args(ROOT, &[owner]),
            Err(InterpreterError::DivisionByZero)
        ));
        let stack = &vm.state.call_stack;
        assert_eq!(stack.current().unwrap().function, DIVIDE);
        let caller = stack.iter().find(|f| f.function == WRAPPER).unwrap();
        let value = |reg| vm.state.registers.get(caller.reg_base, Reg(reg));
        assert_eq!(value(1).try_as_i64(), Some(0));
        assert_eq!(value(2).bits(), Value::from_f64(-37.5).bits());
        assert_eq!(value(3).try_as_bool(), Some(true));
    }
    assert_eq!(hits(&native), before);
    assert_eq!(
        native.state.call_stack.stack_trace(),
        slow.state.call_stack.stack_trace()
    );
    native.state.reset();
    assert_eq!(run(&mut native, ROW, 6), 2);
    assert_eq!(hits(&native), (before.0 + 1, before.1 + 2));
}

#[test]
fn a_warm_group_rechecks_policy_and_the_live_record_type_on_every_entry() {
    use JitPolicy::{AllowNative, Disabled};
    if !host_supports_native_jit() {
        return;
    }
    let bytes = image();
    let mut tier0 = machine(&bytes, Disabled);
    let mut native = machine(&bytes, AllowNative);
    for field in [3, 4] {
        succeeds(&mut tier0, field);
        succeeds(&mut native, field);
    }
    assert!(hits(&native).0 > 0);
    // Same physical layout, same operand and same field bytes. First
    // change only policy, then only the allocation's actual type.
    for (policy, kind, commits) in [
        (Disabled, ROW, false),
        (AllowNative, ROW, true),
        (AllowNative, OTHER, false),
        (AllowNative, ROW, true),
    ] {
        let before = hits(&native);
        native.state.config.jit_policy = policy;
        let expected = run(&mut tier0, kind, 5);
        assert_eq!(expected, 3);
        assert_eq!(run(&mut native, kind, 5), expected);
        let delta = u64::from(commits);
        assert_eq!(hits(&native), (before.0 + delta, before.1 + 2 * delta));
    }
}

// The third reader returns x + x/(x-1). At 1 it faults after two
// successful calls. At MAX_SMALL_INT all four readers finish, but the
// third result requires a box, so the group cannot commit its writes.
fn four_readers() -> (verum_common::List<u8>, u32) {
    use super::tests::group;

    let mut ops = verum_common::List::from_iter([I::Nop]);
    let first_ref = crate::bytecode::encode_instruction(&ops[0], &mut Default::default()) as u32;
    ops.extend(group(LEAF, Reg(4)));
    ops.extend(group(LEAF, Reg(5)));
    ops.extend(group(WRAPPER, Reg(6)));
    ops.extend(group(LEAF, Reg(7)));
    ops.push(I::Ret { value: Reg(6) });
    let third = [
        I::Call {
            dst: Reg(1),
            func_id: LEAF.0,
            args: RegRange::new(Reg(0), 1),
        },
        I::UnaryI {
            op: UnaryIntOp::Dec,
            dst: Reg(2),
            src: Reg(1),
        },
        I::BinaryI {
            op: BinaryIntOp::Div,
            dst: Reg(3),
            a: Reg(1),
            b: Reg(2),
        },
        I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(4),
            a: Reg(1),
            b: Reg(3),
        },
        I::Ret { value: Reg(4) },
    ];
    let mut m = module(&ops, Mutability::Immutable, &third, 5);
    (
        crate::serialize::serialize_interpreter_cache(&mut m).unwrap(),
        first_ref,
    )
}

// Observe the normal Ref probe before replay can overwrite a stray store.
// Successful probes on either side rule out an inactive or unlinked site.
fn check_probe<const N: usize>(vm: &mut Interpreter, pc: u32, cases: &[(i64, Option<[i64; N]>)]) {
    let width = vm.state.module.get_function(ROOT).unwrap().register_count;
    vm.state
        .call_stack
        .push_frame(ROOT, width, 0, Reg(0))
        .unwrap();
    vm.state.registers.push_frame(width);
    vm.state
        .call_stack
        .current_mut()
        .unwrap()
        .parameter_convention_checked = true;
    let snapshot = |vm: &Interpreter| {
        let state = &vm.state;
        let registers = verum_common::List::from_iter((0..u32::from(width)).map(|slot| {
            (
                state.registers.get_absolute(slot).to_bits(),
                state.registers.get_generation_epoch(slot),
            )
        }));
        (
            registers,
            state.call_stack.stack_trace(),
            state.global_instruction_count,
            state.stats.cbgr_stats.tier0_refs,
            state.cbgr_deref_source,
            hits(vm),
        )
    };
    for &(x, expected) in cases {
        let input = row(vm, ROW, x);
        vm.state.set_reg(Reg(0), input);
        for r in (4..4 + N as u16).map(Reg).chain([super::tests::TEMP, ARG]) {
            vm.state.set_reg(r, Value::from_i64(-100 - i64::from(r.0)));
        }
        vm.state.call_stack.set_pc(pc);
        let before = snapshot(vm);
        let committed = crate::jit::borrowed_run::execute(&mut vm.state, ROOT, pc).unwrap();
        let Some(values) = expected else {
            assert!(!committed);
            assert_eq!(snapshot(vm), before);
            continue;
        };
        assert!(committed);
        let (exits, calls) = before.5;
        assert_eq!(hits(vm), (exits + 1, calls + N as u64));
        assert_eq!(vm.state.stats.cbgr_stats.tier0_refs - before.3, N as u64);
        for (i, value) in values.into_iter().enumerate() {
            let actual = vm.state.get_reg(Reg(4 + i as u16));
            assert_eq!(actual.try_as_i64(), Some(value), "reader {i}, x={x}");
        }
    }
    let frame = vm.state.call_stack.pop_frame().unwrap();
    vm.state.registers.pop_frame(frame.reg_base);
}

#[test]
fn inlined_reader_scratch_is_disjoint_from_earlier_group_results() {
    use super::tests::group;
    use crate::{
        interpreter::CallStack,
        jit::{JitSlot, verify::MAX_JIT_REGISTERS},
    };
    if !host_supports_native_jit() {
        return;
    }

    // Three live returns precede the widest reader. Its inline leaves
    // reuse three slots. Only checking the first return would miss overlap
    // because the first scratch argument is also x. End with a narrower
    // reader to catch using the final child's width instead of the maximum.
    let mut ops = verum_common::List::from_iter([I::Nop]);
    let pc = crate::bytecode::encode_instruction(&ops[0], &mut Default::default()) as u32;
    for (i, id) in [LEAF, LEAF, LEAF, WRAPPER, LEAF].into_iter().enumerate() {
        ops.extend(group(id, Reg(4 + i as u16)));
    }
    ops.push(I::Ret { value: Reg(7) });

    for width in [4, MAX_JIT_REGISTERS - 3] {
        let (bytes, _) = nested_image(&ops, width);
        let mut slow = machine(&bytes, JitPolicy::Disabled);
        let mut native = machine(&bytes, JitPolicy::AllowNative);
        for x in [3, 4, -3] {
            for vm in [&mut slow, &mut native] {
                let input = row(vm, ROW, x);
                let before = vm.state.stats.cbgr_stats.tier0_refs;
                let value = vm.execute_function_with_args(ROOT, &[input]).unwrap();
                assert_eq!(value.try_as_i64(), Some(12 / x));
                assert_eq!(vm.state.stats.cbgr_stats.tier0_refs - before, 5);
                assert!(vm.state.call_stack.is_empty());
            }
        }
        let cache = native.state.baseline_jit().unwrap();
        let JitSlot::Compiled(entry) = &cache.slots[WRAPPER.0 as usize] else {
            panic!("missing compiled wrapper");
        };
        assert_eq!(entry.frame_reg_count, width);
        assert_eq!(entry.register_count(), width + 3);
        assert_eq!((entry.nested_frames, entry.nested_registers), (1, 9));
        // Inspect the sealed layout too. A backend may keep an entire
        // inline leaf in CPU registers without spilling any scratch word.
        let group = cache.borrowed_group(ROOT, pc).unwrap();
        let guest = usize::from(width);
        assert_eq!(group.test_frame_bounds(), (guest + 3, guest + 9, 2));

        // The nested child still needs guest frame admission. Denial and
        // an actual division fault must leave every slot untouched.
        native.state.call_stack = CallStack::with_max_depth(2);
        check_probe::<5>(&mut native, pc, &[(3, None)]);
        native.state.call_stack = CallStack::with_max_depth(3);
        check_probe(
            &mut native,
            pc,
            &[
                (3, Some([3, 3, 3, 4, 3])),
                (0, None),
                (-4, Some([-4, -4, -4, -3, -4])),
            ],
        );
    }
}

#[test]
fn third_reader_fault_and_wide_return_leave_the_entire_probe_uncommitted() {
    use crate::value::MAX_SMALL_INT;
    if !host_supports_native_jit() {
        return;
    }
    let (bytes, pc) = four_readers();
    let mut tier0 = machine(&bytes, JitPolicy::Disabled);
    let mut native = machine(&bytes, JitPolicy::AllowNative);
    for x in [3, 4, 5, MAX_SMALL_INT, 7] {
        let before = hits(&native);
        for vm in [&mut tier0, &mut native] {
            let input = row(vm, ROW, x);
            let refs = vm.state.stats.cbgr_stats.tier0_refs;
            let actual = vm.execute_function_with_args(ROOT, &[input]).unwrap();
            assert_eq!(actual.try_as_i64(), Some(x + 1));
            assert_eq!(vm.state.stats.cbgr_stats.tier0_refs - refs, 4);
            assert!(vm.state.call_stack.is_empty());
        }
        if x == MAX_SMALL_INT {
            assert_eq!(hits(&native), before);
        } else if x == 5 || x == 7 {
            assert_eq!(hits(&native), (before.0 + 1, before.1 + 4));
        }
    }
    check_probe(
        &mut native,
        pc,
        &[
            (3, Some([3, 3, 4, 3])),
            (1, None),
            (MAX_SMALL_INT, None),
            (5, Some([5, 5, 6, 5])),
        ],
    );
    let before = hits(&native);
    for vm in [&mut tier0, &mut native] {
        let input = row(vm, ROW, 1);
        let refs = vm.state.stats.cbgr_stats.tier0_refs;
        assert!(matches!(
            vm.execute_function_with_args(ROOT, &[input]),
            Err(InterpreterError::DivisionByZero)
        ));
        assert_eq!(vm.state.stats.cbgr_stats.tier0_refs - refs, 3);
        let stack = &vm.state.call_stack;
        assert_eq!(stack.depth(), 2);
        assert_eq!(stack.current().unwrap().function, WRAPPER);
        let caller = stack.parent().unwrap();
        assert_eq!(caller.function, ROOT);
        let get = |reg| vm.state.registers.get(caller.reg_base, reg);
        assert_eq!(get(Reg(0)).to_bits(), input.to_bits());
        assert_eq!(get(Reg(4)).try_as_i64(), Some(1));
        assert_eq!(get(Reg(5)).try_as_i64(), Some(1));
        assert!(get(Reg(6)).is_unit() && get(Reg(7)).is_unit());
        let loan = get(ARG);
        assert!(loan.is_cbgr_regref() && !loan.cbgr_regref_is_mut());
        assert_eq!(get(super::tests::TEMP).to_bits(), loan.to_bits());
        assert_eq!(loan.cbgr_regref_abs(), caller.reg_base);
        assert_eq!(
            loan.cbgr_regref_generation(),
            vm.state.registers.get_generation(caller.reg_base)
        );
    }
    assert_eq!(
        native.state.call_stack.stack_trace(),
        tier0.state.call_stack.stack_trace()
    );
    assert_eq!(hits(&native), before);
}

#[test]
fn warm_group_tail_and_singleton_stop_before_the_gap_and_roll_back() {
    use super::tests::{TEMP, group};
    use crate::{
        jit::{NATIVE_FUEL, borrowed_run::execute},
        value::MAX_SMALL_INT,
    };
    if !host_supports_native_jit() {
        return;
    }
    // Three consecutive reads, a real instruction outside the sequence, then
    // one more read of the same root. The last reader on either side can
    // finish natively but need a boxed result at materialization time.
    let mut ops = verum_common::List::from_iter([I::Nop]);
    ops.extend(group(LEAF, Reg(4)));
    ops.extend(group(LEAF, Reg(5)));
    ops.extend(group(WRAPPER, Reg(6)));
    ops.push(I::Nop);
    ops.extend(group(WRAPPER, Reg(7)));
    ops.push(I::Ret { value: Reg(7) });
    let inc = [
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(1),
            src: Reg(1),
        },
        I::Ret { value: Reg(1) },
    ];
    let mut m = module(&ops, Mutability::Immutable, &inc, 2);
    let mut vm = machine(
        &crate::serialize::serialize_interpreter_cache(&mut m).unwrap(),
        JitPolicy::AllowNative,
    );
    let good = row(&mut vm, ROW, 5);
    for _ in 0..2 {
        assert_eq!(
            vm.execute_function_with_args(ROOT, &[good])
                .unwrap()
                .try_as_i64(),
            Some(6)
        );
    }
    assert_eq!(hits(&vm), (1, 3));
    let wide = row(&mut vm, ROW, MAX_SMALL_INT);
    let wrong = vm
        .state
        .heap
        .alloc_with_init(ROW, 16, |data| data.fill(0))
        .unwrap();
    let wrong = Value::from_ptr(wrong.as_ptr());
    let width = vm.state.module.get_function(ROOT).unwrap().register_count;
    vm.state
        .call_stack
        .push_frame(ROOT, width, 0, Reg(0))
        .unwrap();
    vm.state.registers.push_frame(width);
    vm.state
        .call_stack
        .current_mut()
        .unwrap()
        .parameter_convention_checked = true;
    let at = |n: usize| {
        ops.as_slice()[..n]
            .iter()
            .map(|op| crate::bytecode::encode_instruction(op, &mut Default::default()) as u32)
            .sum::<u32>()
    };
    let exits = |vm: &Interpreter| vm.state.baseline_jit().unwrap().live_frame_exits();
    let snapshot = |vm: &Interpreter| {
        let s = &vm.state;
        let regs = verum_common::List::from_iter((0..u32::from(width)).map(|i| {
            (
                s.registers.get_absolute(i).to_bits(),
                s.registers.get_generation_epoch(i),
            )
        }));
        (
            regs,
            s.pc(),
            s.global_instruction_count,
            s.stats.cbgr_stats.tier0_refs,
            s.cbgr_deref_source,
            exits(vm),
            hits(vm),
        )
    };
    // A suffix may be entered directly even when a cold or declined head
    // is normally dispatched. Warm the tail before probing the head again.
    let exact = u64::MAX - NATIVE_FUEL;
    for (first, stop, count) in [(9, 13, 1u64), (1, 13, 3), (14, 18, 1)] {
        let pc = at(first);
        let rest = 4 * count - 1; // first Ref is already charged
        for (input, charged, limit, accept) in [
            (good, 10, 0, true),
            (good, 10, 11, false),
            (good, exact - rest, 0, false),
            (wrong, 10, 0, false),
            (wide, 10, 0, false),
            (good, exact - rest - 1, 0, true),
        ] {
            vm.state.set_pc(pc);
            vm.state.config.max_instructions = limit;
            vm.state.global_instruction_count = charged;
            vm.state.set_reg(Reg(0), input);
            for reg in [Reg(4), Reg(5), Reg(6), Reg(7), TEMP, ARG] {
                vm.state.set_reg(reg, Value::unit());
            }
            let before = snapshot(&vm);
            #[cfg(feature = "dispatch_samples")]
            let physical = vm.state.baseline_jit().unwrap().native_window_returns();
            assert_eq!(
                execute(&mut vm.state, ROOT, pc).unwrap(),
                accept,
                "pc={pc}, charged={charged}, limit={limit}"
            );
            #[cfg(feature = "dispatch_samples")]
            {
                // A wide return fails publication *after* the native call.
                // All other denials here occur during admission.
                let delta = u64::from(accept || input.bits() == wide.bits());
                let after = vm.state.baseline_jit().unwrap().native_window_returns();
                assert_eq!(after.readers - physical.readers, delta);
                assert_eq!(after.total() - physical.total(), delta);
            }
            if !accept {
                assert_eq!(snapshot(&vm), before);
                continue;
            }
            let (_, _, _, refs, _, native, groups) = before;
            assert_eq!(vm.state.pc(), at(stop));
            assert_eq!(vm.state.global_instruction_count, charged + rest);
            assert_eq!(vm.state.stats.cbgr_stats.tier0_refs, refs + count);
            assert_eq!(exits(&vm).returned, native.returned + 1);
            assert_eq!(
                hits(&vm),
                if count == 1 {
                    groups
                } else {
                    (groups.0 + 1, groups.1 + count)
                }
            );
            for r in [Reg(4), Reg(5)] {
                assert_eq!(vm.state.get_reg(r).try_as_i64(), (first == 1).then_some(5));
            }
            assert_eq!(
                vm.state.get_reg(Reg(6)).try_as_i64(),
                (stop == 13).then_some(6)
            );
            assert_eq!(
                vm.state.get_reg(Reg(7)).try_as_i64(),
                (stop == 18).then_some(6)
            );
        }
    }
    let frame = vm.state.call_stack.pop_frame().unwrap();
    vm.state.registers.pop_frame(frame.reg_base);
}

fn writable_increment_image(width: u16) -> (verum_common::List<u8>, u32, u32) {
    use super::tests::TEMP;
    use crate::{
        bytecode::encode_instructions_with_fixup,
        module::{FunctionDescriptor, FunctionId, ParamDescriptor},
        typed_facts::TypedExecutionFacts,
        types::TypeRef,
    };
    const INC: FunctionId = FunctionId(3);
    let root = [
        I::RefMut {
            dst: ARG,
            src: Reg(0),
        },
        I::Call {
            dst: TEMP,
            func_id: WRAPPER.0,
            args: RegRange::new(ARG, 1),
        },
        I::Ret { value: TEMP },
    ];
    let wrapper = [
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        I::Call {
            dst: Reg(2),
            func_id: INC.0,
            args: RegRange::new(Reg(1), 1),
        },
        I::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: Reg(2),
        },
        I::GetF {
            dst: Reg(3),
            obj: Reg(0),
            field_idx: 0,
        },
        I::BinaryI {
            op: BinaryIntOp::Div,
            dst: Reg(2),
            a: Reg(3),
            b: Reg(1),
        },
        I::Ret { value: Reg(2) },
    ];
    let mut m = module(&root, Mutability::Mutable, &wrapper, width);
    let mut inc = FunctionDescriptor::new(m.intern_string("increment"));
    inc.id = INC;
    inc.params.push(ParamDescriptor {
        name: m.intern_string("n"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    inc.return_type = TypeRef::Concrete(TypeId::INT);
    inc.register_count = 2;
    inc.bytecode_offset = m.bytecode.len() as u32;
    inc.bytecode_length = encode_instructions_with_fixup(
        &[
            I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: Reg(1),
                src: Reg(0),
            },
            I::Ret { value: Reg(1) },
        ],
        &mut m.bytecode,
    ) as u32;
    assert_eq!(m.add_function(inc), INC);
    m.finalize_header();
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    let bytes = crate::serialize::serialize_interpreter_cache(&mut m).unwrap();
    let resume = encode_instructions_with_fixup(&root[..2], &mut Default::default()) as u32;
    let div = encode_instructions_with_fixup(&wrapper[..4], &mut Default::default()) as u32;
    (bytes, resume, div)
}

fn writable_field(s: &crate::interpreter::InterpreterState, owner: Value) -> Option<i64> {
    let data = owner
        .as_ptr::<u8>()
        .wrapping_add(crate::interpreter::OBJECT_HEADER_SIZE);
    let object = s.heap.get_object(data).unwrap();
    Value::from_bits(u64::from_ne_bytes(object.data_slice().try_into().unwrap())).try_as_i64()
}

fn probe_writable(
    state: &mut crate::interpreter::InterpreterState,
    owner: Value,
    resume: u32,
) -> (bool, Value) {
    use super::tests::TEMP;
    use crate::jit::try_execute_direct_call;
    let width = state.module.get_function(ROOT).unwrap().register_count;
    let base = state.call_stack.push_frame(ROOT, width, 0, Reg(0)).unwrap();
    assert_eq!(state.registers.push_frame(width), base);
    state
        .call_stack
        .current_mut()
        .unwrap()
        .parameter_convention_checked = true;
    state.call_stack.set_pc(resume);
    state.set_reg(Reg(0), owner);
    let loan = Value::cbgr_regref(base, state.registers.get_generation(base), true);
    state.set_reg(ARG, loan);
    let room = state.registers.frame_room();
    assert_eq!(writable_field(state, owner), Some(0));
    let entered = try_execute_direct_call(
        state,
        base,
        WRAPPER,
        None,
        RegRange::new(ARG, 1),
        TEMP,
        resume,
        room,
    )
    .unwrap();
    (entered, loan)
}

#[test]
fn writable_deopt_after_inline_mutation_keeps_only_the_guest_frame() {
    if !host_supports_native_jit() {
        return;
    }
    const WIDTH: u16 = 4;
    let (bytes, resume, div) = writable_increment_image(WIDTH);
    let mut slow = machine(&bytes, JitPolicy::Disabled);
    let owner = row(&mut slow, ROW, 0);
    assert!(matches!(
        slow.execute_function_with_args(ROOT, &[owner]),
        Err(InterpreterError::DivisionByZero)
    ));
    let expected = slow.state.call_stack.current().unwrap();
    assert_eq!((expected.function, expected.reg_count), (WRAPPER, WIDTH));
    assert_eq!(slow.state.get_reg(Reg(3)).try_as_i64(), Some(1));

    // Stop at the actual direct-call handoff, before dispatch resumes the
    // divide. The borrowed record has already changed from 0 to 1.
    let mut native = machine(&bytes, JitPolicy::AllowNative);
    let owner = row(&mut native, ROW, 0);
    let state = &mut native.state;
    let (entered, loan) = probe_writable(state, owner, resume);
    assert!(entered);
    assert_eq!(writable_field(state, owner), Some(1));
    let cache = state.baseline_jit().unwrap();
    let crate::jit::JitSlot::Compiled(entry) = &cache.slots[WRAPPER.0 as usize] else {
        panic!("expected installed writable wrapper");
    };
    assert_eq!(
        entry.register_count(),
        WIDTH + 2,
        "two private inline registers"
    );
    assert_eq!(cache.live_frame_exits().deoptimized, 1);
    #[cfg(feature = "dispatch_samples")]
    {
        let physical = cache.native_window_returns();
        assert_eq!((physical.direct, physical.total()), (1, 1));
    }
    let frame = state.call_stack.current().unwrap();
    assert_eq!((frame.function, frame.pc), (WRAPPER, div));
    assert_eq!(state.get_reg(Reg(0)).bits(), loan.bits());
    for reg in [Reg(1), Reg(2), Reg(3)] {
        assert_eq!(state.get_reg(reg).bits(), slow.state.get_reg(reg).bits());
    }
    assert_eq!(frame.reg_count, expected.reg_count);
    assert_eq!(state.registers.top(), slow.state.registers.top());
    assert!(matches!(
        crate::interpreter::dispatch_loop_table(state),
        Err(InterpreterError::DivisionByZero)
    ));
    assert_eq!(
        state.call_stack.stack_trace(),
        slow.state.call_stack.stack_trace()
    );
    assert_eq!(
        writable_field(state, owner),
        Some(1),
        "no replay of the earlier SetF"
    );
}

#[test]
fn writable_deopt_separates_the_native_window_limit_from_guest_capacity() {
    use crate::{
        interpreter::{CallStack, RegisterFile},
        jit::{JitSlot, verify::MAX_JIT_REGISTERS},
    };
    if !host_supports_native_jit() {
        return;
    }

    // The caller is live. The wrapper may need one additional child frame,
    // but its two private inline slots are never guest registers at deopt.
    const EXACT: u16 = MAX_JIT_REGISTERS - 2;
    for (width, depth, short, admit) in [
        (EXACT, 2, 0, false),     // no room for the inlined callee
        (EXACT + 1, 3, 0, false), // one word over the native window limit
        (EXACT, 3, 0, true),      // exact native, guest and frame boundaries
        (EXACT, 3, 1, true),      // guest buffer may grow by demand
    ] {
        let (bytes, resume, div) = writable_increment_image(width);
        let mut vm = machine(&bytes, JitPolicy::AllowNative);
        let owner = row(&mut vm, ROW, 0);
        let state = &mut vm.state;
        let caller = usize::from(state.module.get_function(ROOT).unwrap().register_count);
        let guest_top = caller + usize::from(width);
        let capacity = guest_top - short;
        state.config.max_stack_depth = depth;
        state.call_stack = CallStack::with_max_depth(depth);
        state.registers = RegisterFile::with_capacity(capacity);
        // The helper passes RegisterFile::frame_room() unchanged. The
        // backing buffer is growable, independent of the fixed VM limit.
        let (entered, loan) = probe_writable(state, owner, resume);
        assert_eq!(entered, admit, "width={width} depth={depth} short={short}");
        let cache = state.baseline_jit().unwrap();
        let exits = cache.live_frame_exits();
        assert_eq!((exits.returned, exits.deoptimized), (0, u64::from(admit)));
        assert_eq!(writable_field(state, owner), Some(i64::from(admit)));
        let current = state.call_stack.current().unwrap();
        if !admit {
            assert_eq!((current.function, current.pc), (ROOT, resume));
            assert_eq!(state.get_reg(ARG).bits(), loan.bits());
            assert_eq!(state.registers.top(), caller);
            assert_eq!(state.registers.capacity(), capacity);
            assert_eq!(state.call_stack.depth(), 1);
            continue;
        }
        let JitSlot::Compiled(entry) = &cache.slots[WRAPPER.0 as usize] else {
            panic!("missing writable entry");
        };
        assert_eq!(entry.register_count(), MAX_JIT_REGISTERS);
        assert_eq!(entry.frame_reg_count, width);
        assert_eq!((entry.nested_frames, entry.nested_registers), (1, 2));
        assert_eq!((current.function, current.pc), (WRAPPER, div));
        assert_eq!(current.reg_count, width);
        assert_eq!(state.call_stack.depth(), 2);
        assert_eq!(state.registers.top(), guest_top);
        assert_eq!(state.get_reg(Reg(0)).bits(), loan.bits());
        assert_eq!(state.get_reg(Reg(width - 1)).bits(), Value::unit().bits());
        if short == 0 {
            assert_eq!(state.registers.capacity(), capacity);
        } else {
            assert!(state.registers.capacity() >= guest_top);
        }
    }
}

#[test]
fn inline_writable_exit_has_the_same_fault_pc_in_all_abis() {
    use crate::jit::{
        X86CallingConv, aarch64,
        verify::{
            CalleeResolution, MAX_JIT_REGISTERS, classify_inline_leaf,
            verify_scalar_region_with_callees,
        },
        x86_64,
    };

    for width in [4, MAX_JIT_REGISTERS - 2] {
        let (bytes, _, div) = writable_increment_image(width);
        let mut image = InterpreterImage::decode_cache(&bytes).unwrap();
        image.prepare_dispatch();
        let m = image.module();
        let region =
            verify_scalar_region_with_callees(m, WRAPPER, &m.typed_facts, false, &mut |id| {
                CalleeResolution::InlineLeaf(classify_inline_leaf(m, id, &m.typed_facts).unwrap())
            })
            .unwrap();
        assert_eq!(
            (region.frame_reg_count, region.register_count),
            (width, width + 2)
        );
        for metered in [false, true] {
            let arm = aarch64::emit_region(&region, metered).unwrap();
            assert!(arm.deopt_pcs.contains(&div));
            for abi in [X86CallingConv::SysV, X86CallingConv::Win64] {
                let x86 = x86_64::emit_region_for_abi(&region, metered, abi);
                assert_eq!(x86.deopt_pcs, arm.deopt_pcs);
            }
        }
    }
}

fn edge_ops(op: crate::instruction::CompareOp) -> verum_common::List<I> {
    let mut ops = wire();
    // No literal tail. The second site overwrites the first loan after
    // the transfer, and must charge its own Ref exactly once on a miss.
    for (index, op) in [
        I::LoadI {
            dst: Reg(6),
            value: 0,
        },
        I::CmpI {
            op,
            dst: Reg(7),
            a: Reg(4),
            b: Reg(6),
        },
        I::JmpIf {
            cond: Reg(7),
            offset: 2,
        },
        I::Ret { value: Reg(4) },
    ]
    .into_iter()
    .enumerate()
    {
        ops.insert(5 + index, op);
    }
    ops
}

#[test]
fn reader_edge_late_fault_replays_only_the_unpaid_ref() {
    if !host_supports_native_jit() {
        return;
    }
    let ops = edge_ops(crate::instruction::CompareOp::Ne);
    let first = crate::bytecode::encode_instruction(&ops[0], &mut Default::default()) as u32;
    let bytes = image_for(&ops);
    let mut slow = machine(&bytes, JitPolicy::Disabled);
    let mut fast = machine(&bytes, JitPolicy::AllowNative);
    for value in [3, 4, 5] {
        succeeds(&mut slow, value);
        succeeds(&mut fast, value);
    }
    let attempts = |vm: &Interpreter| {
        vm.state
            .baseline_jit()
            .unwrap()
            .borrowed_group(ROOT, first)
            .unwrap()
            .transfer_attempts
            .load(std::sync::atomic::Ordering::Relaxed)
    };
    assert_eq!(attempts(&fast), 1);
    assert_eq!(hits(&fast), (0, 0));
    // The two entries may share their caller checks only between the
    // initial Ref and the committed edge. Re-enter the same site with
    // observation enabled and with a layout-compatible foreign receiver.
    for (counting, kind, expected) in [
        (true, ROW, 1),
        (false, OTHER, 1),
        (false, ROW, 2),
    ] {
        fast.state.config.count_instructions = counting;
        slow.state.config.count_instructions = counting;
        let expected_value = run(&mut slow, kind, 7);
        assert_eq!(expected_value, 2);
        assert_eq!(run(&mut fast, kind, 7), expected_value);
        assert_eq!(attempts(&fast), expected);
        #[cfg(feature = "dispatch_samples")]
        assert_eq!(
            fast.state.baseline_jit().unwrap().borrowed_window_transfers(),
            expected
        );
    }
    fails(&mut slow);
    fails(&mut fast);
    assert_eq!(attempts(&fast), 3);
    // The first result survived. The attempted second window faulted.
    #[cfg(feature = "dispatch_samples")]
    assert_eq!(
        fast.state.baseline_jit().unwrap().borrowed_window_transfers(),
        2
    );
    assert_eq!(
        fast.state.call_stack.stack_trace(),
        slow.state.call_stack.stack_trace()
    );
    assert_eq!(hits(&fast), (0, 0));
}

#[test]
fn float_edge_commits_before_the_second_reader_replays_its_fault() {
    check_float_edge_fault(false);
}

#[test]
fn float_edge_retires_old_versions_and_publishes_the_arm_before_b_faults() {
    check_float_edge_fault(true);
}

fn check_float_edge_fault(reuse: bool) {
    use super::tests::group;
    use crate::{
        TypeRef,
        bytecode::{decode_instruction, encode_instructions_with_fixup},
        instruction::{CompareOp, UnaryFloatOp},
        interpreter::dispatch_loop_table,
        jit::borrowed_run::execute,
        module::Constant,
    };
    if !host_supports_native_jit() {
        return;
    }

    // A returns Float(row.item). Only positive results enter B, which
    // divides 12 by row.item - 1. At one the edge succeeds and B fails.
    let mut ops = verum_common::List::from_iter([I::Nop]);
    ops.extend(group(EXTRA_READER, Reg(4)));
    ops.extend([
        I::LoadK {
            dst: Reg(6),
            const_id: 0,
        },
        I::CmpF {
            op: CompareOp::Gt,
            dst: Reg(7),
            a: Reg(4),
            b: Reg(6),
        },
        I::JmpIf {
            cond: Reg(7),
            offset: 3,
        },
        I::LoadI {
            dst: Reg(5),
            value: -1,
        },
        I::Ret { value: Reg(5) },
    ]);
    if reuse {
        // Preserve an alias across a retirement and reuse the same physical
        // register twice. The late Unit assignment must leave -0 in R10.
        let prefix = [
            I::UnaryF {
                op: UnaryFloatOp::Neg,
                dst: Reg(8),
                src: Reg(4),
            },
            I::Mov {
                dst: Reg(9),
                src: Reg(8),
            },
            I::UnaryF {
                op: UnaryFloatOp::Abs,
                dst: Reg(8),
                src: Reg(8),
            },
            I::DropTyped {
                src: Reg(8),
                type_ref: TypeRef::Concrete(TypeId::FLOAT),
            },
            I::UnaryF {
                op: UnaryFloatOp::Neg,
                dst: Reg(8),
                src: Reg(6),
            },
            I::Mov {
                dst: Reg(10),
                src: Reg(8),
            },
        ];
        for (index, op) in prefix.into_iter().enumerate() {
            ops.insert(6 + index, op);
        }
        ops.push(I::LoadUnit { dst: Reg(8) });
    }
    ops.extend(group(WRAPPER, Reg(5)));
    ops.push(I::Ret { value: Reg(5) });
    let mut m = division_module(&ops);
    assert_eq!(m.add_constant(Constant::Float(0.0)).0, 0);
    let mut a = m.get_function(LEAF).unwrap().clone();
    a.id = EXTRA_READER;
    a.name = m.intern_string("read_float");
    a.return_type = TypeRef::Concrete(TypeId::FLOAT);
    a.bytecode_offset = m.bytecode.len() as u32;
    let convert = [
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        I::CvtIF {
            dst: Reg(2),
            src: Reg(1),
        },
        I::Ret { value: Reg(2) },
    ];
    a.bytecode_length = encode_instructions_with_fixup(&convert, &mut m.bytecode) as u32;
    assert_eq!(m.add_function(a), EXTRA_READER);
    m.finalize_header();
    m.typed_facts = crate::typed_facts::TypedExecutionFacts::derive_for_module(&m);
    let bytes = crate::serialize::serialize_interpreter_cache(&mut m).unwrap();
    let mut vm = machine(&bytes, JitPolicy::AllowNative);
    for x in [3, 4, 5] {
        succeeds(&mut vm, x);
    }
    let root = vm.state.module.get_function(ROOT).unwrap();
    let width = root.register_count;
    let start = root.bytecode_offset as usize;
    let code = &vm.state.module.bytecode[start..start + root.bytecode_length as usize];
    let mut cursor = 0;
    let mut refs = verum_common::List::new();
    while cursor < code.len() {
        let pc = cursor as u32;
        if matches!(
            decode_instruction(code, &mut cursor).unwrap(),
            I::Ref { .. }
        ) {
            refs.push(pc);
        }
    }
    let &[first, second] = refs.as_slice() else {
        panic!("two reader sites")
    };

    let input = row(&mut vm, ROW, 1);
    let s = &mut vm.state;
    let base = s.call_stack.push_frame(ROOT, width, 0, Reg(0)).unwrap();
    s.registers.push_frame(width);
    s.call_stack
        .current_mut()
        .unwrap()
        .parameter_convention_checked = true;
    s.set_reg(Reg(0), input);
    s.set_reg(Reg(5), Value::from_i64(73));
    s.set_reg(Reg(7), Value::from_bool(false));
    s.set_pc(first);
    let before = s.stats.cbgr_stats.tier0_refs;
    #[cfg(target_arch = "aarch64")]
    let attempts = |state: &crate::interpreter::InterpreterState| {
        state.baseline_jit().unwrap().borrowed_group(ROOT, first).unwrap().paired_attempts()
    };
    #[cfg(target_arch = "aarch64")]
    let initial = attempts(s);
    let generation = s.registers.get_generation(base + 8);
    let charged = s.global_instruction_count;
    assert!(s.in_test_dispatch(|s| execute(s, ROOT, first).unwrap()));
    // A's Ref was already paid. Three more wire steps in A's window
    // and three scalar steps commit. Reuse adds six prefix steps and
    // a late assignment. The next Ref is still unpaid.
    assert_eq!(s.pc(), second);
    let expected = charged + if reuse { 13 } else { 6 };
    assert_eq!(s.global_instruction_count, expected);
    assert_eq!(s.stats.cbgr_stats.tier0_refs, before + 1);
    let committed = |s: &crate::interpreter::InterpreterState| {
        let get = |reg| s.registers.get(base, Reg(reg));
        assert_eq!(get(4).bits(), Value::from_f64(1.0).bits());
        assert_eq!(get(7).bits(), Value::from_bool(true).bits());
        assert_eq!(get(5).try_as_i64(), Some(73));
        if reuse {
            assert_eq!(get(8).bits(), Value::unit().bits());
            assert_eq!(get(9).bits(), (-1.0_f64).to_bits());
            assert_eq!(get(10).bits(), (-0.0_f64).to_bits());
            assert_eq!(s.registers.get_generation(base + 8), generation + 1);
        }
    };
    #[cfg(target_arch = "aarch64")]
    assert_eq!(attempts(s), initial + 1);
    committed(s);
    assert!(matches!(
        dispatch_loop_table(s),
        Err(InterpreterError::DivisionByZero)
    ));
    assert_eq!(s.stats.cbgr_stats.tier0_refs, before + 2);
    assert_eq!(s.call_stack.current().unwrap().function, WRAPPER);
    committed(s);
}

#[test]
fn reader_pair_skips_the_print_arm_or_resumes_it_exactly_once() {
    use crate::{
        instruction::CompareOp, interpreter::dispatch_loop_table, jit::borrowed_run::execute,
    };

    if !host_supports_native_jit() {
        return;
    }
    // LEAF returns the input field. Zero prints and returns immediately.
    // Every other value skips both the assignment and the observable print.
    const PRINT: Reg = Reg(8);
    let mut ops = edge_ops(CompareOp::Eq);
    ops[0] = I::LoadI {
        dst: PRINT,
        value: 37,
    };
    ops[7] = I::JmpNot {
        cond: Reg(7),
        offset: 4,
    };
    ops[8] = I::LoadI {
        dst: PRINT,
        value: 73,
    };
    ops.insert(9, I::DebugPrint { value: PRINT });
    ops.insert(10, I::Ret { value: PRINT });
    let bytes = image_for(&ops);
    let mut vm = machine(&bytes, JitPolicy::AllowNative);
    vm.state.enable_output_capture();
    for field in [3, 4, 5] {
        succeeds(&mut vm, field);
    }
    assert!(vm.state.get_stdout().is_empty());

    let root = vm.state.module.get_function(ROOT).unwrap();
    let width = root.register_count;
    let start = root.bytecode_offset as usize;
    let code = &vm.state.module.bytecode[start..start + root.bytecode_length as usize];
    let mut cursor = 0;
    let pcs = verum_common::List::from_iter(ops.iter().map(|_| {
        let pc = cursor;
        crate::bytecode::decode_instruction(code, &mut cursor).unwrap();
        pc as u32
    }));
    assert_eq!(cursor, code.len());

    // One native probe at the charged first Ref. Observe the same live
    // frame before dispatch can overwrite the print slot or retire it.
    for (field, stop, calls, answer, output) in [
        (3, 15, 2, 6, ""),
        (0, 5, 1, 73, "73\n"),
        (7, 15, 2, 2, ""),
        (0, 5, 1, 73, "73\n"),
    ] {
        let input = row(&mut vm, ROW, field);
        let s = &mut vm.state;
        let base = s.call_stack.push_frame(ROOT, width, 0, Reg(0)).unwrap();
        s.registers.push_frame(width);
        s.call_stack
            .current_mut()
            .unwrap()
            .parameter_convention_checked = true;
        s.set_reg(Reg(0), input);
        s.set_reg(PRINT, Value::from_i64(37));
        s.set_pc(pcs[1]);
        let slot = base + u32::from(PRINT.0);
        let version = s.registers.get_generation_epoch(slot);
        let refs = s.stats.cbgr_stats.tier0_refs;
        let returned = s.baseline_jit().unwrap().live_frame_exits().returned;
        assert!(s.in_test_dispatch(|s| execute(s, ROOT, pcs[1]).unwrap()));
        assert_eq!(s.pc(), pcs[stop]);
        assert_eq!(s.get_reg(PRINT).try_as_i64(), Some(37));
        assert_eq!(s.registers.get_generation_epoch(slot), version);
        assert!(s.get_stdout().is_empty());
        assert_eq!(s.stats.cbgr_stats.tier0_refs, refs + calls);
        assert_eq!(
            s.baseline_jit().unwrap().live_frame_exits().returned,
            returned + calls
        );

        // The dispatcher owns the skipped scalar continuation on zero.
        // It must not call LEAF again or replay any already visible output.
        assert_eq!(dispatch_loop_table(s).unwrap().try_as_i64(), Some(answer));
        assert_eq!(s.take_stdout(), output);
        assert_eq!(s.stats.cbgr_stats.tier0_refs, refs + calls);
        assert_eq!(
            s.baseline_jit().unwrap().live_frame_exits().returned,
            returned + calls
        );
        assert!(s.call_stack.is_empty());
    }
}

#[test]
fn linked_reader_scratch_preserves_each_budget_and_publication_boundary() {
    check_linked_reader_scratch(false);
}

#[test]
fn sealed_reader_entries_keep_exact_ref_boundaries_without_cold_wires() {
    check_linked_reader_scratch(true);
}

fn check_linked_reader_scratch(detach_wires: bool) {
    use crate::jit::{NATIVE_FUEL, borrowed_run::execute};
    if !host_supports_native_jit() {
        return;
    }
    let ops = edge_ops(crate::instruction::CompareOp::Ne);
    let exact = u64::MAX - NATIVE_FUEL;
    for (leaf, wrapper) in [(2, 9), (32, 4)] {
        let mut m = division_module(&ops);
        m.functions[LEAF.0 as usize].register_count = leaf;
        m.functions[WRAPPER.0 as usize].register_count = wrapper;
        m.typed_facts = crate::typed_facts::TypedExecutionFacts::derive_for_module(&m);
        let bytes = crate::serialize::serialize_interpreter_cache(&mut m).unwrap();
        let mut vm = machine(&bytes, JitPolicy::AllowNative);
        for value in [3, 4, 5] {
            succeeds(&mut vm, value);
        }
        let root = vm.state.module.get_function(ROOT).unwrap();
        let width = root.register_count;
        let start = root.bytecode_offset as usize;
        let body = &vm.state.module.bytecode[start..start + root.bytecode_length as usize];
        let mut cursor = 0;
        let pcs = verum_common::List::from_iter(ops.iter().map(|_| {
            let pc = cursor;
            crate::bytecode::decode_instruction(body, &mut cursor).unwrap();
            pc as u32
        }));
        assert_eq!(cursor, body.len());
        if detach_wires {
            // Test-only isolation of an installed pair. Other, unbound
            // sites still require the original wire in production.
            let cache = vm.state.baseline_jit.as_mut().unwrap();
            let body = cache.borrowed_plans.get_mut(&ROOT).unwrap().as_deref_mut().unwrap();
            let a = body.by_pc[&pcs[1]];
            let b = body.by_pc[&pcs[9]];
            body.steps.clear();
            for (i, pc, wrong) in [(a, pcs[1], pcs[9]), (b, pcs[9], pcs[1])] {
                assert!(body.native_at(pc, i).is_some());
                assert!(body.native_at(wrong, i).is_none());
                assert!(body.native_at(pc + 1, i).is_none());
                assert!(body.native_at(pc, u16::MAX).is_none());
            }
        }
        vm.state
            .call_stack
            .push_frame(ROOT, width, 0, Reg(0))
            .unwrap();
        vm.state.registers.push_frame(width);
        vm.state
            .call_stack
            .current_mut()
            .unwrap()
            .parameter_convention_checked = true;
        // The first Ref is already charged. Three remaining operations
        // precede the scalar edge, three are on the edge, four in the tail.
        // A refusal must never expose a result from a prior scratch window.
        for (field, charged, limit, stop, steps, loans) in [
            (3, 10, 0, 13, 10, 2),
            (3, 10, 11, 1, 0, 0),
            (3, exact - 3, 0, 1, 0, 0),
            (0, 10, 0, 5, 3, 1),
            (1, 10, 0, 9, 6, 1),
            (3, exact - 10, 0, 9, 6, 1),
            (3, exact - 11, 0, 13, 10, 2),
        ] {
            let input = row(&mut vm, ROW, field);
            let s = &mut vm.state;
            s.set_reg(Reg(0), input);
            s.set_reg(Reg(4), Value::unit());
            s.set_reg(Reg(5), Value::unit());
            s.set_pc(pcs[1]);
            s.global_instruction_count = charged;
            s.config.max_instructions = limit;
            let refs = s.stats.cbgr_stats.tier0_refs;
            let exits = s.baseline_jit().unwrap().live_frame_exits().returned;
            let advanced = s.in_test_dispatch(|s| execute(s, ROOT, pcs[1]).unwrap());
            assert_eq!(advanced, loans > 0);
            assert_eq!(s.pc(), pcs[stop], "field={field} charged={charged} leaf={leaf}");
            assert_eq!(s.global_instruction_count, charged + steps);
            assert_eq!(s.stats.cbgr_stats.tier0_refs, refs + loans);
            assert_eq!(
                s.baseline_jit().unwrap().live_frame_exits().returned,
                exits + loans
            );
            assert_eq!(s.get_reg(Reg(0)).to_bits(), input.to_bits());
            assert_eq!(s.get_reg(Reg(4)).try_as_i64(), (loans > 0).then_some(field));
            assert_eq!(s.get_reg(Reg(5)).try_as_i64(), (loans == 2).then_some(6));
        }
    }
}

#[test]
fn reader_edge_links_if_second_window_warmed_first() {
    use crate::{bytecode::decode_instruction, instruction::CompareOp};
    if !host_supports_native_jit() {
        return;
    }
    // Negative controls take a separate incoming edge directly to the
    // second Ref. The branch from the first reader must not be required
    // for that site to become hot or survive later direct arrivals.
    let mut ops = wire();
    let end = ops.split_off(5);
    ops.extend([
        I::LoadI {
            dst: Reg(6),
            value: 0,
        },
        I::CmpI {
            op: CompareOp::Ne,
            dst: Reg(7),
            a: Reg(4),
            b: Reg(6),
        },
        I::JmpIf {
            cond: Reg(7),
            offset: 2,
        },
        I::Ret { value: Reg(4) },
    ]);
    ops.extend(end);
    let skip = ops.len() - 5;
    // The forward edge starts at the last instruction in this prefix.
    for (i, op) in [
        I::GetF {
            dst: Reg(8),
            obj: Reg(0),
            field_idx: 0,
        },
        I::LoadI {
            dst: Reg(9),
            value: 0,
        },
        I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(10),
            a: Reg(8),
            b: Reg(9),
        },
        I::JmpIf {
            cond: Reg(10),
            offset: skip as i32 + 1,
        },
    ]
    .into_iter()
    .enumerate()
    {
        ops.insert(i, op);
    }
    let bytes = image_for(&ops);
    let mut fast = machine(&bytes, JitPolicy::AllowNative);
    let mut slow = machine(&bytes, JitPolicy::Disabled);
    let mut pc = 0;
    let mut entries = verum_common::List::new();
    for _ in &ops {
        let here = pc;
        if matches!(
            decode_instruction(&fast.state.module.bytecode, &mut pc).unwrap(),
            I::Ref { .. }
        ) {
            entries.push(here as u32);
        }
    }
    let &[first, second] = entries.as_slice() else {
        panic!("two Ref boundaries")
    };
    let run_one = |vm: &mut Interpreter, field| {
        let input = row(vm, ROW, field);
        let before = vm.state.stats.cbgr_stats.tier0_refs;
        let got = vm.execute_function_with_args(ROOT, &[input]).unwrap();
        assert_eq!(got.try_as_i64(), Some(12 / (field - 1)));
        assert_eq!(
            vm.state.stats.cbgr_stats.tier0_refs - before,
            if field < 0 { 1 } else { 2 }
        );
    };
    for value in [-3, -5] {
        run_one(&mut fast, value);
        run_one(&mut slow, value);
    }
    let cache = fast.state.baseline_jit().unwrap();
    assert!(cache.borrowed_group(ROOT, first).is_none());
    assert!(cache.borrowed_group(ROOT, second).is_some());
    for (value, attempts) in [(4, 0), (5, 1), (-2, 1), (7, 2)] {
        run_one(&mut fast, value);
        run_one(&mut slow, value);
        let cache = fast.state.baseline_jit().unwrap();
        let seen = cache.borrowed_group(ROOT, first).map_or(0, |group| {
            group
                .transfer_attempts
                .load(std::sync::atomic::Ordering::Relaxed)
        });
        assert_eq!(seen, attempts, "input {value}");
        // A direct arrival at the second Ref on -2 commits one isolated
        // window and must not advance the number of transfers.
        #[cfg(feature = "dispatch_samples")]
        assert_eq!(cache.borrowed_window_transfers(), attempts, "input {value}");
        assert_eq!(hits(&fast), (0, 0));
    }
}

#[test]
fn reader_edges_with_identical_ref_pcs_stay_local_to_each_caller() {
    use crate::{FunctionId, bytecode::encode_instructions_with_fixup, instruction::CompareOp};
    if !host_supports_native_jit() {
        return;
    }
    // Same image, receiver, callees and relative PCs. Only EqI/NeI differs.
    let ops = edge_ops(CompareOp::Ne);
    let first = crate::bytecode::encode_instruction(&ops[0], &mut Default::default()) as u32;
    let mut m = division_module(&ops);
    let mut inverse = m.get_function(ROOT).unwrap().clone();
    let other = FunctionId(m.functions.len() as u32);
    inverse.id = other;
    inverse.name = m.intern_string("inverse");
    inverse.bytecode_offset = m.bytecode.len() as u32;
    let size = encode_instructions_with_fixup(&edge_ops(CompareOp::Eq), &mut m.bytecode);
    assert_eq!(size as u32, inverse.bytecode_length);
    assert_eq!(m.add_function(inverse), other);
    m.finalize_header();
    m.typed_facts = crate::typed_facts::TypedExecutionFacts::derive_for_module(&m);
    let bytes = crate::serialize::serialize_interpreter_cache(&mut m).unwrap();
    let mut fast = machine(&bytes, JitPolicy::AllowNative);
    let mut slow = machine(&bytes, JitPolicy::Disabled);

    let call = |vm: &mut Interpreter, caller, field, taken| {
        let record = row(vm, ROW, field);
        let refs = vm.state.stats.cbgr_stats.tier0_refs;
        let result = vm.execute_function_with_args(caller, &[record]).unwrap();
        let expected = if taken { 12 / (field - 1) } else { field };
        assert_eq!(result.try_as_i64(), Some(expected));
        assert_eq!(
            vm.state.stats.cbgr_stats.tier0_refs - refs,
            1 + u64::from(taken)
        );
    };
    let callers = [ROOT, other];
    for (caller, field) in [(ROOT, 5), (other, 0)] {
        let cache = fast.state.baseline_jit().unwrap();
        assert!(cache.borrowed_group(caller, first).is_none());
        for _ in 0..3 {
            call(&mut slow, caller, field, true);
            call(&mut fast, caller, field, true);
        }
    }
    let attempts = |vm: &Interpreter| {
        let cache = vm.state.baseline_jit().unwrap();
        callers.map(|caller| {
            cache
                .borrowed_group(caller, first)
                .unwrap()
                .transfer_attempts
                .load(std::sync::atomic::Ordering::Relaxed)
        })
    };
    let mut expected = attempts(&fast);
    assert!(expected.iter().all(|&hits| hits > 0));
    for (i, field, taken) in [(0, 0, false), (1, 0, true), (1, 5, false), (0, 5, true)] {
        call(&mut slow, callers[i], field, taken);
        call(&mut fast, callers[i], field, taken);
        expected[i] += u64::from(taken);
        assert_eq!(attempts(&fast), expected);
    }
}

// Three singleton windows. Each edge uses only the result of its own
// predecessor. The first and second early returns remain real wire targets.
const EXTRA_READER: crate::FunctionId = crate::FunctionId(3);

fn three_reader_ops(first: crate::FunctionId, second: crate::FunctionId) -> verum_common::List<I> {
    use super::tests::group;
    use crate::instruction::CompareOp;
    let mut ops = verum_common::List::from_iter([I::Nop]);
    for (callee, result, zero, test) in [
        (first, Reg(4), Reg(6), Reg(7)),
        (second, Reg(5), Reg(9), Reg(10)),
    ] {
        ops.extend(group(callee, result));
        ops.extend([
            I::LoadI {
                dst: zero,
                value: 0,
            },
            I::CmpI {
                op: CompareOp::Ne,
                dst: test,
                a: result,
                b: zero,
            },
            I::JmpIf {
                cond: test,
                offset: 2,
            },
            I::Ret { value: result },
        ]);
    }
    ops.extend(group(WRAPPER, Reg(8)));
    ops.push(I::Ret { value: Reg(8) });

    ops
}

#[test]
fn a_group_enters_the_warm_unary_chain_within_the_reader_bound() {
    use super::tests::group;
    use crate::{
        instruction::CompareOp,
        jit::borrowed_run::{MAX_READERS, execute},
    };
    use std::sync::atomic::Ordering;

    if !host_supports_native_jit() {
        return;
    }
    fn check<const N: usize>(width: usize) {
        // First install C alone. Install the group before D can widen C's
        // chain. D needs register 95, above both the group and C. The
        // group must inherit this late extension even if its final child
        // never acquired a standalone entry.
        let mut ops = three_reader_ops(LEAF, EXTRA_READER);
        ops[13] = I::LoadI {
            dst: Reg(9),
            value: -1,
        };
        for _ in 1..width {
            drop(ops.splice(1..1, group(LEAF, Reg(12))));
        }
        let skip = ops.len() - 13; // C is the first of the final 13 instructions.
        drop(ops.splice(
            0..0,
            [
                I::GetF {
                    dst: Reg(13),
                    obj: Reg(0),
                    field_idx: 0,
                },
                I::LoadI {
                    dst: Reg(14),
                    value: 0,
                },
                I::CmpI {
                    op: CompareOp::Lt,
                    dst: Reg(15),
                    a: Reg(13),
                    b: Reg(14),
                },
                I::JmpIf {
                    cond: Reg(15),
                    offset: skip as i32 + 1,
                },
            ],
        ));
        assert_eq!(ops.len(), N);
        let read = |dst| {
            [
                I::GetF {
                    dst,
                    obj: Reg(0),
                    field_idx: 0,
                },
                I::Ret { value: dst },
            ]
        };
        let mut m = module(&ops, Mutability::Immutable, &read(Reg(95)), 96);
        m.functions[LEAF.0 as usize].register_count = 2;
        let (bytes, pcs) = encode_extra_reader::<N>(m, LEAF, 48, &read(Reg(47)));
        let mut vm = machine(&bytes, JitPolicy::AllowNative);
        let (first, c, d) = (pcs[5], pcs[N - 13], pcs[N - 5]);
        let run = |vm: &mut Interpreter, x| {
            let arg = row(vm, ROW, x);
            assert_eq!(
                vm.execute_function_with_args(ROOT, &[arg])
                    .unwrap()
                    .try_as_i64(),
                Some(x)
            );
        };
        for _ in 0..3 {
            run(&mut vm, -1);
        }
        let cache = vm.state.baseline_jit().unwrap();
        assert!(cache.borrowed_group(ROOT, first).is_none());
        assert!(cache.borrowed_group(ROOT, c).is_some());
        for _ in 0..3 {
            run(&mut vm, 0);
        }
        let cache = vm.state.baseline_jit().unwrap();
        assert!(cache.borrowed_group(ROOT, first).is_some());
        assert!(cache.borrowed_group(ROOT, d).is_none());
        for x in [3, 4, 5, -2] {
            run(&mut vm, x);
        }
        let owner = row(&mut vm, ROW, 6);
        let direct = row(&mut vm, ROW, -2);
        let s = &mut vm.state;
        let regs = s.module.get_function(ROOT).unwrap().register_count;
        let base = s.call_stack.push_frame(ROOT, regs, 0, Reg(0)).unwrap();
        s.registers.push_frame(regs);
        s.call_stack
            .current_mut()
            .unwrap()
            .parameter_convention_checked = true;
        s.set_reg(Reg(0), owner);
        for r in [5, 8, 9, 10] {
            s.set_reg(Reg(r), Value::unit());
        }
        s.set_pc(first);
        let transfers = |s: &crate::interpreter::InterpreterState| {
            s.baseline_jit()
                .unwrap()
                .borrowed_group(ROOT, c)
                .unwrap()
                .transfer_attempts
                .load(Ordering::Relaxed)
        };
        let before = transfers(s);
        assert!(before > 0);
        let count = s.global_instruction_count;
        let refs = s.stats.cbgr_stats.tier0_refs;
        let exits = s.baseline_jit().unwrap().live_frame_exits().returned;
        assert!(s.in_test_dispatch(|s| execute(s, ROOT, first).unwrap()));
        let extra = (MAX_READERS - width).min(2) as u64;
        let end = N - 17 + 8 * extra as usize;
        assert_eq!(s.pc(), pcs[end]);
        assert_eq!(
            s.global_instruction_count - count,
            4 * width as u64 - 1 + 7 * extra
        );
        assert_eq!(s.stats.cbgr_stats.tier0_refs - refs, width as u64 + extra);
        assert_eq!(s.get_reg(Reg(4)).try_as_i64(), Some(6));
        assert_eq!(s.get_reg(Reg(5)).try_as_i64(), (extra >= 1).then_some(6));
        assert_eq!(s.baseline_jit().unwrap().live_frame_exits().returned - exits, 1 + extra);
        assert_eq!(transfers(s), before + u64::from(extra == 2));
        if extra == 2 {
            assert_eq!(s.get_reg(Reg(8)).try_as_i64(), Some(6));
            assert_eq!(s.get_reg(Reg(9)).try_as_i64(), Some(-1));
            assert_eq!(s.get_reg(Reg(10)).bits(), Value::from_bool(true).bits());
        } else {
            for r in [8, 9, 10] {
                assert!(s.get_reg(Reg(r)).is_unit());
            }
        }
        let before = transfers(s);
        let normal = s.global_instruction_count;
        let cost = 4 * width as u64 - 1 + 14;
        if extra == 2 {
            // Both edges commit, but D would hit the exact-counter boundary
            // on admission. Never execute D, publish its value or pay its Ref.
            let charged = u64::MAX - crate::jit::NATIVE_FUEL - cost;
            s.global_instruction_count = charged;
            s.set_pc(first);
            s.set_reg(Reg(8), Value::unit());
            let refs = s.stats.cbgr_stats.tier0_refs;
            assert!(s.in_test_dispatch(|s| execute(s, ROOT, first).unwrap()));
            assert_eq!((s.pc(), s.global_instruction_count - charged), (d, cost - 4));
            assert!(s.get_reg(Reg(8)).is_unit());
            assert_eq!(s.stats.cbgr_stats.tier0_refs - refs, width as u64 + 1);
            assert_eq!(transfers(s), before);
            s.global_instruction_count = normal;
        }

        s.in_test_dispatch(|s| {
            s.with_sealed_test_list(Reg(8), |s| {
                // A sealed destination in D must also stop the fused entry at
                // D's unpaid Ref, even with an unrestricted counter.
                if extra == 2 {
                    s.set_pc(first);
                    let refs = s.stats.cbgr_stats.tier0_refs;
                    assert!(execute(s, ROOT, first).unwrap());
                    assert_eq!((s.pc(), s.global_instruction_count - normal), (d, cost - 4));
                    assert_eq!(s.stats.cbgr_stats.tier0_refs - refs, width as u64 + 1);
                    assert_eq!(transfers(s), before);
                }

                // Enter C directly with a different receiver and the same
                // sealed owner in D's destination. D is still unpaid.
                s.set_reg(Reg(0), direct);
                s.set_pc(c);
                let count = s.global_instruction_count;
                let refs = s.stats.cbgr_stats.tier0_refs;
                s.global_instruction_count += 1; // dispatch charges Ref C
                assert!(execute(s, ROOT, c).unwrap());
                assert_eq!((s.pc(), s.global_instruction_count - count), (d, 7));
                assert_eq!(s.get_reg(Reg(5)).try_as_i64(), Some(-2));
                assert_eq!(s.get_reg(Reg(10)).bits(), Value::from_bool(true).bits());
                assert_eq!(transfers(s), before);
                // A fresh dispatch attempt must independently refuse D.
                s.global_instruction_count += 1;
                assert!(!execute(s, ROOT, d).unwrap());
                assert_eq!((s.pc(), s.global_instruction_count - count), (d, 8));
                assert_eq!(s.stats.cbgr_stats.tier0_refs - refs, 1);
            })
        });
        s.call_stack.pop_frame().unwrap();
        s.registers.pop_frame(base);
    }
    check::<30>(2);
    check::<{ 22 + 4 * (MAX_READERS - 2) }>(MAX_READERS - 2);
    check::<{ 22 + 4 * (MAX_READERS - 1) }>(MAX_READERS - 1);
    check::<{ 22 + 4 * MAX_READERS }>(MAX_READERS);
}

fn three_windows(widths: [u16; 3]) -> (verum_common::List<u8>, [u32; 22]) {
    let ops = three_reader_ops(LEAF, EXTRA_READER);
    // Use the highest scratch slot in the last two entries. The last
    // window may be wider than both entries visible at the first edge.
    let read = || I::GetF {
        dst: Reg(1),
        obj: Reg(0),
        field_idx: 0,
    };
    let high = Reg(widths[2] - 1);
    let divide = [
        read(),
        I::UnaryI {
            op: UnaryIntOp::Dec,
            dst: Reg(1),
            src: Reg(1),
        },
        I::LoadI {
            dst: Reg(2),
            value: 12,
        },
        I::BinaryI {
            op: BinaryIntOp::Div,
            dst: high,
            a: Reg(2),
            b: Reg(1),
        },
        I::Ret { value: high },
    ];
    let mut m = module(&ops, Mutability::Immutable, &divide, widths[2]);
    m.functions[LEAF.0 as usize].register_count = widths[0];
    let high = Reg(widths[1] - 1);
    let increment = [
        read(),
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: high,
            src: Reg(1),
        },
        I::Ret { value: high },
    ];
    encode_three_windows(m, widths[1], &increment)
}

fn encode_three_windows(
    m: crate::VbcModule,
    width: u16,
    extra: &[I],
) -> (verum_common::List<u8>, [u32; 22]) {
    encode_extra_reader(m, LEAF, width, extra)
}

fn encode_extra_reader<const N: usize>(
    mut m: crate::VbcModule,
    template: crate::FunctionId,
    width: u16,
    extra: &[I],
) -> (verum_common::List<u8>, [u32; N]) {
    use crate::bytecode::{decode_instruction, encode_instructions_with_fixup};
    let mut f = m.get_function(template).unwrap().clone();
    f.id = EXTRA_READER;
    f.name = m.intern_string("extra_reader");
    f.register_count = width;
    f.bytecode_offset = m.bytecode.len() as u32;
    f.bytecode_length = encode_instructions_with_fixup(extra, &mut m.bytecode) as u32;
    assert_eq!(m.add_function(f), EXTRA_READER);
    m.finalize_header();
    m.typed_facts = crate::typed_facts::TypedExecutionFacts::derive_for_module(&m);
    let root = m.get_function(ROOT).unwrap();
    let mut cursor = root.bytecode_offset as usize;
    let pcs = std::array::from_fn(|_| {
        let pc = cursor as u32 - root.bytecode_offset;
        decode_instruction(&m.bytecode, &mut cursor).unwrap();
        pc
    });
    assert_eq!(cursor as u32 - root.bytecode_offset, root.bytecode_length);
    (
        crate::serialize::serialize_interpreter_cache(&mut m).unwrap(),
        pcs,
    )
}

fn warm_late_float_chain() -> (Interpreter, [u32; 22]) {
    use crate::{TypeRef, instruction::CompareOp, module::Constant};
    // A and B each need three registers. C needs 48, with the same view.
    // Install A -> B first by taking B's early return while warming the pair.
    let mut ops = three_reader_ops(EXTRA_READER, EXTRA_READER);
    for (i, dst, a, b, const_id) in [
        (5, Reg(7), Reg(4), Reg(6), 0),
        (13, Reg(10), Reg(5), Reg(9), 1),
    ] {
        ops[i] = I::LoadK { dst: b, const_id };
        ops[i + 1] = I::CmpF {
            op: CompareOp::Gt,
            dst,
            a,
            b,
        };
    }
    let read = |dst| {
        [
            I::GetF {
                dst: Reg(1),
                obj: Reg(0),
                field_idx: 0,
            },
            I::CvtIF { dst, src: Reg(1) },
            I::Ret { value: dst },
        ]
    };
    let mut m = module(&ops, Mutability::Immutable, &read(Reg(47)), 48);
    for id in [ROOT, WRAPPER] {
        m.functions[id.0 as usize].return_type = TypeRef::Concrete(TypeId::FLOAT);
    }
    assert_eq!(m.add_constant(Constant::Float(0.)).0, 0);
    assert_eq!(m.add_constant(Constant::Float(4.)).0, 1);
    let (bytes, pcs) = encode_extra_reader::<22>(m, WRAPPER, 3, &read(Reg(2)));
    let mut vm = machine(&bytes, JitPolicy::AllowNative);
    for x in [1, 2, 1, 2, 3, 7, 8, 9] {
        let owner = row(&mut vm, ROW, x);
        let out = vm.execute_function_with_args(ROOT, &[owner]).unwrap();
        assert_eq!(out.as_f64(), x as f64);
        if x == 3 {
            let cache = vm.state.baseline_jit().unwrap();
            #[cfg(target_arch = "aarch64")]
            assert!(
                cache
                    .borrowed_group(ROOT, pcs[1])
                    .unwrap()
                    .paired_attempts()
                    > 0
            );
            assert!(cache.borrowed_group(ROOT, pcs[9]).is_some());
            assert!(cache.borrowed_group(ROOT, pcs[17]).is_none());
        }
    }
    assert!(
        vm.state
            .baseline_jit()
            .unwrap()
            .borrowed_group(ROOT, pcs[17])
            .is_some()
    );
    (vm, pcs)
}

#[cfg(target_arch = "aarch64")]
#[test]
fn later_float_pair_propagates_a_wider_third_reader_to_the_first_entry() {
    use crate::jit::borrowed_run::execute;
    if !host_supports_native_jit() {
        return;
    }
    let (mut vm, pcs) = warm_late_float_chain();
    let input = row(&mut vm, ROW, 11);
    let s = &mut vm.state;
    let width = s.module.get_function(ROOT).unwrap().register_count;
    s.call_stack.push_frame(ROOT, width, 0, Reg(0)).unwrap();
    s.registers.push_frame(width);
    s.call_stack
        .current_mut()
        .unwrap()
        .parameter_convention_checked = true;
    s.set_reg(Reg(0), input);
    s.set_pc(pcs[1]);
    let count = s.global_instruction_count;
    let refs = s.stats.cbgr_stats.tier0_refs;
    assert!(s.in_test_dispatch(|s| execute(s, ROOT, pcs[1]).unwrap()));
    assert_eq!(s.pc(), pcs[21]);
    assert_eq!(s.global_instruction_count, count + 17);
    assert_eq!(s.stats.cbgr_stats.tier0_refs, refs + 3);
    assert_eq!(s.get_reg(Reg(8)).as_f64(), 11.);
}

#[test]
fn late_reader_conflict_preserves_both_returns_and_stops_before_the_third_ref() {
    use crate::jit::borrowed_run::execute;
    use std::sync::atomic::Ordering;

    if !host_supports_native_jit() {
        return;
    }
    let (mut vm, pcs) = warm_late_float_chain();
    let width = vm.state.module.get_function(ROOT).unwrap().register_count;
    let base = vm
        .state
        .call_stack
        .push_frame(ROOT, width, 0, Reg(0))
        .unwrap();
    vm.state.registers.push_frame(width);
    vm.state
        .call_stack
        .current_mut()
        .unwrap()
        .parameter_convention_checked = true;

    // R8 belongs only to C. R11 is disjoint from the entire chain.
    // Change the receiver on each entry so old returns cannot satisfy the check.
    for (x, slot) in [(11, 11), (12, 8), (13, 11)] {
        let input = row(&mut vm, ROW, x);
        let s = &mut vm.state;
        s.set_reg(Reg(0), input);
        for reg in (4..=11).map(Reg).chain([super::tests::TEMP, ARG]) {
            s.set_reg(reg, Value::unit());
        }
        s.set_pc(pcs[1]);
        let count = s.global_instruction_count;
        let refs = s.stats.cbgr_stats.tier0_refs;
        let cache = s.baseline_jit().unwrap();
        let returned = cache.live_frame_exits().returned;
        let transfers = |cache: &crate::jit::JitCache| {
            cache
                .borrowed_group(ROOT, pcs[9])
                .unwrap()
                .transfer_attempts
                .load(Ordering::Relaxed)
        };
        let before = transfers(cache);
        #[cfg(feature = "dispatch_samples")]
        let logical = cache.function_exit_breakdown().unwrap();
        #[cfg(target_arch = "aarch64")]
        let pairs = cache.borrowed_group(ROOT, pcs[1]).unwrap().paired_attempts();
        s.in_test_dispatch(|s| {
            s.with_sealed_test_list(Reg(slot), |s| {
                assert!(execute(s, ROOT, pcs[1]).unwrap());
            })
        });
        // Dispatch already charged Ref A. A, its edge, B and its edge cost
        // 3 + 3 + 4 + 3. No charge or transfer to C on a sealed conflict.
        let third = u64::from(slot != 8);
        assert_eq!(s.pc(), pcs[if slot == 8 { 17 } else { 21 }]);
        assert_eq!(s.global_instruction_count - count, 13 + 4 * third);
        assert_eq!(s.stats.cbgr_stats.tier0_refs - refs, 2 + third);
        let cache = s.baseline_jit().unwrap();
        assert_eq!(cache.live_frame_exits().returned - returned, 2 + third);
        assert_eq!(transfers(cache) - before, third);
        #[cfg(feature = "dispatch_samples")]
        {
            // C is unpaired and counted only on publication.
            let paired = u64::from(cfg!(target_arch = "aarch64"));
            let after = cache.function_exit_breakdown().unwrap();
            assert_eq!(after.ordinary, logical.ordinary);
            assert_eq!(after.pair_first - logical.pair_first, paired);
            assert_eq!(after.pair_second - logical.pair_second, paired);
            assert_eq!(after.readers - logical.readers, 2 * (1 - paired) + third);
        }
        #[cfg(target_arch = "aarch64")]
        assert_eq!(
            cache.borrowed_group(ROOT, pcs[1]).unwrap().paired_attempts(),
            pairs + 1
        );
        assert_eq!(s.get_reg(Reg(0)).bits(), input.bits());
        let loan = s.get_reg(ARG);
        assert!(loan.is_cbgr_regref() && !loan.cbgr_regref_is_mut());
        assert_eq!(loan.cbgr_regref_abs(), base);
        assert_eq!(
            loan.cbgr_regref_generation(),
            s.registers.get_generation(base)
        );
        for reg in [Reg(4), Reg(5), super::tests::TEMP] {
            assert_eq!(s.get_reg(reg).as_f64(), x as f64);
        }
        for (constant, test, expected) in [(6, 7, 0.), (9, 10, 4.)] {
            assert_eq!(
                s.get_reg(Reg(constant)).bits(),
                Value::from_f64(expected).bits()
            );
            assert_eq!(s.get_reg(Reg(test)).bits(), Value::from_bool(true).bits());
        }
        if slot != 8 {
            assert_eq!(s.get_reg(Reg(8)).as_f64(), x as f64);
        }
    }
    vm.state.call_stack.pop_frame().unwrap();
    vm.state.registers.pop_frame(base);
}

#[test]
fn three_reader_windows_commit_two_edges_or_stop_at_the_first_unpaid_ref() {
    use crate::jit::{NATIVE_FUEL, borrowed_run::execute};
    if !host_supports_native_jit() {
        return;
    }
    let exact = u64::MAX - NATIVE_FUEL;
    for widths in [[2, 8, 48], [2, 48, 4], [32, 2, 8]] {
        let (bytes, pcs) = three_windows(widths);
        let mut vm = machine(&bytes, JitPolicy::AllowNative);
        let mut ordinary = machine(&bytes, JitPolicy::Disabled);
        for x in [3, 4, 5, 0, -1, 7] {
            for target in [&mut ordinary, &mut vm] {
                let owner = row(target, ROW, x);
                let refs = target.state.stats.cbgr_stats.tier0_refs;
                let out = target.execute_function_with_args(ROOT, &[owner]).unwrap();
                let (expected, loans) = match x {
                    0 => (0, 1),
                    -1 => (0, 2),
                    _ => (12 / (x - 1), 3),
                };
                assert_eq!(out.try_as_i64(), Some(expected));
                assert_eq!(target.state.stats.cbgr_stats.tier0_refs, refs + loans);
            }
        }
        let width = vm.state.module.get_function(ROOT).unwrap().register_count;
        let base = vm
            .state
            .call_stack
            .push_frame(ROOT, width, 0, Reg(0))
            .unwrap();
        vm.state.registers.push_frame(width);
        vm.state
            .call_stack
            .current_mut()
            .unwrap()
            .parameter_convention_checked = true;
        // The initial Ref is charged. The two successful edges consume
        // 3+3+4+3 steps before the last Ref. Its four steps must all fit.
        for (x, charged, stop, steps, loans) in [
            (3, 10, 21, 17, 3_u64),     // all three entries in one execute
            (0, 10, 5, 3, 1),           // first edge declined
            (-1, 10, 13, 10, 2),        // second edge declined
            (1, 10, 17, 13, 2),         // third reader divides by zero
            (3, exact - 17, 17, 13, 2), // decline at final admission
            (3, exact - 18, 21, 17, 3),
            (7, 10, 21, 17, 3), // fresh receiver after refusals
        ] {
            let input = row(&mut vm, ROW, x);
            let s = &mut vm.state;
            s.set_reg(Reg(0), input);
            for reg in (4..=10).map(Reg).chain([super::tests::TEMP, ARG]) {
                s.set_reg(reg, Value::unit());
            }
            s.set_pc(pcs[1]);
            s.global_instruction_count = charged;
            let refs = s.stats.cbgr_stats.tier0_refs;
            let cache = s.baseline_jit().unwrap();
            let before = cache.live_frame_exits().returned;
            #[cfg(feature = "dispatch_samples")]
            let transfers = cache.borrowed_window_transfers();
            assert!(s.in_test_dispatch(|s| execute(s, ROOT, pcs[1]).unwrap()));
            assert_eq!(
                s.pc(),
                pcs[stop],
                "x={x} charged={charged} widths={widths:?}"
            );
            assert_eq!(s.global_instruction_count, charged + steps);
            assert_eq!(s.stats.cbgr_stats.tier0_refs, refs + loans);
            let cache = s.baseline_jit().unwrap();
            assert_eq!(cache.live_frame_exits().returned, before + loans);
            #[cfg(feature = "dispatch_samples")]
            assert_eq!(cache.borrowed_window_transfers(), transfers + loans - 1);
            assert_eq!(s.get_reg(Reg(0)).bits(), input.bits());
            let loan = s.get_reg(ARG);
            assert!(loan.is_cbgr_regref() && !loan.cbgr_regref_is_mut());
            assert_eq!(loan.cbgr_regref_abs(), base);
            assert_eq!(
                loan.cbgr_regref_generation(),
                s.registers.get_generation(base)
            );
            let results = [
                Some(x),
                (loans >= 2).then_some(x + 1),
                (loans == 3).then(|| 12 / (x - 1)),
            ];
            for (reg, value) in [Reg(4), Reg(5), Reg(8)].into_iter().zip(results) {
                let expected = value.map_or_else(Value::unit, Value::from_i64);
                assert_eq!(s.get_reg(reg).bits(), expected.bits());
            }
            assert_eq!(
                s.get_reg(super::tests::TEMP).try_as_i64(),
                results[loans as usize - 1]
            );
            for (zero, test, committed) in [(6, 7, stop >= 9), (9, 10, stop >= 17)] {
                if committed {
                    assert_eq!(s.get_reg(Reg(zero)).try_as_i64(), Some(0));
                    assert_eq!(s.get_reg(Reg(test)).bits(), Value::from_bool(true).bits());
                } else {
                    assert!(s.get_reg(Reg(zero)).is_unit() && s.get_reg(Reg(test)).is_unit());
                }
            }
        }
        vm.state.call_stack.pop_frame().unwrap();
        vm.state.registers.pop_frame(base);
        assert_eq!(hits(&vm), (0, 0));
    }
}

// Keep the physical branch and view order visible in the guest wire.
fn float_suffix_image() -> (verum_common::List<u8>, [u32; 14]) {
    float_suffix_program(false)
}

#[rustfmt::skip]
fn float_suffix_program(looping: bool) -> (verum_common::List<u8>, [u32; 14]) {
    use super::tests::group;
    use crate::{
        instruction::{BinaryFloatOp, CompareOp},
        module::Constant,
        types::{FieldDescriptor, TypeRef},
    };
    let mut ops = verum_common::List::from_iter([I::Nop]);
    ops.extend(group(EXTRA_READER, Reg(4)));
    ops.extend([
        I::LoadK { dst: Reg(6), const_id: 0 },
        I::CmpF { op: CompareOp::Gt, dst: Reg(7), a: Reg(4), b: Reg(6) },
        I::JmpIf { cond: Reg(7), offset: 2 },
        I::Ret { value: Reg(4) },
    ]);
    ops.extend(group(WRAPPER, Reg(5)));
    ops.push(I::Ret { value: Reg(5) });

    // The original scalar field belongs to the unused LEAF fixture.
    // A reads left[0]. B needs the same prefix, then right[1].
    let mut both = verum_common::List::from_iter([
        I::GetF { dst: Reg(1), obj: Reg(0), field_idx: 1 },
        I::LoadI { dst: Reg(2), value: 0 },
        I::GetE { dst: Reg(3), arr: Reg(1), idx: Reg(2) },
    ]);
    let mut first = both.clone();
    if looping {
        // Reg(2) is still the zero index used by GetE.
        first.extend([
            I::LoadI { dst: Reg(4), value: 3 },
            I::JmpCmp { op: CompareOp::Ge, a: Reg(2), b: Reg(4), offset: 3 },
            I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(2), src: Reg(2) },
            I::Jmp { offset: -2 },
        ]);
    }
    first.push(I::Ret { value: Reg(3) });
    both.extend([
        I::GetF { dst: Reg(4), obj: Reg(0), field_idx: 2 },
        I::LoadI { dst: Reg(5), value: 1 },
        I::GetE { dst: Reg(6), arr: Reg(4), idx: Reg(5) },
        I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(3), a: Reg(3), b: Reg(6) },
        I::Ret { value: Reg(3) },
    ]);
    let mut m = module(&ops, Mutability::Immutable, &both, 7);
    assert_eq!(m.add_constant(Constant::Float(0.0)).0, 0);
    for name in ["left", "right"] {
        let name = m.intern_string(name);
        let ty = TypeRef::Array {
            element: verum_common::Heap::new(TypeRef::Concrete(TypeId::FLOAT)),
            length: 2,
        };
        let fields = &mut m.types[0].fields;
        fields.push(FieldDescriptor {
            name, offset: (fields.len() * size_of::<Value>()) as u32,
            type_ref: ty.clone(), declaration_type: Some(ty), ..Default::default()
        });
    }
    for id in [ROOT, WRAPPER] {
        m.functions[id.0 as usize].return_type = TypeRef::Concrete(TypeId::FLOAT);
    }
    encode_extra_reader(m, WRAPPER, if looping { 5 } else { 4 }, &first)
}

fn float_suffix_owner(vm: &mut Interpreter, x: f64, n: usize) -> Value {
    let left = vm.alloc_list(&[x, 17.0].map(Value::from_f64)).unwrap();
    let values = [23.0, 5.0, 47.0].map(Value::from_f64);
    let right = vm.alloc_list(&values[..n]).unwrap();
    let fields = [Value::from_i64(41), left, right];
    let obj = vm
        .state
        .heap
        .alloc_with_init(ROW, size_of_val(&fields), |bytes| {
            for (slot, v) in bytes.chunks_exact_mut(size_of::<Value>()).zip(fields) {
                slot.copy_from_slice(&v.bits().to_ne_bytes());
            }
        })
        .unwrap();
    Value::from_ptr(obj.as_ptr())
}

#[test]
fn float_reader_checks_the_third_view_only_on_the_taken_edge() {
    use crate::{
        interpreter::dispatch_loop_table,
        jit::{
            JitSlot,
            borrowed_run::execute,
            verify::{ArrayElemKind, ViewKind},
        },
    };
    if !host_supports_native_jit() {
        return;
    }
    let (bytes, pcs) = float_suffix_image();
    let mut vm = machine(&bytes, JitPolicy::AllowNative);
    for x in [1.5, 2.5, 3.5] {
        let input = float_suffix_owner(&mut vm, x, 2);
        let value = vm.execute_function_with_args(ROOT, &[input]).unwrap();
        assert_eq!(value.as_f64(), x + 5.0);
    }
    let cache = vm.state.baseline_jit().unwrap();
    for (id, count) in [(EXTRA_READER, 2), (WRAPPER, 3)] {
        let JitSlot::Compiled(entry) = &cache.slots[id.0 as usize] else {
            panic!("reader")
        };
        let views = entry.view_params();
        assert_eq!(views.len(), count);
        for (i, view) in views.iter().enumerate().skip(1) {
            assert!(matches!(view.kind, ViewKind::RecordFieldArray {
                owner_view_idx: 0, field_idx, fixed_len: Some(2), elem: ArrayElemKind::Float,
            } if usize::from(field_idx) == i));
        }
    }

    // A short right side cannot supply index 1. A long one can, but
    // its extent must still force a return to the unpaid second Ref.
    let width = vm.state.module.get_function(ROOT).unwrap().register_count;
    for (x, n, stop, steps) in [
        (4.5, 2, 13, 10), // both readers
        (-2.5, 1, 5, 3),  // A only
        (6.5, 3, 9, 6),   // valid index, wrong extent
        (2.5, 1, 9, 6),   // same short field, taken edge
    ] {
        let input = float_suffix_owner(&mut vm, x, n);
        let s = &mut vm.state;
        s.call_stack.push_frame(ROOT, width, 0, Reg(0)).unwrap();
        s.registers.push_frame(width);
        s.call_stack
            .current_mut()
            .unwrap()
            .parameter_convention_checked = true;
        s.set_reg(Reg(0), input);
        s.set_reg(Reg(5), Value::unit());
        s.set_reg(Reg(7), Value::unit());
        #[cfg(feature = "dispatch_samples")]
        let logical = s.baseline_jit().unwrap().function_exit_breakdown().unwrap();
        s.set_pc(pcs[1]);
        #[cfg(target_arch = "aarch64")]
        let progress = |state: &crate::interpreter::InterpreterState| {
            let cache = state.baseline_jit().unwrap();
            let g = cache.borrowed_group(ROOT, pcs[1]).unwrap();
            (g.paired_attempts(), g.suffix_attempts())
        };
        #[cfg(target_arch = "aarch64")]
        let (inputs, projections) = progress(s);
        #[cfg(feature = "dispatch_samples")]
        let physical = s.baseline_jit().unwrap().native_window_returns();
        let count = s.global_instruction_count;
        let refs = s.stats.cbgr_stats.tier0_refs;
        assert!(s.in_test_dispatch(|s| execute(s, ROOT, pcs[1]).unwrap()));
        #[cfg(target_arch = "aarch64")]
        assert_eq!(progress(s), (inputs + 1, projections + u64::from(x > 0.0)));
        assert_eq!(s.pc(), pcs[stop]);
        assert_eq!(s.global_instruction_count, count + steps);
        let published = u64::from(stop == 13);
        #[cfg(feature = "dispatch_samples")]
        {
            // The optional suffix callback never returns the native window.
            // The two independent entries on x86 return separately.
            let paired = u64::from(cfg!(target_arch = "aarch64"));
            let separate = (1 - paired) * (1 + published);
            let after = s.baseline_jit().unwrap().native_window_returns();
            assert_eq!(after.pairs - physical.pairs, paired);
            assert_eq!(after.readers - physical.readers, separate);
            assert_eq!(after.total() - physical.total(), paired + separate);
        }
        assert_eq!(s.stats.cbgr_stats.tier0_refs - refs, 1 + published);
        assert_eq!(s.get_reg(Reg(4)).bits(), Value::from_f64(x).bits());
        let test = if stop == 5 {
            Value::unit()
        } else {
            Value::from_bool(true)
        };
        let b = if stop == 13 {
            Value::from_f64(x + 5.0)
        } else {
            Value::unit()
        };
        assert_eq!(s.get_reg(Reg(7)), test);
        assert_eq!(s.get_reg(Reg(5)), b);
        #[cfg(feature = "dispatch_samples")]
        {
            // Neither declining the arm nor rejecting its extra view publishes B.
            let paired = u64::from(cfg!(target_arch = "aarch64"));
            let after = s.baseline_jit().unwrap().function_exit_breakdown().unwrap();
            assert_eq!(after.ordinary, logical.ordinary);
            assert_eq!(after.pair_first - logical.pair_first, paired);
            assert_eq!(after.pair_second - logical.pair_second, paired * published);
            assert_eq!(after.readers - logical.readers, (1 - paired) * (1 + published));
        }
        let result = dispatch_loop_table(s);
        if x > 0.0 && n == 1 {
            assert!(matches!(
                result,
                Err(InterpreterError::IndexOutOfBounds {
                    index: 1,
                    length: 1
                })
            ));
            assert_eq!(s.call_stack.current().unwrap().function, WRAPPER);
        } else {
            let expected = if x > 0.0 { x + 5.0 } else { x };
            assert_eq!(result.unwrap().as_f64(), expected);
        }
        assert_eq!(s.stats.cbgr_stats.tier0_refs - refs, 1 + u64::from(x > 0.0));
    }
}

#[cfg(target_arch = "aarch64")]
#[test]
fn reader_pair_charges_actual_head_backedges_before_an_unpaid_suffix() {
    use crate::jit::borrowed_run::execute;

    if !host_supports_native_jit() {
        return;
    }
    let (bytes, pcs) = float_suffix_program(true);
    let mut vm = machine(&bytes, JitPolicy::AllowNative);
    for x in [1.5, 2.5, 3.5] {
        let arg = float_suffix_owner(&mut vm, x, 2);
        let result = vm.execute_function_with_args(ROOT, &[arg]).unwrap();
        assert_eq!(result.as_f64(), x + 5.0);
    }
    let width = vm.state.module.get_function(ROOT).unwrap().register_count;
    let base = vm.state.call_stack.push_frame(ROOT, width, 0, Reg(0)).unwrap();
    vm.state.registers.push_frame(width);
    vm.state.call_stack.current_mut().unwrap().parameter_convention_checked = true;
    // Three backedges belong to A even when B never runs. A stale input,
    // a scalar stop or a short right projection cannot lend fuel to B.
    for (x, n, stop, due, refs) in [
        (2.5, 2, 13, 13, 2),
        (-1.5, 1, 5, 6, 1),
        (6.5, 1, 9, 9, 1),
        (4.5, 2, 13, 13, 2),
    ] {
        let input = float_suffix_owner(&mut vm, x, n);
        let s = &mut vm.state;
        s.registers.bump_generation(base);
        let stamp = s.registers.get_generation(base);
        s.set_reg(Reg(0), input);
        s.set_reg(Reg(5), Value::unit());
        s.set_pc(pcs[1]);
        let attempts = |s: &crate::interpreter::InterpreterState| {
            let g = s.baseline_jit().unwrap().borrowed_group(ROOT, pcs[1]).unwrap();
            (g.paired_attempts(), g.suffix_attempts())
        };
        let pair = attempts(s);
        let before = s.global_instruction_count;
        let loans = s.stats.cbgr_stats.tier0_refs;
        s.in_test_dispatch(|s| {
            s.with_sealed_test_list(Reg(9), |s| {
                assert!(execute(s, ROOT, pcs[1]).unwrap());
            });
        });
        assert_eq!(attempts(s), (pair.0 + 1, pair.1 + u64::from(x > 0.0)));
        assert_eq!((s.pc(), s.global_instruction_count), (pcs[stop], before + due));
        assert_eq!(s.stats.cbgr_stats.tier0_refs, loans + refs);
        assert_eq!(s.get_reg(Reg(0)).bits(), input.bits());
        let loan = s.get_reg(ARG);
        assert!(loan.is_cbgr_regref() && !loan.cbgr_regref_is_mut());
        assert_eq!(loan.cbgr_regref_generation(), stamp);
        assert_eq!(s.get_reg(Reg(4)).as_f64(), x);
        if refs == 2 {
            assert_eq!(s.get_reg(Reg(5)).as_f64(), x + 5.0);
        } else {
            assert!(s.get_reg(Reg(5)).is_unit());
        }
    }
}

#[test]
fn reader_pair_proves_intervening_writes_against_the_live_list() {
    use crate::jit::{NATIVE_FUEL, borrowed_run::execute};

    if !host_supports_native_jit() {
        return;
    }
    let (bytes, pcs) = float_suffix_image();
    let mut vm = machine(&bytes, JitPolicy::AllowNative);
    for x in [1.5, 2.5, 3.5] {
        let arg = float_suffix_owner(&mut vm, x, 2);
        assert_eq!(
            vm.execute_function_with_args(ROOT, &[arg])
                .unwrap()
                .as_f64(),
            x + 5.0
        );
    }
    let input = float_suffix_owner(&mut vm, 6.5, 2);
    let s = &mut vm.state;
    let width = s.module.get_function(ROOT).unwrap().register_count;
    s.call_stack.push_frame(ROOT, width, 0, Reg(0)).unwrap();
    s.registers.push_frame(width);
    s.call_stack
        .current_mut()
        .unwrap()
        .parameter_convention_checked = true;
    s.set_reg(Reg(0), input);
    let exact = u64::MAX - NATIVE_FUEL;
    // A's three pending wire operations, the three-instruction edge and
    // four instructions for B. A's loop allowance is reserved before A.
    let limit = exact - NATIVE_FUEL - 10;
    for (slot, stop, steps, loans, count) in [
        (9, 13, 10, 2, limit - 1), // final possible pair
        (4, 1, 0, 0, 40), // A result
        (6, 5, 3, 1, 50), // intervening LoadK
        (7, 5, 3, 1, 60), // intervening CmpF
        (5, 9, 6, 1, 70), // B result
        (9, 13, 10, 2, limit), // separate entries, actual charge still fits
        (9, 13, 10, 2, exact - 11),
        (9, 9, 6, 1, exact - 10), // B must not publish
        (9, 13, 10, 2, 80), // no cached grant or refusal
    ] {
        for r in [4, 5, 6, 7, 9] {
            s.set_reg(Reg(r), Value::unit());
        }
        s.set_pc(pcs[1]);
        s.global_instruction_count = count;
        let refs = s.stats.cbgr_stats.tier0_refs;
        #[cfg(target_arch = "aarch64")]
        let attempts = |s: &crate::interpreter::InterpreterState| {
            let group = s
                .baseline_jit()
                .unwrap()
                .borrowed_group(ROOT, pcs[1])
                .unwrap();
            (group.paired_attempts(), group.suffix_attempts())
        };
        #[cfg(target_arch = "aarch64")]
        let before = attempts(s);
        s.in_test_dispatch(|s| {
            s.with_sealed_test_list(Reg(slot), |s| {
                assert_eq!(execute(s, ROOT, pcs[1]).unwrap(), stop != 1);
            })
        });
        assert_eq!(s.pc(), pcs[stop], "owner R{slot}");
        assert_eq!(s.global_instruction_count - count, steps);
        assert_eq!(s.stats.cbgr_stats.tier0_refs - refs, loans);
        #[cfg(target_arch = "aarch64")]
        {
            let admitted = u64::from(slot == 9 && count < limit);
            assert_eq!(attempts(s), (before.0 + admitted, before.1 + admitted));
        }
        if stop >= 5 {
            assert_eq!(s.get_reg(Reg(4)).as_f64(), 6.5);
        }
        if stop == 13 {
            assert_eq!(s.get_reg(Reg(5)).as_f64(), 11.5);
        } else if slot != 5 {
            assert!(s.get_reg(Reg(5)).is_unit());
        }
    }
}

#[test]
fn warm_float_edge_obeys_the_same_live_stops_as_disabled_dispatch() {
    use super::tests::TEMP;
    use crate::interpreter::dispatch_loop_table;
    if !host_supports_native_jit() {
        return;
    }
    let (bytes, pcs) = float_suffix_image();
    let mut slow = machine(&bytes, JitPolicy::Disabled);
    let mut fast = machine(&bytes, JitPolicy::AllowNative);
    for vm in [&mut slow, &mut fast] {
        for x in [1.5, 2.5, 3.5] {
            let input = float_suffix_owner(vm, x, 2);
            let value = vm.execute_function_with_args(ROOT, &[input]).unwrap();
            assert_eq!(value.as_f64(), x + 5.0);
        }
    }
    let cache = fast.state.baseline_jit().unwrap();
    for pc in [pcs[1], pcs[9]] {
        assert!(cache.borrowed_group(ROOT, pc).is_some());
    }

    // Nop, Ref, Mov precede Call A. Then Call, four child instructions,
    // Mov, LoadK and CmpF reach the branch. One more step selects its arm.
    for (budget, stop, x) in [(3, 3, 4.5), (11, 7, 6.5), (12, 9, 7.5), (12, 8, -2.5)] {
        let snapshot = |vm: &mut Interpreter| {
            let input = float_suffix_owner(vm, x, 2);
            // Warm-up and previous resumptions can cost different amounts.
            let limit = vm.state.global_instruction_count + budget;
            let refs = vm.state.stats.cbgr_stats.tier0_refs;
            vm.state.config.max_instructions = limit;
            let result = vm.execute_function_with_args(ROOT, &[input]);
            assert!(matches!(result,
                Err(InterpreterError::InstructionLimitExceeded { count, limit: cap })
                if cap == limit && count == limit + 1
            ));
            let s = &mut vm.state;
            assert_eq!(s.call_stack.depth(), 1);
            let frame = s.call_stack.current().unwrap();
            assert_eq!((frame.function, frame.pc), (ROOT, pcs[stop]));
            assert_eq!(s.stats.cbgr_stats.tier0_refs - refs, 1);
            assert_eq!(s.get_reg(Reg(0)).bits(), input.bits());
            let loan = s.get_reg(ARG);
            assert!(loan.is_cbgr_regref() && !loan.cbgr_regref_is_mut());
            assert_eq!(loan.cbgr_regref_abs(), frame.reg_base);
            assert_eq!(
                loan.cbgr_regref_generation(),
                s.registers.get_generation(frame.reg_base)
            );
            let slots = [TEMP, ARG, Reg(4), Reg(5), Reg(6), Reg(7)].map(|r| {
                let slot = frame.reg_base + u32::from(r.0);
                (s.get_reg(r).bits(), s.registers.get_generation_epoch(slot))
            });
            s.config.max_instructions = 0;
            let resumed = dispatch_loop_table(s).unwrap();
            assert_eq!(resumed.as_f64(), if x > 0.0 { x + 5.0 } else { x });
            assert_eq!(s.stats.cbgr_stats.tier0_refs - refs, 1 + u64::from(x > 0.0));
            assert!(s.call_stack.is_empty());
            slots
        };
        assert_eq!(snapshot(&mut fast), snapshot(&mut slow), "budget {budget}");
    }
}

#[test]
fn first_reader_deopt_replays_the_parent_then_reenters_the_warm_pair() {
    if !host_supports_native_jit() {
        return;
    }
    let (bytes, pcs) = float_suffix_image();
    let mut fast = machine(&bytes, JitPolicy::AllowNative);
    let mut slow = machine(&bytes, JitPolicy::Disabled);
    for x in [1.5, 2.5, 3.5] {
        let input = float_suffix_owner(&mut fast, x, 2);
        let value = fast.execute_function_with_args(ROOT, &[input]).unwrap();
        assert_eq!(value.as_f64(), x + 5.0);
    }

    // Both views of A are valid. Its GetE rejects a boxed quiet NaN
    // before the native predicate. Tier 0 must preserve the payload and
    // take the false arm, even with a too-short array behind B.
    let nan = f64::from_bits(0x7fff_0000_0000_0042);
    assert!(
        [nan, -nan]
            .into_iter()
            .all(|x| Value::from_f64(x).is_nan_float())
    );
    assert!(
        fast.state
            .baseline_jit()
            .unwrap()
            .borrowed_group(ROOT, pcs[1])
            .is_some()
    );
    #[cfg(target_arch = "aarch64")]
    let progress = |vm: &Interpreter| {
        let cache = vm.state.baseline_jit().unwrap();
        let group = cache.borrowed_group(ROOT, pcs[1]).unwrap();
        (group.paired_attempts(), group.suffix_attempts())
    };
    for x in [nan, 6.5, -nan, 8.5] {
        let taken = u64::from(!x.is_nan());
        let run = |vm: &mut Interpreter| {
            let input = float_suffix_owner(vm, x, 1 + taken as usize);
            let refs = vm.state.stats.cbgr_stats.tier0_refs;
            let result = vm.execute_function_with_args(ROOT, &[input]).unwrap();
            assert!(vm.state.call_stack.is_empty());
            assert_eq!(vm.state.stats.cbgr_stats.tier0_refs - refs, 1 + taken);
            result.bits()
        };
        let expected = run(&mut slow);
        assert_eq!(
            expected,
            Value::from_f64(if x.is_nan() { x } else { x + 5.0 }).bits()
        );
        let cache = fast.state.baseline_jit().unwrap();
        let returned = cache.live_frame_exits().returned;
        #[cfg(target_arch = "aarch64")]
        let before = progress(&fast);
        assert_eq!(run(&mut fast), expected);
        let cache = fast.state.baseline_jit().unwrap();
        assert_eq!(cache.live_frame_exits().returned - returned, 2 * taken);
        #[cfg(target_arch = "aarch64")]
        assert_eq!(progress(&fast), (before.0 + 1, before.1 + taken));
    }
}

#[test]
fn a_short_reader_invalidates_the_discarded_suffix_before_the_next_projection() {
    use crate::{
        interpreter::dispatch_table::handlers::borrowed_receiver,
        jit::{JitSlot, borrowed_run::execute, verify::ViewKind},
        types::{FieldDescriptor, TypeRef},
    };
    if !host_supports_native_jit() {
        return;
    }
    // One record, two equally shaped arrays. The middle reader takes
    // only the root. A previous width of two cannot validate slot 1.
    let project = |field_idx| {
        [
            I::GetF {
                dst: Reg(1),
                obj: Reg(0),
                field_idx,
            },
            I::LoadI {
                dst: Reg(2),
                value: 0,
            },
            I::GetE {
                dst: Reg(3),
                arr: Reg(1),
                idx: Reg(2),
            },
            I::Ret { value: Reg(3) },
        ]
    };
    let ops = three_reader_ops(EXTRA_READER, LEAF);
    let mut m = module(&ops, Mutability::Immutable, &project(2), 4);
    for name in ["left", "right"] {
        let name = m.intern_string(name);
        let ty = TypeRef::Array {
            element: verum_common::Heap::new(TypeRef::Concrete(TypeId::INT)),
            length: 1,
        };
        let fields = &mut m.types[0].fields;
        fields.push(FieldDescriptor {
            name,
            offset: (fields.len() * size_of::<Value>()) as u32,
            type_ref: ty.clone(),
            declaration_type: Some(ty),
            ..Default::default()
        });
    }
    let (bytes, pcs) = encode_three_windows(m, 4, &project(1));
    let owner = |vm: &mut Interpreter, right: Value| {
        let left = vm.alloc_list(&[Value::from_i64(11)]).unwrap();
        let fields = [Value::from_i64(23), left, right];
        let obj = vm
            .state
            .heap
            .alloc_with_init(ROW, size_of_val(&fields), |bytes| {
                for (slot, value) in bytes.chunks_exact_mut(size_of::<Value>()).zip(fields) {
                    slot.copy_from_slice(&value.bits().to_ne_bytes());
                }
            })
            .unwrap();
        Value::from_ptr(obj.as_ptr())
    };
    let mut vm = machine(&bytes, JitPolicy::AllowNative);
    for n in [31, 37, 41] {
        let right = vm.alloc_list(&[Value::from_i64(n)]).unwrap();
        let input = owner(&mut vm, right);
        assert_eq!(
            vm.execute_function_with_args(ROOT, &[input])
                .unwrap()
                .try_as_i64(),
            Some(n)
        );
    }
    let cache = vm.state.baseline_jit().unwrap();
    for (callee, field) in [(EXTRA_READER, Some(1)), (LEAF, None), (WRAPPER, Some(2))] {
        let JitSlot::Compiled(entry) = &cache.slots[callee.0 as usize] else {
            panic!("expected a compiled reader");
        };
        assert_eq!(entry.view_params().len(), 1 + usize::from(field.is_some()));
        if let Some(index) = field {
            assert!(
                matches!(entry.view_params()[1].kind, ViewKind::RecordFieldArray {
                field_idx, fixed_len: Some(1), ..
            } if field_idx == index)
            );
        }
    }

    let width = vm.state.module.get_function(ROOT).unwrap().register_count;
    let base = vm
        .state
        .call_stack
        .push_frame(ROOT, width, 0, Reg(0))
        .unwrap();
    vm.state.registers.push_frame(width);
    vm.state
        .call_stack
        .current_mut()
        .unwrap()
        .parameter_convention_checked = true;
    for (n, length, indirect) in [
        (43, 1, false),
        (47, 2, false),
        (53, 1, true),
        (59, 1, false),
    ] {
        let values = [n, n + 1].map(Value::from_i64);
        let mut right = vm.alloc_list(&values[..length]).unwrap();
        if indirect {
            // A live CBGR reference is valid data, but an indirect
            // projection is outside this uninterrupted reader ABI.
            vm.state.set_reg(Reg(12), right);
            right = borrowed_receiver(&vm.state, Reg(12)).unwrap().reference;
        }
        let input = owner(&mut vm, right);
        let s = &mut vm.state;
        s.set_reg(Reg(0), input);
        s.set_reg(Reg(8), Value::unit());
        s.set_pc(pcs[1]);
        s.global_instruction_count = 1;
        let before = s.baseline_jit().unwrap().live_frame_exits().returned;
        let loans = s.stats.cbgr_stats.tier0_refs;
        assert!(s.in_test_dispatch(|s| execute(s, ROOT, pcs[1]).unwrap()));
        let valid = length == 1 && !indirect;
        let committed = 2 + u64::from(valid);
        assert_eq!(
            s.baseline_jit().unwrap().live_frame_exits().returned,
            before + committed
        );
        assert_eq!(s.stats.cbgr_stats.tier0_refs, loans + committed);
        assert_eq!(s.get_reg(Reg(4)).try_as_i64(), Some(11));
        assert_eq!(s.get_reg(Reg(5)).try_as_i64(), Some(23));
        if valid {
            assert_eq!((s.pc(), s.global_instruction_count), (pcs[21], 18));
            assert_eq!(s.get_reg(Reg(8)).try_as_i64(), Some(n));
        } else {
            assert_eq!((s.pc(), s.global_instruction_count), (pcs[17], 14));
            assert!(s.get_reg(Reg(8)).is_unit());
        }
    }
    vm.state.call_stack.pop_frame().unwrap();
    vm.state.registers.pop_frame(base);
}

#[test]
fn sixteen_readers_leave_the_last_edge_and_seventeenth_ref_to_dispatch() {
    use super::tests::group;
    use crate::{
        bytecode::decode_instruction, instruction::CompareOp,
        interpreter::dispatch_table::dispatch_loop_table, jit::borrowed_run::execute,
    };
    use std::sync::{Arc, atomic::AtomicBool};

    if !host_supports_native_jit() {
        return;
    }
    let mut ops = verum_common::List::from_iter([I::Nop]);
    for i in 0..16 {
        let result = Reg(4 + i);
        let zero = Reg(40 + i);
        let test = Reg(64 + i);
        ops.extend(group(LEAF, result));
        ops.extend([
            I::LoadI {
                dst: zero,
                value: 0,
            },
            I::CmpI {
                op: CompareOp::Ne,
                dst: test,
                a: result,
                b: zero,
            },
            I::JmpIf {
                cond: test,
                offset: 2,
            },
            I::Ret { value: result },
        ]);
    }
    ops.extend(group(WRAPPER, Reg(20)));
    ops.push(I::Ret { value: Reg(20) });
    let bytes = image_for(&ops);
    let mut vm = machine(&bytes, JitPolicy::AllowNative);
    for n in [3, 4, 5] {
        let input = row(&mut vm, ROW, n);
        let out = vm.execute_function_with_args(ROOT, &[input]).unwrap();
        assert_eq!(out.try_as_i64(), Some(12 / (n - 1)));
    }
    let root = vm.state.module.get_function(ROOT).unwrap();
    let mut cursor = root.bytecode_offset as usize;
    let width = root.register_count;
    let pcs = verum_common::List::from_iter(ops.iter().map(|_| {
        let pc = cursor as u32 - root.bytecode_offset;
        decode_instruction(&vm.state.module.bytecode, &mut cursor).unwrap();
        pc
    }));
    let first = pcs[1];
    let sixteenth = pcs[1 + 15 * 8];
    let unpaid_edge = pcs[1 + 15 * 8 + 4];
    let last_return = *pcs.last().unwrap();

    for cancel in [false, true] {
        let input = row(&mut vm, ROW, 3);
        let s = &mut vm.state;
        s.config.jit_policy = JitPolicy::AllowNative;
        s.config.count_instructions = false;
        s.config.max_instructions = 0;
        let base = s.call_stack.push_frame(ROOT, width, 0, Reg(0)).unwrap();
        s.registers.push_frame(width);
        s.call_stack
            .current_mut()
            .unwrap()
            .parameter_convention_checked = true;
        s.set_reg(Reg(0), input);

        // Rule out a false positive caused by a missing final link.
        s.set_pc(sixteenth);
        s.global_instruction_count = 1;
        assert!(s.in_test_dispatch(|s| execute(s, ROOT, sixteenth).unwrap()));
        assert_eq!((s.pc(), s.global_instruction_count), (last_return, 11));
        assert_eq!(s.get_reg(Reg(20)).try_as_i64(), Some(6));
        for reg in (4..=20).map(Reg).chain([Reg(55), Reg(79)]) {
            s.set_reg(reg, Value::unit());
        }

        // 16 x four wire operations plus 15 x three edge operations.
        // One Ref has been charged. Land exactly before the next poll.
        s.set_pc(first);
        s.global_instruction_count = 147;
        let refs = s.stats.cbgr_stats.tier0_refs;
        let instructions = s.stats.instructions;
        let returned = s.baseline_jit().unwrap().live_frame_exits().returned;
        #[cfg(feature = "dispatch_samples")]
        let transferred = s.baseline_jit().unwrap().borrowed_window_transfers();
        s.config.cancel_flag = Some(Arc::new(AtomicBool::new(false)));
        assert!(!s.in_test_dispatch(|s| execute(s, ROOT, first).unwrap()));
        s.config.cancel_flag = None;
        s.config.count_instructions = true;
        assert!(!s.in_test_dispatch(|s| execute(s, ROOT, first).unwrap()));
        s.config.count_instructions = false;
        assert_eq!((s.pc(), s.global_instruction_count), (first, 147));
        assert_eq!(s.stats.cbgr_stats.tier0_refs, refs);

        assert!(s.in_test_dispatch(|s| execute(s, ROOT, first).unwrap()));
        assert_eq!((s.pc(), s.global_instruction_count), (unpaid_edge, 255));
        assert_eq!(s.stats.cbgr_stats.tier0_refs, refs + 16);
        let cache = s.baseline_jit().unwrap();
        assert_eq!(cache.live_frame_exits().returned, returned + 16);
        #[cfg(feature = "dispatch_samples")]
        assert_eq!(cache.borrowed_window_transfers(), transferred + 15);
        for i in 4..20 {
            assert_eq!(s.get_reg(Reg(i)).try_as_i64(), Some(3));
        }
        for reg in [Reg(20), Reg(55), Reg(79)] {
            assert!(s.get_reg(reg).is_unit());
        }

        s.config.jit_policy = JitPolicy::Disabled;
        s.config.count_instructions = true;
        if cancel {
            s.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
            assert!(matches!(
                dispatch_loop_table(s),
                Err(InterpreterError::InstructionLimitExceeded {
                    count: 256,
                    limit: 0
                })
            ));
            assert_eq!(s.pc(), unpaid_edge);
            assert_eq!(s.stats.instructions, instructions);
            assert_eq!(s.stats.cbgr_stats.tier0_refs, refs + 16);
            assert!(s.get_reg(Reg(55)).is_unit());
            s.call_stack.pop_frame().unwrap();
            s.registers.pop_frame(base);
        } else {
            // Edge + Ref/Mov/Call/Mov + wrapper (5), leaf (2), Ret.
            s.config.max_instructions = 270;
            assert_eq!(dispatch_loop_table(s).unwrap().try_as_i64(), Some(6));
            assert_eq!(s.global_instruction_count, 270);
            assert_eq!(s.stats.instructions, instructions + 15);
            assert_eq!(s.stats.cbgr_stats.tier0_refs, refs + 17);
            assert!(s.call_stack.is_empty());
        }
        assert_eq!(
            s.baseline_jit().unwrap().live_frame_exits().returned,
            returned + 16
        );
    }
}

fn grouped_guard_image(input: Reg) -> (verum_common::List<u8>, [u32; 18]) {
    // Remove only the first guard. A = x and B = x+1 now form one group.
    // A nonzero selected operand admits C on the same record.
    let mut ops = three_reader_ops(LEAF, EXTRA_READER);
    drop(ops.drain(5..9));
    let I::CmpI { a, .. } = &mut ops[10] else {
        unreachable!("expected the remaining scalar guard")
    };
    *a = input;
    let increment = [
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(1),
            src: Reg(1),
        },
        I::Ret { value: Reg(1) },
    ];
    encode_extra_reader(division_module(&ops), LEAF, 2, &increment)
}

#[test]
fn grouped_guard_reads_the_surviving_first_copy_or_the_rebound_temporary() {
    use super::tests::TEMP;
    use crate::{interpreter::dispatch_loop_table, jit::borrowed_run::execute};

    if !host_supports_native_jit() {
        return;
    }
    // The only wire change is the left operand of CmpI. R4 retains A.
    // TEMP held A, then a loan, then B. The false arm always returns B.
    for (input, cases) in [
        (Reg(4), [(-1, 17, -6), (0, 9, 1)]),
        (TEMP, [(-1, 9, 0), (0, 17, -12)]),
    ] {
        let (bytes, pcs) = grouped_guard_image(input);
        let mut vm = machine(&bytes, JitPolicy::AllowNative);
        for x in [3, 4, 5] {
            let owner = row(&mut vm, ROW, x);
            let got = vm.execute_function_with_args(ROOT, &[owner]).unwrap();
            assert_eq!(got.try_as_i64(), Some(12 / (x - 1)));
        }
        let width = vm.state.module.get_function(ROOT).unwrap().register_count;
        for (x, stop, result) in cases {
            let owner = row(&mut vm, ROW, x);
            let s = &mut vm.state;
            s.call_stack.push_frame(ROOT, width, 0, Reg(0)).unwrap();
            s.registers.push_frame(width);
            s.call_stack
                .current_mut()
                .unwrap()
                .parameter_convention_checked = true;
            s.set_reg(Reg(0), owner);
            let taken = stop == 17;
            // Both incoming slots predict the wrong branch if read too early.
            for r in [Reg(4), TEMP] {
                s.set_reg(r, Value::from_i64(if taken { 0 } else { 1 }));
            }
            s.set_reg(Reg(8), Value::unit());
            s.set_pc(pcs[1]);
            let refs = s.stats.cbgr_stats.tier0_refs;
            let count = s.global_instruction_count;
            assert!(s.in_test_dispatch(|s| execute(s, ROOT, pcs[1]).unwrap()));
            assert_eq!(s.pc(), pcs[stop], "input={input:?} x={x}");
            assert_eq!(
                s.global_instruction_count - count,
                if taken { 14 } else { 7 }
            );
            assert_eq!(s.get_reg(Reg(4)).try_as_i64(), Some(x));
            assert_eq!(s.get_reg(Reg(5)).try_as_i64(), Some(x + 1));
            assert_eq!(s.get_reg(TEMP).try_as_i64(), Some(result));
            assert_eq!(s.get_reg(Reg(8)).try_as_i64(), taken.then_some(result));
            assert_eq!(dispatch_loop_table(s).unwrap().try_as_i64(), Some(result));
            assert_eq!(s.stats.cbgr_stats.tier0_refs - refs, 2 + u64::from(taken));
            assert!(s.call_stack.is_empty());
        }
    }
}

#[test]
fn grouped_readers_continue_from_the_second_result_or_stop_at_the_unpaid_boundary() {
    use super::tests::TEMP;
    use crate::jit::borrowed_run::execute;
    use std::sync::atomic::Ordering;

    if !host_supports_native_jit() {
        return;
    }
    let (bytes, pcs) = grouped_guard_image(Reg(5));
    let mut vm = machine(&bytes, JitPolicy::AllowNative);
    for x in [-1, -1, -1, 3, 4, 5] {
        let owner = row(&mut vm, ROW, x);
        let got = vm.execute_function_with_args(ROOT, &[owner]).unwrap();
        assert_eq!(
            got.try_as_i64(),
            Some(if x == -1 { 0 } else { 12 / (x - 1) })
        );
    }
    let transfers = |cache: &crate::jit::JitCache| {
        cache
            .borrowed_group(ROOT, pcs[1])
            .unwrap()
            .transfer_attempts
            .load(Ordering::Relaxed)
    };
    let cache = vm.state.baseline_jit().unwrap();
    assert!(cache.borrowed_group(ROOT, pcs[1]).is_some());
    assert!(cache.borrowed_group(ROOT, pcs[13]).is_some());
    let width = vm.state.module.get_function(ROOT).unwrap().register_count;
    let base = vm
        .state
        .call_stack
        .push_frame(ROOT, width, 0, Reg(0))
        .unwrap();
    vm.state.registers.push_frame(width);
    vm.state
        .call_stack
        .current_mut()
        .unwrap()
        .parameter_convention_checked = true;
    // Only the initial Ref has already been charged. The two calls add
    // seven steps, the taken edge three, and a committed C four more.
    for (x, slot, stop, steps, attempts) in [
        (-1, 11, 9, 7, 0),  // B is zero, even though A is nonzero
        (0, 11, 17, 14, 1), // B is nonzero, even though A is zero
        (3, 10, 9, 7, 0),   // live list conflicts with the scalar comparison
        (3, 8, 13, 10, 0),  // only C conflicts
        (1, 11, 13, 10, 1), // C itself faults
        (4, 11, 17, 14, 1), // no stale refusal or stale receiver
    ] {
        let owner = row(&mut vm, ROW, x);
        let groups = hits(&vm);
        let s = &mut vm.state;
        s.set_reg(Reg(0), owner);
        for r in [Reg(4), Reg(5), Reg(8), Reg(9), Reg(10), Reg(11), ARG, TEMP] {
            s.set_reg(r, Value::unit());
        }
        s.set_pc(pcs[1]);
        let count = s.global_instruction_count;
        let refs = s.stats.cbgr_stats.tier0_refs;
        let cache = s.baseline_jit().unwrap();
        let before = transfers(cache);
        let exits = cache.live_frame_exits().returned;
        s.in_test_dispatch(|s| {
            s.with_sealed_test_list(Reg(slot), |s| {
                assert!(execute(s, ROOT, pcs[1]).unwrap());
            })
        });
        let last = (stop == 17).then(|| 12 / (x - 1));
        let committed = u64::from(last.is_some());
        assert_eq!(s.pc(), pcs[stop], "x={x} slot={slot}");
        assert_eq!(s.global_instruction_count - count, steps);
        assert_eq!(s.stats.cbgr_stats.tier0_refs - refs, 2 + committed);
        let cache = s.baseline_jit().unwrap();
        assert_eq!(transfers(cache) - before, attempts);
        assert_eq!(cache.live_frame_exits().returned - exits, 1 + committed);
        assert_eq!(s.get_reg(Reg(0)).bits(), owner.bits());
        let loan = s.get_reg(ARG);
        assert!(loan.is_cbgr_regref() && !loan.cbgr_regref_is_mut());
        assert_eq!(loan.cbgr_regref_abs(), base);
        assert_eq!(
            loan.cbgr_regref_generation(),
            s.registers.get_generation(base)
        );
        assert_eq!(s.get_reg(Reg(4)).try_as_i64(), Some(x));
        assert_eq!(s.get_reg(Reg(5)).try_as_i64(), Some(x + 1));
        assert_eq!(s.get_reg(TEMP).try_as_i64(), Some(last.unwrap_or(x + 1)));
        if slot != 8 {
            assert_eq!(
                s.get_reg(Reg(8)).bits(),
                last.map_or_else(Value::unit, Value::from_i64).bits()
            );
        }
        if stop >= 13 {
            assert_eq!(s.get_reg(Reg(9)).try_as_i64(), Some(0));
            assert_eq!(s.get_reg(Reg(10)).bits(), Value::from_bool(true).bits());
        } else {
            assert!(s.get_reg(Reg(9)).is_unit());
            if slot != 10 {
                assert!(s.get_reg(Reg(10)).is_unit());
            }
        }
        assert_eq!(hits(&vm), (groups.0 + 1, groups.1 + 2));
    }
    vm.state.call_stack.pop_frame().unwrap();
    vm.state.registers.pop_frame(base);
}

#[test]
fn installed_reader_group_survives_refused_arena_extension() {
    if !host_supports_native_jit() {
        return;
    }
    let mut vm = machine(&image(), JitPolicy::AllowNative);
    succeeds(&mut vm, 3);
    succeeds(&mut vm, 4);
    let before = hits(&vm);
    assert!(before.0 > 0);
    let cache = vm.state.baseline_jit.as_mut().unwrap();
    let original = (cache.arena_code_bytes(), cache.arena_mapped_bytes());
    cache.arena.reject_next_install = true;
    // The refused bytes never become an entry. Exercise the already
    // published group on a different receiver and recheck both borrows.
    assert!(cache.arena.allocate_batch(&[&[0; 16], &[0; 16]]).is_err());
    assert!(!cache.arena.reject_next_install);
    assert_eq!((cache.arena_code_bytes(), cache.arena_mapped_bytes()), original);
    succeeds(&mut vm, 7);
    assert_eq!(hits(&vm), (before.0 + 1, before.1 + 2));
    assert_eq!(vm.state.baseline_jit().unwrap().arena_code_bytes(), original.0);
}

#[test]
fn staged_views_accept_a_retained_shared_reference_but_not_a_weaker_abi() {
    use crate::types::{CbgrTier, TypeRef};
    if !host_supports_native_jit() {
        return;
    }
    let ops = [
        I::Nop,
        I::Mov { dst: Reg(11), src: Reg(0) },
        I::Call { dst: Reg(2), func_id: LEAF.0, args: RegRange::new(Reg(11), 1) },
        I::Mov { dst: Reg(12), src: Reg(0) },
        I::Call { dst: Reg(3), func_id: LEAF.0, args: RegRange::new(Reg(12), 1) },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(4), a: Reg(2), b: Reg(3) },
        I::Ret { value: Reg(4) },
    ];
    for tier in [CbgrTier::Tier0, CbgrTier::Tier1] {
        let mut m = division_module(&ops);
        let leaf = &mut m.functions[LEAF.0 as usize];
        let formal = TypeRef::reference(TypeRef::Concrete(ROW), Mutability::Immutable, tier);
        leaf.params[0].type_ref = formal.clone();
        leaf.semantic_params.as_mut().unwrap()[0] = Some(formal);
        m.typed_facts = crate::typed_facts::TypedExecutionFacts::derive_for_module(&m);
        let bytes = crate::serialize::serialize_interpreter_cache(&mut m).unwrap();
        let mut vm = machine(&bytes, JitPolicy::AllowNative);
        for x in [3, 4, 5] {
            let arg = row(&mut vm, ROW, x);
            let refs = vm.state.stats.cbgr_stats.tier0_refs;
            let value = vm.execute_function_with_args(ROOT, &[arg]).unwrap();
            assert_eq!(value.try_as_i64(), Some(2 * x));
            assert_eq!(vm.state.stats.cbgr_stats.tier0_refs, refs);
        }
        assert_eq!(hits(&vm).0 > 0, tier == CbgrTier::Tier0);
    }
}

#[test]
fn staged_shared_calls_keep_raw_owners_and_replay_the_failing_child() {
    if !host_supports_native_jit() {
        return;
    }
    // A value carrier for a semantic shared reference. At the first Call
    // the first Mov has retired, including any effects on the argument slot.
    let ops = [
        I::Nop,
        I::Mov { dst: ARG, src: Reg(0) },
        I::Call { dst: Reg(2), func_id: LEAF.0, args: RegRange::new(ARG, 1) },
        I::Mov { dst: Reg(4), src: Reg(2) },
        I::Mov { dst: Reg(128), src: Reg(0) },
        I::Call { dst: Reg(3), func_id: WRAPPER.0, args: RegRange::new(Reg(128), 1) },
        // A second, independent fault after both results are published.
        I::LoadI { dst: Reg(6), value: 7 },
        I::BinaryI { op: BinaryIntOp::Sub, dst: Reg(6), a: Reg(4), b: Reg(6) },
        I::BinaryI { op: BinaryIntOp::Div, dst: Reg(7), a: Reg(3), b: Reg(6) },
        I::Ret { value: Reg(7) },
    ];
    let bytes = image_for(&ops);
    let pc: u32 = ops[..2].iter().map(|op| {
        crate::bytecode::encode_instruction(op, &mut Default::default()) as u32
    }).sum();
    for fault in [1, 7] {
        let mut tier0 = machine(&bytes, JitPolicy::Disabled);
        let mut native = machine(&bytes, JitPolicy::AllowNative);
        for vm in [&mut tier0, &mut native] {
            for x in [3, 4, 5] {
                let input = row(vm, ROW, x);
                let refs = vm.state.stats.cbgr_stats.tier0_refs;
                let value = vm.execute_function_with_args(ROOT, &[input]).unwrap();
                assert_eq!(value.try_as_i64(), Some(12 / (x - 1) / (x - 7)));
                assert_eq!(vm.state.stats.cbgr_stats.tier0_refs, refs);
            }
        }
        let before = hits(&native);
        assert!(before.0 > 0);
        assert_eq!(before.1, 2 * before.0);
        // An independently entered Call can have a different source with
        // the very same record shape. Reject before executing either child.
        let width = native.state.module.get_function(ROOT).unwrap().register_count;
        native.state.call_stack.push_frame(ROOT, width, 0, Reg(0)).unwrap();
        native.state.registers.push_frame(width);
        native.state.call_stack.current_mut().unwrap().parameter_convention_checked = true;
        let owner = row(&mut native, ROW, 3);
        let other = row(&mut native, ROW, 4);
        native.state.set_reg(Reg(0), owner);
        native.state.set_reg(ARG, other);
        native.state.set_reg(Reg(4), Value::from_i64(-9));
        native.state.call_stack.set_pc(pc + 1);
        let count = native.state.global_instruction_count;
        assert!(!crate::jit::borrowed_run::execute(&mut native.state, ROOT, pc).unwrap());
        assert_eq!(native.state.pc(), pc + 1);
        assert_eq!(native.state.global_instruction_count, count);
        assert_eq!(native.state.get_reg(Reg(4)).try_as_i64(), Some(-9));
        assert_eq!(native.state.get_reg(ARG).bits(), other.bits());
        assert_eq!(hits(&native), before);
        let frame = native.state.call_stack.pop_frame().unwrap();
        native.state.registers.pop_frame(frame.reg_base);

        for vm in [&mut tier0, &mut native] {
            let input = row(vm, ROW, fault);
            let refs = vm.state.stats.cbgr_stats.tier0_refs;
            assert!(matches!(
                vm.execute_function_with_args(ROOT, &[input]),
                Err(InterpreterError::DivisionByZero)
            ));
            let stack = &vm.state.call_stack;
            assert_eq!(stack.current().unwrap().function, if fault == 1 { WRAPPER } else { ROOT });
            assert_eq!(vm.state.stats.cbgr_stats.tier0_refs, refs);
            let caller = stack.iter().next().unwrap();
            let get = |reg| vm.state.registers.get(caller.reg_base, reg);
            assert_eq!(get(ARG).bits(), input.bits());
            assert_eq!(get(Reg(128)).bits(), input.bits());
            assert_eq!(get(Reg(4)).try_as_i64(), Some(fault));
            if fault == 7 {
                assert_eq!(get(Reg(3)).try_as_i64(), Some(2));
            }
        }
        assert_eq!(native.state.call_stack.stack_trace(), tier0.state.call_stack.stack_trace());
        let retired = u64::from(fault == 7);
        assert_eq!(hits(&native), (before.0 + retired, before.1 + 2 * retired));
    }
}

fn staged_consumer_image() -> (verum_common::List<u8>, [u32; 12]) {
    let ops = [
        I::Nop,
        I::LoadI { dst: Reg(12), value: -12 },
        I::Mov { dst: Reg(11), src: Reg(0) },
        I::Call { dst: Reg(2), func_id: LEAF.0, args: RegRange::new(Reg(11), 1) },
        I::Mov { dst: Reg(4), src: Reg(2) },
        I::Mov { dst: Reg(12), src: Reg(0) },
        I::Call { dst: Reg(3), func_id: LEAF.0, args: RegRange::new(Reg(12), 1) },
        I::Mov { dst: Reg(5), src: Reg(3) },
        // A normal consumer reads the carrier of B after the return.
        I::GetF { dst: Reg(13), obj: Reg(12), field_idx: 0 },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(14), a: Reg(4), b: Reg(5) },
        I::BinaryI { op: BinaryIntOp::Add, dst: Reg(15), a: Reg(14), b: Reg(13) },
        I::Ret { value: Reg(15) },
    ];
    let mut cursor = 0;
    let pcs = ops.each_ref().map(|op| {
        let pc = cursor;
        cursor += crate::bytecode::encode_instruction(op, &mut Default::default()) as u32;
        pc
    });
    (image_for(&ops), pcs)
}

#[test]
fn staged_readers_preserve_paid_boundaries_and_the_consumers_argument() {
    use crate::{interpreter::dispatch_loop_table, jit::borrowed_run::execute};
    if !host_supports_native_jit() {
        return;
    }
    let (bytes, pcs) = staged_consumer_image();
    let warm = |policy| {
        let mut vm = machine(&bytes, policy);
        for x in [3, 5, 8] {
            let input = row(&mut vm, ROW, x);
            let result = vm.execute_function_with_args(ROOT, &[input]).unwrap();
            assert_eq!(result.try_as_i64(), Some(3 * x));
        }
        vm
    };
    // Each leaf executes GetF and Ret. Stop before Call A, before the
    // second Mov, before Call B, then before the consumer's GetF.
    for (budget, stop) in [(3, 3), (7, 5), (8, 6), (12, 8)] {
        // Enter each case from the same unmetered, already linked image.
        let mut slow = warm(JitPolicy::Disabled);
        let mut fast = warm(JitPolicy::AllowNative);
        assert!(hits(&fast).0 > 0);
        let snapshot = |vm: &mut Interpreter| {
            let input = row(vm, ROW, 17);
            let limit = vm.state.global_instruction_count + budget;
            let refs = vm.state.stats.cbgr_stats.tier0_refs;
            vm.state.config.max_instructions = limit;
            assert!(matches!(
                vm.execute_function_with_args(ROOT, &[input]),
                Err(InterpreterError::InstructionLimitExceeded { count, limit: cap })
                    if cap == limit && count == limit + 1
            ));
            let s = &mut vm.state;
            let frame = s.call_stack.current().unwrap();
            assert_eq!((s.call_stack.depth(), frame.function, frame.pc), (1, ROOT, pcs[stop]));
            assert_eq!(s.get_reg(Reg(11)).bits(), input.bits());
            if stop < 6 {
                assert_eq!(s.get_reg(Reg(12)).try_as_i64(), Some(-12));
            } else {
                assert_eq!(s.get_reg(Reg(12)).bits(), input.bits());
            }
            if stop >= 5 {
                assert_eq!(s.get_reg(Reg(4)).try_as_i64(), Some(17));
            }
            if stop == 8 {
                assert_eq!(s.get_reg(Reg(5)).try_as_i64(), Some(17));
            }
            let generations = [0, 2, 3, 4, 5, 11, 12, 13].map(|r| {
                s.registers.get_generation_epoch(frame.reg_base + r)
            });
            s.config.max_instructions = 0;
            assert_eq!(dispatch_loop_table(s).unwrap().try_as_i64(), Some(51));
            assert!(s.call_stack.is_empty());
            assert_eq!(s.stats.cbgr_stats.tier0_refs, refs);
            generations
        };
        assert_eq!(snapshot(&mut slow), snapshot(&mut fast), "budget {budget}");
    }

    // Protect B's argument slot, then just the subsequent consumer's
    // destination. A real conflict must reject the whole group atomically.
    for slot in [12, 13] {
        let mut vm = warm(JitPolicy::AllowNative);
        let input = row(&mut vm, ROW, 17);
        let s = &mut vm.state;
        let width = s.module.get_function(ROOT).unwrap().register_count;
        let base = s.call_stack.push_frame(ROOT, width, 0, Reg(0)).unwrap();
        s.registers.push_frame(width);
        s.call_stack.current_mut().unwrap().parameter_convention_checked = true;
        s.set_reg(Reg(0), input);
        s.set_reg(Reg(11), input);
        s.set_reg(Reg(4), Value::from_i64(-4));
        s.set_reg(Reg(5), Value::from_i64(-5));
        s.set_pc(pcs[3] + 1);
        let refs = s.stats.cbgr_stats.tier0_refs;
        let paid = s.global_instruction_count;
        // Four additional operations would reach the exact-count boundary.
        let charged = u64::MAX - crate::jit::NATIVE_FUEL - 4;
        s.global_instruction_count = charged;
        assert!(!s.in_test_dispatch(|s| execute(s, ROOT, pcs[3]).unwrap()));
        assert_eq!((s.pc(), s.global_instruction_count), (pcs[3] + 1, charged));
        assert_eq!(s.get_reg(Reg(4)).try_as_i64(), Some(-4));
        assert_eq!(s.get_reg(Reg(5)).try_as_i64(), Some(-5));
        s.global_instruction_count = paid;
        s.in_test_dispatch(|s| {
            s.with_sealed_test_list(Reg(slot), |s| {
                let accepted = slot == 13;
                assert_eq!(execute(s, ROOT, pcs[3]).unwrap(), accepted);
                assert_eq!(s.global_instruction_count - paid, if accepted { 4 } else { 0 });
                assert_eq!(s.pc(), if accepted { pcs[8] } else { pcs[3] + 1 });
                if accepted {
                    assert_eq!(s.get_reg(Reg(12)).bits(), input.bits());
                }
                for r in [4, 5] {
                    let expected = if accepted { 17 } else { -i64::from(r) };
                    assert_eq!(s.get_reg(Reg(r)).try_as_i64(), Some(expected));
                }
                assert_eq!(s.stats.cbgr_stats.tier0_refs, refs);
            });
        });
        s.call_stack.pop_frame().unwrap();
        s.registers.pop_frame(base);
    }
}

#[test]
fn resumed_staged_reader_observes_the_actual_argument_and_its_generation() {
    use crate::interpreter::{CbgrTarget, CbgrViolationKind, dispatch_loop_table};
    if !host_supports_native_jit() {
        return;
    }
    let (bytes, pcs) = staged_consumer_image();
    let after_get = crate::bytecode::encode_instruction(
        &I::GetF { dst: Reg(1), obj: Reg(0), field_idx: 0 },
        &mut Default::default(),
    ) as u32;
    for warm in [false, true] {
        // Stop just before B, at its GetF, and immediately before its Ret.
        for (budget, stale) in [(8, false), (8, true), (9, false), (10, false)] {
            let inspect = |policy| {
                let mut vm = machine(&bytes, policy);
                if warm {
                    for x in [3, 4, 5] {
                        let arg = row(&mut vm, ROW, x);
                        assert_eq!(
                            vm.execute_function_with_args(ROOT, &[arg]).unwrap().try_as_i64(),
                            Some(3 * x)
                        );
                    }
                    if policy == JitPolicy::AllowNative {
                        assert!(hits(&vm).0 > 0);
                    }
                }
                let input = row(&mut vm, ROW, 17);
                let other = row(&mut vm, ROW, 23);
                let limit = vm.state.global_instruction_count + budget;
                let refs = vm.state.stats.cbgr_stats.tier0_refs;
                vm.state.config.max_instructions = limit;
                assert!(matches!(
                    vm.execute_function_with_args(ROOT, &[input]),
                    Err(InterpreterError::InstructionLimitExceeded { count, limit: cap })
                        if cap == limit && count == limit + 1
                ));
                let s = &mut vm.state;
                let parent = s.call_stack.iter().next().unwrap();
                let base = parent.reg_base;
                assert_eq!(parent.pc, pcs[if budget == 8 { 6 } else { 7 }]);
                assert_eq!(s.registers.get(base, Reg(4)).try_as_i64(), Some(17));
                assert_eq!(s.registers.get(base, Reg(12)).bits(), input.bits());
                let stop = s.call_stack.stack_trace();
                s.config.max_instructions = 0;
                if budget == 8 {
                    assert_eq!(s.call_stack.depth(), 1);
                    // The caller may now carry a different live place. Retain
                    // the exact pointer in that place when retiring its loan.
                    let slot = base + 21;
                    s.set_reg(Reg(21), other);
                    let issued = s.registers.get_generation(slot);
                    let alias = Value::cbgr_regref(slot, issued, false);
                    s.set_reg(Reg(12), alias);
                    if stale {
                        s.registers.bump_generation(slot);
                        let current = s.registers.get_generation(slot);
                        let failure = match dispatch_loop_table(s) {
                            Err(InterpreterError::CbgrPanic { failure, .. }) => failure,
                            result => panic!("expected a stale argument, got {result:?}"),
                        };
                        assert_eq!(failure.kind, CbgrViolationKind::GenerationMismatch);
                        assert_eq!(failure.target, CbgrTarget::Register(slot));
                        assert_eq!(failure.expected, Some(u64::from(issued)));
                        assert_eq!(failure.actual, Some(u64::from(current)));
                        assert_eq!(s.call_stack.depth(), 2);
                        assert_eq!(s.call_stack.current().unwrap().function, LEAF);
                        assert_eq!(s.pc(), after_get);
                        assert_eq!(s.registers.get(base, Reg(4)).try_as_i64(), Some(17));
                        assert_eq!(s.registers.get(base, Reg(12)).bits(), alias.bits());
                        assert_eq!(s.stats.cbgr_stats.tier0_refs, refs);
                        return (stop, s.call_stack.stack_trace());
                    }
                } else {
                    assert_eq!(s.call_stack.depth(), 2);
                    assert_eq!(s.call_stack.current().unwrap().function, LEAF);
                    assert_eq!(s.pc(), if budget == 9 { 0 } else { after_get });
                    if budget == 10 {
                        assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(17));
                    }
                }
                let result = dispatch_loop_table(s).unwrap().try_as_i64();
                assert_eq!(result, Some(if budget == 8 { 17 + 23 + 23 } else { 51 }));
                assert!(s.call_stack.is_empty());
                assert_eq!(s.stats.cbgr_stats.tier0_refs, refs);
                (stop, s.call_stack.stack_trace())
            };
            assert_eq!(inspect(JitPolicy::Disabled), inspect(JitPolicy::AllowNative));
        }
    }
}
