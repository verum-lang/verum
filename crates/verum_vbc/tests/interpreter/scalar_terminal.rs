//! Successful execution retires the entire private frame. Interrupted
//! execution must expose exactly the same live frame as ordinary dispatch.
use super::{
    ArithSubOpcode, BitwiseOp, Constant, FunctionDescriptor, FunctionId, I, InterpreterState,
    Opcode, POLL_MASK, Reg, TypeId, TypeRef, Value, terminal_return,
};
use crate::{
    VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::RegRange,
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterError, InterpreterImage,
        dispatch_table::{DISPATCH_TABLE, DispatchResult, validate_frame_parameter_convention},
    },
    module::ParamDescriptor,
    serialize::serialize_module,
};

const ROOT: FunctionId = FunctionId(0);
const WIDTH: u16 = 6;
const SIGN: u64 = 1 << 63;

fn function(m: &mut VbcModule, name: &str, arg: TypeId, result: TypeId, slots: u16, ops: &[I]) {
    let mut f = FunctionDescriptor::new(m.intern_string(name));
    f.id = FunctionId(m.functions.len() as u32);
    f.params.push(ParamDescriptor {
        name: m.intern_string("source"),
        type_ref: TypeRef::Concrete(arg),
        ..Default::default()
    });
    f.return_type = TypeRef::Concrete(result);
    f.register_count = slots;
    f.bytecode_offset = m.bytecode.len() as u32;
    f.bytecode_length = encode_instructions_with_fixup(ops, &mut m.bytecode) as u32;
    m.add_function(f);
}

fn machine(op: BitwiseOp, mask: u64) -> Interpreter {
    let mut m = VbcModule::new("roundtrip".into());
    m.add_constant(Constant::Int(mask as i64));
    function(
        &mut m,
        "compute",
        TypeId::FLOAT,
        TypeId::FLOAT,
        WIDTH,
        &[
            I::Mov {
                dst: Reg(1),
                src: Reg(0),
            },
            I::Call {
                dst: Reg(2),
                func_id: 1,
                args: RegRange::new(Reg(1), 1),
            },
            I::Mov {
                dst: Reg(3),
                src: Reg(2),
            },
            I::LoadK {
                dst: Reg(2),
                const_id: 0,
            },
            I::Bitwise {
                op,
                dst: Reg(4),
                a: Reg(3),
                b: Reg(2),
            },
            I::Call {
                dst: Reg(4),
                func_id: 2,
                args: RegRange::new(Reg(4), 1),
            },
            I::DropTyped {
                src: Reg(3),
                type_ref: TypeRef::Concrete(TypeId::U64),
            },
            I::DropTyped {
                src: Reg(2),
                type_ref: TypeRef::Concrete(TypeId::U64),
            },
            I::Mov {
                dst: Reg(5),
                src: Reg(4),
            },
            I::Ret { value: Reg(5) },
        ],
    );
    for (name, op, from, to) in [
        (
            "encode",
            ArithSubOpcode::F64ToBits,
            TypeId::FLOAT,
            TypeId::U64,
        ),
        (
            "restore",
            ArithSubOpcode::F64FromBits,
            TypeId::U64,
            TypeId::FLOAT,
        ),
    ] {
        function(
            &mut m,
            name,
            from,
            to,
            3,
            &[
                I::ArithExtended {
                    sub_op: op.to_byte(),
                    operands: vec![1, 0],
                },
                I::Mov {
                    dst: Reg(2),
                    src: Reg(1),
                },
                I::DropTyped {
                    src: Reg(0),
                    type_ref: TypeRef::Concrete(from),
                },
                I::Ret { value: Reg(2) },
            ],
        );
    }
    m.header.function_table_count = m.functions.len() as u32;
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    vm.state.config.count_instructions = false;
    vm.execute_function_with_args(ROOT, &[Value::from_f64(-1.25)])
        .unwrap();
    vm
}

fn enter(vm: &mut Interpreter, value: Value) -> &mut InterpreterState {
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack.push_frame(ROOT, WIDTH, 0, Reg(0)).unwrap();
    s.registers.push_frame(WIDTH);
    s.set_reg(Reg(0), value);
    validate_frame_parameter_convention(s).unwrap();
    s.global_instruction_count = 1;
    s
}

fn sequential(state: &mut InterpreterState) -> (u64, Value) {
    for n in 1..64 {
        if !state
            .call_stack
            .current()
            .unwrap()
            .parameter_convention_checked
        {
            validate_frame_parameter_convention(state).unwrap();
        }
        let frame = state.call_stack.current().unwrap();
        let f = state.module.get_function(frame.function).unwrap();
        let opcode = state.module.bytecode[(f.bytecode_offset + frame.pc) as usize];
        state.set_pc(frame.pc + 1);
        if let DispatchResult::FinalReturn(value) = DISPATCH_TABLE[opcode as usize](state).unwrap()
        {
            assert_eq!(opcode, Opcode::Ret as u8);
            return (n, value);
        }
    }
    panic!("missing return");
}

#[test]
fn terminal_word_calls_leave_no_boxes_and_preserve_live_state_and_generations() {
    for (op, mask) in [
        (BitwiseOp::And, !SIGN),
        (BitwiseOp::Xor, SIGN),
        (BitwiseOp::Or, SIGN),
    ] {
        for bits in [
            SIGN,
            0,
            (-2.75f64).to_bits(),
            f64::INFINITY.to_bits(),
            0xfff8_0000_0000_0001,
            0x7ff0_0000_0000_0001,
        ] {
            let x = Value::try_from_f64_bits(bits).unwrap();
            let mut fast = machine(op, mask);
            let mut slow = machine(op, mask);
            let a = enter(&mut fast, x);
            let b = enter(&mut slow, x);
            for s in [&mut *a, &mut *b] {
                s.context_stack.provide(1, Value::unit(), 1);
                s.context_stack.provide(2, Value::unit(), 2);
            }
            let (steps, expected) = sequential(b);
            a.config.max_instructions = steps;
            let before = Value::from_i64(i64::MAX).bits();
            let (pc, out) = terminal_return(a, ROOT).expect("actual terminal region");
            assert_eq!(Value::from_i64(i64::MAX).bits(), before + 1);
            assert_eq!(a.module.bytecode[pc], Opcode::Ret as u8);
            let DispatchResult::FinalReturn(result) = out.unwrap() else {
                panic!("wrong exit")
            };
            assert_eq!(result.bits(), expected.bits());
            assert_eq!(a.global_instruction_count, steps);
            for s in [&mut *a, &mut *b] {
                assert_eq!(s.registers.top(), 0);
                assert_eq!(s.call_stack.depth(), 0);
                assert!(s.context_stack.get(1).is_none());
                assert!(s.context_stack.get(2).is_none());
                s.registers.push_frame(WIDTH + 3);
            }
            for slot in 0..u32::from(WIDTH + 3) {
                assert_eq!(
                    a.registers.get_generation_epoch(slot),
                    b.registers.get_generation_epoch(slot)
                );
            }
        }
    }
}

#[test]
fn every_partial_budget_restores_the_exact_live_frame_and_operands() {
    let mut reference = machine(BitwiseOp::And, !SIGN);
    let x = Value::from_f64(-1.05);
    let (steps, _) = sequential(enter(&mut reference, x));
    for limit in 1..steps {
        let mut fast = machine(BitwiseOp::And, !SIGN);
        let mut slow = machine(BitwiseOp::And, !SIGN);
        slow.state.config.count_instructions = true;
        for vm in [&mut fast, &mut slow] {
            vm.state.global_instruction_count = 0;
            vm.state.config.max_instructions = limit;
            assert!(
                matches!(vm.execute_function_with_args(ROOT, &[x]), Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1)
            );
        }
        let (a, b) = (&fast.state, &slow.state);
        assert_eq!(a.transient.leaves.terminal.plans.len(), 1);
        assert_eq!(a.pc(), b.pc());
        assert_eq!(a.call_stack.depth(), b.call_stack.depth());
        assert_eq!(
            a.call_stack.current().unwrap().function,
            b.call_stack.current().unwrap().function
        );
        assert_eq!(a.registers.top(), b.registers.top());
        for i in 0..a.registers.top() as u32 {
            let lhs = a.registers.get_absolute(i);
            let rhs = b.registers.get_absolute(i);
            if lhs.is_int() {
                assert_eq!(lhs.try_as_u64_bits(), rhs.try_as_u64_bits());
            } else {
                assert_eq!(lhs.bits(), rhs.bits());
            }
            assert_eq!(
                a.registers.get_generation_epoch(i),
                b.registers.get_generation_epoch(i)
            );
        }
    }
}

#[test]
fn type_site_and_poll_failures_do_not_commit_or_allocate() {
    let mut vm = machine(BitwiseOp::And, !SIGN);
    let state = enter(&mut vm, Value::from_bool(false));
    let before = Value::from_i64(i64::MAX).bits();
    assert!(terminal_return(state, ROOT).is_none());
    state.set_reg(Reg(0), Value::from_f64(1.25));
    let verdict = state.intercept_verdicts[1];
    state.intercept_verdicts[1] = 0;
    assert!(terminal_return(state, ROOT).is_none());
    state.intercept_verdicts[1] = verdict;
    state.config.trace_enabled = true;
    assert!(terminal_return(state, ROOT).is_none());
    state.config.trace_enabled = false;
    state.global_instruction_count = POLL_MASK - 1;
    state.config.cancel_flag = Some(std::sync::Arc::new(std::sync::atomic::AtomicBool::new(
        false,
    )));
    assert!(terminal_return(state, ROOT).is_none());
    assert_eq!(Value::from_i64(i64::MAX).bits(), before + 1);
    state.config.cancel_flag = None;
    state.dispatch_deadline = Some(std::time::Instant::now());
    assert!(terminal_return(state, ROOT).is_none());
    assert_eq!(state.global_instruction_count, POLL_MASK - 1);
    assert_eq!(state.pc(), 0);
    assert!(state.get_reg(Reg(3)).is_unit());
    state.dispatch_deadline = Some(std::time::Instant::now() + std::time::Duration::from_secs(90));
    assert!(terminal_return(state, ROOT).is_some());
    assert!(state.global_instruction_count > POLL_MASK);
}

#[test]
fn quiet_nan_tag_collision_is_replayed_as_an_error_in_the_callee() {
    // The warm input -1.25 has a finite exponent. Infinity with this
    // mask produces a quiet NaN for which an exact register does not exist.
    let mut vm = machine(BitwiseOp::Or, 0x0009_0000_0000_0000);
    let bits = Value::from_f64(f64::INFINITY);
    assert!(matches!(
        vm.execute_function_with_args(ROOT, &[bits]),
        Err(InterpreterError::UnsupportedRuntimeOperation { .. })
    ));
    assert_eq!(vm.state.transient.leaves.terminal.plans.len(), 1);
    assert_eq!(
        vm.state.call_stack.current().unwrap().function,
        FunctionId(2)
    );
}

#[test]
fn caller_gets_only_the_result_and_unchanged_live_operands_across_many_returns() {
    let mut vm = machine(BitwiseOp::Xor, SIGN);
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack.push_frame(ROOT, WIDTH, 0, Reg(0)).unwrap();
    s.registers.push_frame(WIDTH);
    let preserved = Value::from_i64(i64::MIN);
    s.set_reg(Reg(1), preserved);
    s.context_stack.provide(1, Value::unit(), 1);
    let marker = Value::from_i64(i64::MAX).bits();
    for n in 0..1000 {
        let x = f64::from(n) - 510.25;
        s.call_stack.push_frame(ROOT, WIDTH, 11, Reg(4)).unwrap();
        s.registers.push_frame(WIDTH);
        s.set_reg(Reg(0), Value::from_f64(x));
        validate_frame_parameter_convention(s).unwrap();
        s.global_instruction_count += 1;
        let (_, result) = terminal_return(s, ROOT).expect("admitted return");
        assert!(matches!(result.unwrap(), DispatchResult::Continue));
        assert_eq!(s.pc(), 11);
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.registers.top(), usize::from(WIDTH));
        assert_eq!(s.get_reg(Reg(1)).bits(), preserved.bits());
        assert_eq!(s.get_reg(Reg(4)).try_as_f64(), Some(-x));
        assert!(s.context_stack.get(1).is_some());
    }
    assert_eq!(Value::from_i64(i64::MAX).bits(), marker + 1);
}
