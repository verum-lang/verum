//! Successful execution retires the entire private frame. Interrupted
//! execution must expose exactly the same live frame as ordinary dispatch.
use super::{
    ArithSubOpcode, BitwiseOp, Constant, FunctionDescriptor, FunctionId, I, InterpreterState,
    Opcode, Reg, TypeId, TypeRef, Value, terminal_return,
};
use crate::{
    VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryFloatOp, RegRange},
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterError, InterpreterImage,
        dispatch_table::{
            DISPATCH_TABLE, DispatchResult, POLL_MASK, validate_frame_parameter_convention,
        },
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

fn module(op: BitwiseOp, mask: u64) -> VbcModule {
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
    m
}

fn machine(op: BitwiseOp, mask: u64) -> Interpreter {
    instantiate(module(op, mask))
}

fn cold(mut m: VbcModule) -> Interpreter {
    m.header.function_table_count = m.functions.len() as u32;
    InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig {
            count_instructions: false,
            jit_policy: crate::jit::JitPolicy::Disabled,
            ..InterpreterConfig::default()
        })
        .unwrap()
}

fn instantiate(m: VbcModule) -> Interpreter {
    let mut vm = cold(m);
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
    // A configured timeout without a live dispatcher cannot skip a poll.
    assert!(state.config.timeout_ms > 0 && state.dispatch_deadline.is_none());
    assert!(terminal_return(state, ROOT).is_none());
    assert_eq!(state.global_instruction_count, POLL_MASK - 1);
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
    // This test drives the frame directly. Arm the same deadline that
    // ordinary dispatch installs before the first instruction.
    s.dispatch_deadline =
        Some(std::time::Instant::now() + std::time::Duration::from_millis(s.config.timeout_ms));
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

const CALLER: FunctionId = FunctionId(3);
const CALLER_WIDTH: u16 = 2;

fn edge(method: bool, counted: bool) -> Interpreter {
    let mut m = module(BitwiseOp::Xor, SIGN);
    let call = if method {
        let selector = m.intern_string("Float.change_sign");
        let param = m.intern_string("self");
        m.functions[0].name = selector;
        m.functions[0].params[0].name = param;
        m.functions[0].has_source_body = true;
        I::CallM {
            dst: Reg(0),
            receiver: Reg(0),
            method_id: selector.0,
            args: RegRange::default(),
        }
    } else {
        I::Call {
            dst: Reg(0),
            func_id: ROOT.0,
            args: RegRange::new(Reg(0), 1),
        }
    };
    function(
        &mut m,
        "caller",
        TypeId::FLOAT,
        TypeId::FLOAT,
        CALLER_WIDTH,
        &[call, I::Ret { value: Reg(0) }],
    );
    let mut vm = instantiate(m);
    vm.execute_function_with_args(ROOT, &[Value::from_f64(2.5)])
        .unwrap();
    assert_eq!(vm.state.transient.leaves.terminal.plans.len(), 1);
    vm.state.config.count_instructions = counted;
    vm
}

fn start_edge(vm: &mut Interpreter, caller: FunctionId, input: Value) -> &mut InterpreterState {
    let state = &mut vm.state;
    assert!(!state.transient.enter(0, &state.module));
    state
        .call_stack
        .push_frame(caller, CALLER_WIDTH, 0, Reg(0))
        .unwrap();
    state.registers.push_frame(CALLER_WIDTH);
    state.set_reg(Reg(0), input);
    state.set_reg(Reg(1), Value::from_i64(17));
    state.context_stack.provide(1, Value::unit(), 1);
    state.context_stack.provide(2, Value::unit(), 2);
    validate_frame_parameter_convention(state).unwrap();
    state.global_instruction_count = 1;
    state.set_pc(1);
    state
}

#[test]
fn selected_edges_consume_aliasing_operands_and_retire_both_physical_windows() {
    for (method, opcode) in [(false, Opcode::Call), (true, Opcode::CallM)] {
        let mut fast = edge(method, false);
        let mut reference = edge(method, true);
        let a = start_edge(&mut fast, CALLER, Value::from_f64(-3.25));
        let b = start_edge(&mut reference, CALLER, Value::from_f64(-3.25));
        let steps = u64::from(a.transient.leaves.terminal.plans[0].steps);
        a.config.max_instructions = 1 + steps;
        let marker = Value::from_i64(i64::MAX).bits();
        assert!(matches!(
            DISPATCH_TABLE[opcode as usize](a),
            Ok(DispatchResult::Continue)
        ));
        assert_eq!(a.call_stack.depth(), 1);
        assert_eq!(a.registers.top(), usize::from(CALLER_WIDTH));
        assert_eq!(a.global_instruction_count, steps + 1);
        assert_eq!(Value::from_i64(i64::MAX).bits(), marker + 1);
        assert_eq!(a.get_reg(Reg(0)).try_as_f64(), Some(3.25));
        assert_eq!(a.get_reg(Reg(1)).try_as_i64(), Some(17));
        assert!(a.context_stack.get(1).is_some());
        assert!(a.context_stack.get(2).is_none());
        assert!(matches!(
            DISPATCH_TABLE[opcode as usize](b),
            Ok(DispatchResult::Continue)
        ));
        assert_eq!(b.call_stack.depth(), 2);
        assert_eq!(b.call_stack.current().unwrap().return_pc, a.pc());
        let (more, expected) = sequential(b);
        let (last, actual) = sequential(a);
        assert_eq!(more, steps + last);
        assert_eq!(actual.bits(), expected.bits());
        let width = CALLER_WIDTH + WIDTH + 3;
        a.registers.push_frame(width);
        b.registers.push_frame(width);
        for slot in 0..u32::from(width) {
            assert_eq!(
                a.registers.get_generation_epoch(slot),
                b.registers.get_generation_epoch(slot)
            );
        }
    }
}

#[cfg(feature = "heap_census")]
#[test]
fn terminal_probes_separate_a_paid_handler_from_a_physical_frame() {
    for (method, opcode, reason) in [
        (false, Opcode::Call, "terminal_handler_call_resume"),
        (true, Opcode::CallM, "terminal_handler_method_resume"),
    ] {
        for short in [true, false] {
            let mut vm = edge(method, false);
            let s = start_edge(&mut vm, CALLER, Value::from_f64(-3.25));
            let steps = u64::from(s.transient.leaves.terminal.plans[0].steps);
            let visits = |s: &InterpreterState, resume: u32, reason: &str| {
                let report = s.heap.census();
                assert_eq!(report.iteration_losses, 0);
                report.iteration_probes.iter()
                    .filter(|(p, _)| p.caller == CALLER && p.target == ROOT
                        && p.header == resume && p.reason == reason)
                    .map(|(_, n)| *n)
                    .sum::<u64>()
            };
            s.config.max_instructions = if short { steps } else { steps + 1 };
            assert!(matches!(
                DISPATCH_TABLE[opcode as usize](s),
                Ok(DispatchResult::Continue)
            ));
            if short {
                assert_eq!(s.call_stack.depth(), 2);
                let resume = s.call_stack.current().unwrap().return_pc;
                assert_eq!(visits(s, resume, reason), 0);
                validate_frame_parameter_convention(s).unwrap();
                s.global_instruction_count += 1;
                assert!(terminal_return(s, ROOT).is_none());
                assert_eq!(visits(s, resume, "terminal_frame_resume"), 0);
                s.config.max_instructions = 1 + steps;
                let (_, result) = terminal_return(s, ROOT).unwrap();
                assert!(matches!(result.unwrap(), DispatchResult::Continue));
                assert_eq!(s.pc(), resume);
                assert_eq!(visits(s, resume, "terminal_frame_resume"), 1);
                assert_eq!(visits(s, resume, reason), 0);
            } else {
                assert_eq!(s.call_stack.depth(), 1);
                assert_eq!(visits(s, s.pc(), reason), 1);
                assert_eq!(visits(s, s.pc(), "terminal_frame_resume"), 0);
            }
        }
    }
}

#[test]
fn a_selected_edge_cannot_hide_a_nested_stack_or_instruction_limit() {
    for method in [false, true] {
        let mut vm = edge(method, false);
        vm.state.call_stack = crate::interpreter::CallStack::with_max_depth(2);
        assert!(matches!(
            vm.execute_function_with_args(CALLER, &[Value::from_f64(-3.25)]),
            Err(InterpreterError::StackOverflow {
                depth: 2,
                max_depth: 2
            })
        ));
        assert_eq!(vm.state.call_stack.current().unwrap().function, ROOT);
        for limit in [1, 3, 7, 17, 18, 19] {
            let mut fast = edge(method, false);
            let mut reference = edge(method, true);
            for vm in [&mut fast, &mut reference] {
                vm.state.global_instruction_count = 0;
                vm.state.config.max_instructions = limit;
                assert!(
                    matches!(vm.execute_function_with_args(CALLER, &[Value::from_f64(-3.25)]),
                    Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1)
                );
            }
            let (a, b) = (&fast.state, &reference.state);
            assert_eq!(a.pc(), b.pc());
            assert_eq!(a.call_stack.depth(), b.call_stack.depth());
            assert_eq!(
                a.call_stack.current().unwrap().function,
                b.call_stack.current().unwrap().function
            );
            assert_eq!(a.registers.top(), b.registers.top());
            for i in 0..a.registers.top() as u32 {
                let (lhs, rhs) = (a.registers.get_absolute(i), b.registers.get_absolute(i));
                if lhs.is_int() {
                    assert_eq!(lhs.try_as_u64_bits(), rhs.try_as_u64_bits());
                } else {
                    assert_eq!(lhs.bits(), rhs.bits());
                }
            }
        }
    }
}

const FLOAT_CALLER: FunctionId = FunctionId(1);

fn selection_program(result: TypeId) -> Interpreter {
    use crate::instruction::CompareOp;
    let mut module = VbcModule::new("selection".into());
    let move_to_result = |src| I::Mov {
        dst: Reg(3),
        src: Reg(src),
    };
    function(
        &mut module,
        "pick",
        TypeId::FLOAT,
        result,
        WIDTH,
        &[
            I::CmpF {
                op: CompareOp::Lt,
                dst: Reg(4),
                a: Reg(0),
                b: Reg(1),
            },
            I::JmpNot {
                cond: Reg(4),
                offset: 3,
            },
            move_to_result(1),
            I::Jmp { offset: 6 },
            I::CmpF {
                op: CompareOp::Gt,
                dst: Reg(4),
                a: Reg(0),
                b: Reg(2),
            },
            I::JmpIf {
                cond: Reg(4),
                offset: 3,
            },
            move_to_result(0),
            I::Jmp { offset: 2 },
            move_to_result(2),
            I::Ret { value: Reg(3) },
        ],
    );
    for name in ["low", "high"] {
        let name = module.intern_string(name);
        module.functions[0].params.push(ParamDescriptor {
            name,
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
            ..Default::default()
        });
    }
    cold(module)
}

#[test]
fn selected_argument_must_match_the_declared_result() {
    let vm = selection_program(TypeId::U64);
    let f = vm.state.module.get_function(ROOT).unwrap();
    assert!(super::Plan::build(&vm.state, f).is_none());
}

#[test]
fn selected_argument_keeps_original_nan_and_zero_bits_and_charges_only_the_taken_path() {
    for (bits, selected, cost) in [
        ((-1.0f64).to_bits(), 1, 5),
        (2.0f64.to_bits(), 2, 6),
        ((-0.0f64).to_bits(), 0, 7),
        (0x7ff0_0000_0000_0001, 0, 7),
        (0xfff8_0000_0000_0001, 0, 7),
    ] {
        let args = [
            Value::try_from_f64_bits(bits).unwrap(),
            Value::from_f64(0.),
            Value::from_f64(1.),
        ];
        let mut fast = selection_program(TypeId::FLOAT);
        let mut slow = selection_program(TypeId::FLOAT);
        let s = enter(&mut fast, args[0]);
        let reference = enter(&mut slow, args[0]);
        for state in [&mut *s, &mut *reference] {
            state.set_reg(Reg(1), args[1]);
            state.set_reg(Reg(2), args[2]);
        }
        let (steps, expected) = sequential(reference);
        assert_eq!(steps, cost);
        assert_eq!(expected.bits(), args[selected].bits());
        assert!(terminal_return(s, ROOT).is_none()); // cold
        s.config.max_instructions = steps - 1;
        assert!(terminal_return(s, ROOT).is_none());
        assert_eq!((s.pc(), s.global_instruction_count), (0, 1));
        s.config.max_instructions = steps;
        let (_, out) = terminal_return(s, ROOT).expect("hot comparison tree");
        let DispatchResult::FinalReturn(result) = out.unwrap() else {
            panic!("missing return")
        };
        assert_eq!(result.bits(), expected.bits());
        assert_eq!(s.global_instruction_count, steps);
    }
}

fn float_module(op: BinaryFloatOp, literal: f64) -> VbcModule {
    let mut module = VbcModule::new("floating_edge".into());
    let constant = module.add_constant(Constant::Float(literal));
    function(
        &mut module,
        "arithmetic",
        TypeId::FLOAT,
        TypeId::FLOAT,
        3,
        &[
            I::LoadK {
                dst: Reg(1),
                const_id: constant.0,
            },
            I::BinaryF {
                op,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
            },
            I::DropTyped {
                src: Reg(1),
                type_ref: TypeRef::Concrete(TypeId::FLOAT),
            },
            I::Ret { value: Reg(2) },
        ],
    );
    function(
        &mut module,
        "caller",
        TypeId::FLOAT,
        TypeId::FLOAT,
        CALLER_WIDTH,
        &[
            I::Call {
                dst: Reg(0),
                func_id: ROOT.0,
                args: RegRange::new(Reg(0), 1),
            },
            I::Ret { value: Reg(0) },
        ],
    );
    module
}

#[test]
fn retiring_a_literal_kills_only_that_version_and_never_extends_the_frame() {
    for reload in [false, true] {
        let mut m = VbcModule::new("retire_input".into());
        let first = m.add_constant(Constant::Float(20.));
        let next = m.add_constant(Constant::Float(1.));
        function(
            &mut m,
            "compute",
            TypeId::FLOAT,
            TypeId::FLOAT,
            WIDTH,
            &[
                I::LoadK { dst: Reg(1), const_id: first.0 },
                I::DropTyped { src: Reg(1), type_ref: TypeRef::Concrete(TypeId::FLOAT) },
                I::LoadK { dst: Reg(if reload { 1 } else { 2 }), const_id: next.0 },
                I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(WIDTH - 1), a: Reg(0), b: Reg(1) },
                I::Ret { value: Reg(WIDTH - 1) },
            ],
        );
        let vm = cold(m);
        let f = vm.state.module.get_function(ROOT).unwrap();
        let plan = super::Plan::build(&vm.state, f);
        if !reload {
            assert!(plan.is_none());
            continue;
        }
        let plan = plan.unwrap();
        assert_eq!(plan.increments[1], 3);
        let x = plan.evaluate(&vm.state, |_| Value::from_f64(2.)).unwrap();
        assert_eq!(x.try_as_f64(), Some(3.));
        // The same final write is one slot past a narrower frame.
        let mut narrow = f.clone();
        narrow.register_count -= 1;
        assert!(super::Plan::build(&vm.state, &narrow).is_none());
    }
}

#[test]
fn a_conditional_after_a_literal_and_drop_requires_a_new_definition() {
    use crate::instruction::CompareOp;

    // A Float literal followed by a matching retirement is independently
    // legal. Retiring it must invalidate precisely that version, including
    // on an arm which has not run during warm-up.
    let linear = cold(float_module(BinaryFloatOp::Add, 20.));
    let f = linear.state.module.get_function(ROOT).unwrap();
    let plan = super::Plan::build(&linear.state, f).unwrap();
    assert_eq!(plan.drops.as_slice(), &[Reg(1)]);
    assert_eq!(plan.increments[1], 3);

    for stale in [false, true] {
        let mut m = VbcModule::new("conditional_input".into());
        let threshold = m.add_constant(Constant::Float(20.));
        let other = m.add_constant(Constant::Float(1.));
        function(
            &mut m,
            "compute",
            TypeId::FLOAT,
            TypeId::FLOAT,
            WIDTH,
            &[
                I::LoadK { dst: Reg(2), const_id: threshold.0 },
                I::CmpF { op: CompareOp::Gt, dst: Reg(3), a: Reg(0), b: Reg(2) },
                I::DropTyped { src: Reg(2), type_ref: TypeRef::Concrete(TypeId::FLOAT) },
                I::JmpNot { cond: Reg(3), offset: 3 },
                I::Mov { dst: Reg(1), src: Reg(0) },
                I::Jmp { offset: 3 },
                I::LoadK { dst: Reg(if stale { 4 } else { 2 }), const_id: other.0 },
                I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(1), a: Reg(0), b: Reg(2) },
                I::Ret { value: Reg(1) },
            ],
        );
        let mut vm = cold(m);
        let f = vm.state.module.get_function(ROOT).unwrap();
        let plan = super::Plan::build(&vm.state, f);
        if stale {
            assert!(plan.is_none());
            continue;
        }
        assert!(plan.unwrap().selection.is_some());
        for (x, expected, cost) in [(23., 23., 7), (20., 21., 7), (-4., -3., 7)] {
            let before = vm.state.global_instruction_count;
            let value = vm.execute_function_with_args(ROOT, &[Value::from_f64(x)]).unwrap();
            assert_eq!(value.try_as_f64(), Some(expected));
            assert_eq!(vm.state.global_instruction_count - before, cost);
        }
    }
}

fn conditional_parent() -> VbcModule {
    use crate::instruction::CompareOp;
    let mut m = VbcModule::new("method_identity".into());
    let exp = m.intern_string("Float.exp");
    let ln = m.intern_string("Float.ln");
    let threshold = m.add_constant(Constant::Float(20.0));
    let one = m.add_constant(Constant::Float(1.0));
    let call = |receiver, method_id| I::CallM {
        dst: Reg(4),
        receiver: Reg(receiver),
        method_id,
        args: RegRange::default(),
    };
    let ty = TypeId::FLOAT;
    function(
        &mut m,
        "compute",
        ty,
        ty,
        WIDTH,
        &[
            I::LoadK { dst: Reg(2), const_id: threshold.0 },
            I::CmpF { op: CompareOp::Gt, dst: Reg(3), a: Reg(0), b: Reg(2) },
            I::DropTyped { src: Reg(2), type_ref: TypeRef::Concrete(ty) },
            I::JmpNot { cond: Reg(3), offset: 4 },
            I::Mov { dst: Reg(3), src: Reg(0) },
            I::Mov { dst: Reg(1), src: Reg(3) },
            I::Jmp { offset: 7 },
            I::LoadK { dst: Reg(2), const_id: one.0 },
            call(0, exp.0),
            I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(5), a: Reg(2), b: Reg(4) },
            call(5, ln.0),
            I::Mov { dst: Reg(5), src: Reg(4) },
            I::Mov { dst: Reg(1), src: Reg(5) },
            I::Mov { dst: Reg(2), src: Reg(1) },
            I::Ret { value: Reg(2) },
        ],
    );
    m
}

#[test]
fn conditional_float_callm_is_bound_to_the_declaring_image() {
    use crate::instruction::UnaryFloatOp;

    fn machine_for_image(exp_body: UnaryFloatOp, counted: bool) -> Interpreter {
        let mut m = conditional_parent();
        let ty = TypeId::FLOAT;
        let receiver = m.intern_string("self");
        for (name, op) in [("Float.exp", exp_body), ("Float.ln", UnaryFloatOp::Log)] {
            let index = m.functions.len();
            function(
                &mut m,
                name,
                ty,
                ty,
                2,
                &[
                    I::UnaryF { op, dst: Reg(1), src: Reg(0) },
                    I::Ret { value: Reg(1) },
                ],
            );
            m.functions[index].has_source_body = true;
            m.functions[index].params[0].name = receiver;
        }
        m.header.function_table_count = m.functions.len() as u32;
        InterpreterImage::decode(&serialize_module(&m).unwrap())
            .unwrap()
            .instantiate(InterpreterConfig {
                count_instructions: counted,
                jit_policy: crate::jit::JitPolicy::Disabled,
                ..InterpreterConfig::default()
            })
            .unwrap()
    }

    // Drive the table one opcode at a time in a fresh VM. Each child adds
    // UnaryF and Ret on top of the two CallM instructions in the parent.
    fn physical(op: UnaryFloatOp, x: f64) -> (u64, u64) {
        let mut vm = machine_for_image(op, true);
        let (steps, value) = sequential(enter(&mut vm, Value::from_f64(x)));
        (steps, value.bits())
    }

    fn run(vm: &mut Interpreter, x: f64) -> (u64, u64) {
        let before = vm.state.global_instruction_count;
        let result = vm.execute_function_with_args(ROOT, &[Value::from_f64(x)]).unwrap();
        (vm.state.global_instruction_count - before, result.bits())
    }

    let a = physical(UnaryFloatOp::Exp, 0.0);
    let b = physical(UnaryFloatOp::Abs, 0.0);
    let skip = physical(UnaryFloatOp::Abs, 21.0);
    assert_eq!(a, (12 + 2 + 2, Value::from_f64(2.0_f64.ln()).bits()));
    assert_eq!(b, (12 + 2 + 2, Value::from_f64(0.0).bits()));
    assert_eq!(skip, (9, Value::from_f64(21.0).bits()));

    let mut vm = machine_for_image(UnaryFloatOp::Exp, false);
    let mut other = machine_for_image(UnaryFloatOp::Abs, false);
    let original = vm.state.module.clone();
    let changed = other.state.module.clone();
    let selector = original.functions[1].name;
    for index in [1usize, 2] {
        let left = &original.functions[index];
        let right = &changed.functions[index];
        assert_eq!((left.id, left.name), (right.id, right.name));
    }

    // Exercise both fully admitted images independently. Equality is a
    // semantic requirement even when a graph declines the entire branch.
    for (machine, expected) in [(&mut vm, a), (&mut other, b)] {
        for _ in 0..4 {
            assert_eq!(run(machine, 0.0), expected);
            assert_eq!(run(machine, 21.0), skip);
        }
    }

    // Rebinding a host image clears transient admission. These checks cover
    // invalidation and ordinary replay without assuming any optimization hit.
    for (image, expected) in [(changed.clone(), b), (original, a), (changed, b)] {
        let cache = &vm.state.bound_cache;
        let (target, _) = cache.preview_instance(&vm.state.module, selector).unwrap();
        assert_eq!(target, FunctionId(1));
        assert!(cache.preview_instance(&image, selector).is_none());
        vm.state.module = image;
        assert_eq!(run(&mut vm, 0.0), expected);
        assert_eq!(run(&mut vm, 0.0), expected);
        assert_eq!(run(&mut vm, 21.0), skip);
    }
}

#[test]
fn float_literal_arithmetic_matches_counted_calls_bit_for_bit() {
    use BinaryFloatOp::{Add, Div, Mul, Sub};
    let boundary = (1u64 << 53) as f64;
    for (op, input, literal, expected, direct) in [
        (Mul, 3.0, -0.0, -0.0f64, true),
        (Add, boundary, 1.0, boundary, true),
        (Sub, boundary + 2.0, 1.0, boundary, true),
        (Div, 0.0, 0.0, f64::NAN, true),
        // A tagged quiet NaN is representable as a Value. Arithmetic on
        // it requires the ordinary operand resolver, even in a hot region.
        (Add, f64::NAN, 1.0, f64::NAN, false),
        (Sub, 1.0, f64::NAN, f64::NAN, false),
    ] {
        let mut machines = [false, true].map(|counted| {
            let mut vm = instantiate(float_module(op, literal));
            vm.execute_function_with_args(ROOT, &[Value::from_f64(2.5)])
                .unwrap();
            assert_eq!(vm.state.transient.leaves.terminal.plans.len(), 1);
            vm.state.config.count_instructions = counted;
            vm
        });
        let [fast, counted] = &mut machines;
        let input = Value::from_f64(input);
        let a = start_edge(fast, FLOAT_CALLER, input);
        let b = start_edge(counted, FLOAT_CALLER, input);
        for (state, fused) in [(&mut *a, direct), (&mut *b, false)] {
            assert!(matches!(
                DISPATCH_TABLE[Opcode::Call as usize](state),
                Ok(DispatchResult::Continue)
            ));
            assert_eq!(state.call_stack.depth(), if fused { 1 } else { 2 });
            assert_eq!(state.global_instruction_count, if fused { 5 } else { 1 });
            assert_eq!(state.registers.get_absolute(1).try_as_i64(), Some(17));
            if !fused {
                assert_eq!(state.registers.get_absolute(0).bits(), input.bits());
            }
        }
        let (normal_steps, reference) = sequential(b);
        let (remaining, result) = sequential(a);
        assert_eq!(normal_steps + 1, a.global_instruction_count + remaining);
        assert_eq!(result.bits(), reference.bits());
        if expected.is_nan() {
            assert!(result.try_as_f64().unwrap().is_nan());
        } else {
            assert_eq!(result.try_as_f64().unwrap().to_bits(), expected.to_bits());
        }
    }
}

#[test]
fn unrepresentable_float_literal_fails_at_load_before_publishing_the_call_result() {
    let literal = f64::from_bits(0x7ff9_0000_0000_0042);
    assert!(Value::try_from_f64_bits(literal.to_bits()).is_none());
    for counted in [false, true] {
        let mut vm = cold(float_module(BinaryFloatOp::Add, literal));
        let input = Value::from_f64(-0.0);
        let state = start_edge(&mut vm, FLOAT_CALLER, input);
        state.config.count_instructions = counted;
        assert!(matches!(
            DISPATCH_TABLE[Opcode::Call as usize](state),
            Ok(DispatchResult::Continue)
        ));
        validate_frame_parameter_convention(state).unwrap();
        state.global_instruction_count += 1;
        // Force a second lookup at the same untouched PC. A real plan
        // was built, but its literal cannot be put in an exact lane.
        assert!(terminal_return(state, ROOT).is_none());
        assert!(terminal_return(state, ROOT).is_none());
        assert_eq!(
            state.transient.leaves.terminal.plans.len(),
            usize::from(!counted)
        );
        assert_eq!(state.pc(), 0);
        assert_eq!(state.global_instruction_count, 2);
        assert_eq!(state.call_stack.depth(), 2);
        state.set_pc(1);
        assert!(matches!(
            DISPATCH_TABLE[Opcode::LoadK as usize](state),
            Err(InterpreterError::UnsupportedRuntimeOperation { operation, .. }) if operation.as_str() == "LoadConst"
        ));
        assert_eq!(state.registers.get_absolute(0).bits(), input.bits());
        assert_eq!(state.get_reg(Reg(0)).bits(), input.bits());
        assert!(state.get_reg(Reg(1)).is_unit());
        assert!(state.get_reg(Reg(2)).is_unit());
    }
}

fn closed_machine(op: crate::instruction::MathSubOpcode) -> Interpreter {
    let mut m = VbcModule::new("scalar_closed".into());
    function(
        &mut m,
        "evaluate",
        TypeId::FLOAT,
        TypeId::FLOAT,
        WIDTH,
        &[
            I::Mov {
                dst: Reg(1),
                src: Reg(0),
            },
            I::CallG {
                dst: Reg(2),
                func_id: 1,
                type_args: vec![TypeRef::Concrete(TypeId::FLOAT)],
                args: RegRange::new(Reg(1), 1),
            },
            I::Mov {
                dst: Reg(3),
                src: Reg(2),
            },
            I::Ret { value: Reg(3) },
        ],
    );
    append_generic_unary(&mut m, "project", op);
    instantiate(m)
}

fn append_generic_unary(m: &mut VbcModule, name: &str, op: crate::instruction::MathSubOpcode) {
    use crate::{
        bytecode::encode_instruction,
        types::{TypeParamDescriptor, TypeParamId},
    };
    let mut f = FunctionDescriptor::new(m.intern_string(name));
    f.id = FunctionId(m.functions.len() as u32);
    f.is_generic = true;
    f.has_source_body = true;
    f.type_params.push(TypeParamDescriptor {
        name: m.intern_string("T"),
        ..Default::default()
    });
    f.params.push(ParamDescriptor {
        name: m.intern_string("x"),
        type_ref: TypeRef::Generic(TypeParamId(0)),
        ..Default::default()
    });
    f.return_type = TypeRef::Generic(TypeParamId(0));
    f.register_count = 3;
    f.bytecode_offset = m.bytecode.len() as u32;
    // Wire displacements are relative to the end of the branch operands.
    for step in [
        I::TryBegin { handler_offset: 16 },
        I::MathExtended {
            sub_op: op as u8,
            operands: vec![1, 0],
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(1),
        },
        I::DropTyped {
            src: Reg(0),
            type_ref: TypeRef::Generic(TypeParamId(0)),
        },
        I::TryEnd,
        I::Ret { value: Reg(2) },
        I::DropTyped {
            src: Reg(0),
            type_ref: TypeRef::Generic(TypeParamId(0)),
        },
        I::RethrowException,
    ] {
        encode_instruction(&step, &mut m.bytecode);
    }
    f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
    assert_eq!(f.bytecode_length, 25);
    m.add_function(f);
}

// Both methods forward through a concrete CallG. The two nested calls
// reuse the same physical windows, including the dropped generic input.
fn wrapped_module(first: crate::instruction::MathSubOpcode) -> VbcModule {
    use crate::instruction::MathSubOpcode;
    let mut m = conditional_parent();
    let receiver = m.intern_string("self");
    for (name, target) in [("Float.exp", 3), ("Float.ln", 4)] {
        let slot = m.functions.len();
        function(
            &mut m,
            name,
            TypeId::FLOAT,
            TypeId::FLOAT,
            4,
            &[
                I::Mov { dst: Reg(1), src: Reg(0) },
                I::CallG {
                    dst: Reg(2),
                    func_id: target,
                    type_args: vec![TypeRef::Concrete(TypeId::FLOAT)],
                    args: RegRange::new(Reg(1), 1),
                },
                I::Mov { dst: Reg(3), src: Reg(2) },
                I::Ret { value: Reg(3) },
            ],
        );
        m.functions[slot].has_source_body = true;
        m.functions[slot].params[0].name = receiver;
    }
    append_generic_unary(&mut m, "first", first);
    append_generic_unary(&mut m, "second", MathSubOpcode::LogF64);
    m
}

fn wrapped_methods(first: crate::instruction::MathSubOpcode, counted: bool) -> Interpreter {
    let mut vm = cold(wrapped_module(first));
    vm.state.config.count_instructions = counted;
    for _ in 0..3 {
        vm.execute_function_with_args(ROOT, &[Value::from_f64(0.0)]).unwrap();
    }
    vm
}

#[test]
fn conditional_aliasing_call_reserves_only_the_peak_depth_of_the_taken_path() {
    use crate::{instruction::MathSubOpcode::ExpF64, interpreter::CallStack};
    const OUTER: FunctionId = FunctionId(5);

    fn ready(counted: bool, max_depth: usize) -> Interpreter {
        let mut m = wrapped_module(ExpF64);
        assert_eq!(m.functions.len(), OUTER.0 as usize);
        function(
            &mut m,
            "driver",
            TypeId::FLOAT,
            TypeId::FLOAT,
            CALLER_WIDTH,
            &[
                I::Call {
                    dst: Reg(0),
                    func_id: ROOT.0,
                    args: RegRange::new(Reg(0), 1),
                },
                I::Ret { value: Reg(0) },
            ],
        );
        let mut vm = cold(m);
        vm.state.config.count_instructions = counted;
        for _ in 0..3 {
            vm.execute_function_with_args(OUTER, &[Value::from_f64(0.0)])
                .unwrap();
        }
        vm.state.call_stack = CallStack::with_max_depth(max_depth);
        vm.state.global_instruction_count = 0;
        vm
    }

    // The outer Call has been paid. Its aliased destination must already
    // contain the return value if the complete chain fit in the budget.
    for (x, max_depth, paid, expected) in [(0.0, 4, 33, 2.0_f64.ln()), (21.0, 2, 10, 21.0)] {
        let mut fast = ready(false, max_depth);
        let s = start_edge(&mut fast, OUTER, Value::from_f64(x));
        s.config.max_instructions = paid;
        assert!(matches!(
            DISPATCH_TABLE[Opcode::Call as usize](s),
            Ok(DispatchResult::Continue)
        ));
        assert_eq!(s.global_instruction_count, paid);
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.registers.top(), usize::from(CALLER_WIDTH));
        assert_eq!(s.get_reg(Reg(0)).to_bits(), Value::from_f64(expected).to_bits());
        assert_eq!(s.get_reg(Reg(1)).try_as_i64(), Some(17));
        for counted in [false, true] {
            let mut vm = ready(counted, max_depth);
            vm.state.config.max_instructions = paid + 1;
            let v = vm.execute_function_with_args(OUTER, &[Value::from_f64(x)]).unwrap();
            assert_eq!(v.to_bits(), Value::from_f64(expected).to_bits());
            assert_eq!(vm.state.global_instruction_count, paid + 1);
            assert_eq!(vm.state.call_stack.depth(), 0);
            assert_eq!(vm.state.registers.top(), 0);
        }
    }

    // Call, first CallM and its CallG fail on paid steps 1, 7 and 9.
    // A fuel stop immediately before the failing push takes precedence.
    let live = [(OUTER, 0, CALLER_WIDTH), (ROOT, 2, WIDTH), (FunctionId(1), 8, 4)];
    for (depth, failed_step) in [(1, 1), (2, 7), (3, 9)] {
        for budget in [failed_step - 1, failed_step, 34] {
            if budget == 0 {
                continue; // Unmetered.
            }
            let mut fast = ready(false, depth);
            let mut wire = ready(true, depth);
            for vm in [&mut fast, &mut wire] {
                vm.state.config.max_instructions = budget;
                let result = vm.execute_function_with_args(OUTER, &[Value::from_f64(0.0)]);
                if budget < failed_step {
                    assert!(matches!(result,
                        Err(InterpreterError::InstructionLimitExceeded { count, .. })
                            if count == failed_step));
                } else {
                    assert!(matches!(result,
                        Err(InterpreterError::StackOverflow { depth: d, max_depth: m })
                            if (d, m) == (depth, depth)));
                }
                let s = &vm.state;
                assert_eq!(s.global_instruction_count, failed_step);
                assert_eq!(s.call_stack.depth(), depth);
                assert_eq!(s.registers.top(), [2, 8, 12][depth - 1]);
                for (i, expected) in live.iter().take(depth).enumerate() {
                    let f = s.call_stack.at(i).unwrap();
                    assert_eq!((f.function, f.reg_base, f.reg_count), *expected);
                }
                assert!(s.call_stack.current_generic_witnesses().is_none());
                assert!(s.exception_handlers.is_empty());
            }
            let (a, b) = (&fast.state, &wire.state);
            for i in 0..depth {
                let (a, b) = (a.call_stack.at(i).unwrap(), b.call_stack.at(i).unwrap());
                assert_eq!((a.pc, a.return_pc, a.return_reg), (b.pc, b.return_pc, b.return_reg));
            }
            for slot in 0..a.registers.top() as u32 {
                assert_eq!(a.registers.get_absolute(slot).to_bits(), b.registers.get_absolute(slot).to_bits());
                assert_eq!(a.registers.get_generation_epoch(slot), b.registers.get_generation_epoch(slot));
            }
        }
    }
}

#[test]
fn conditional_method_graph_retires_exactly_the_selected_windows() {
    use crate::instruction::MathSubOpcode::{ExpF64, SqrtF64};
    for (op, n, steps) in [
        (ExpF64, -0.0, 32),
        (SqrtF64, 0.0, 32), // Same selector, different selected operation.
        (ExpF64, 20.0, 32),
        (ExpF64, 21.0, 9),
        (ExpF64, f64::NEG_INFINITY, 32),
        (ExpF64, f64::INFINITY, 9),
    ] {
        let mut fast = wrapped_methods(op, false);
        let mut slow = wrapped_methods(op, true);
        let input = Value::from_f64(n);
        let a = enter(&mut fast, input);
        let b = enter(&mut slow, input);
        let (actual_steps, expected) = sequential(b);
        assert_eq!(actual_steps, steps);
        a.config.max_instructions = steps;
        let (_, out) = terminal_return(a, ROOT).expect("selected method graph");
        let DispatchResult::FinalReturn(actual) = out.unwrap() else { panic!("return") };
        assert_eq!(actual.to_bits(), expected.to_bits());
        assert_eq!(a.global_instruction_count, steps);
        for s in [&mut *a, &mut *b] {
            assert_eq!(s.call_stack.depth(), 0);
            assert!(s.exception_handlers.is_empty());
            assert_eq!(s.registers.top(), 0);
            s.registers.push_frame(WIDTH + 4 + 3);
        }
        for slot in 0..u32::from(WIDTH + 4 + 3) {
            assert_eq!(
                a.registers.get_generation_epoch(slot),
                b.registers.get_generation_epoch(slot),
                "slot {slot}"
            );
        }
    }
}

#[test]
fn private_method_graph_keeps_the_parent_call_separate() {
    use crate::instruction::MathSubOpcode::ExpF64;
    let mut vm = wrapped_methods(ExpF64, false);
    let s = enter(&mut vm, Value::from_f64(0.0));
    let bind = |s: &InterpreterState| {
        let args = RegRange::new(Reg(0), 1);
        let call = super::PrivateCall::bind(s, ROOT, args, Reg(0)).unwrap();
        let mut retirement = Default::default();
        let (dst, result, steps, delta) = call.evaluate(&mut retirement, |id, r| {
            assert_eq!((id, r), (0, Reg(0)));
            s.get_reg(r)
        })?;
        assert_eq!(dst, Reg(0));
        assert_eq!(result.to_bits(), Value::from_f64(2.0_f64.ln()).to_bits());
        assert_eq!(delta, &[2, 2, 3, 2, 2, 2, 4, 4, 4, 4, 6, 4, 4]);
        Some(steps)
    };
    // One already charged instruction, the pending outer Call and its body.
    s.config.max_instructions = 33;
    assert_eq!(bind(s), None);
    s.config.max_instructions = 34;
    assert_eq!(bind(s), Some(32));
    assert_eq!(s.global_instruction_count, 1);
    assert_eq!(s.pc(), 0);
    assert_eq!(s.get_reg(Reg(0)).as_f64(), 0.0);
    assert_eq!(s.registers.top(), WIDTH as usize);

    let mut vm = wrapped_methods(ExpF64, false);
    vm.state.call_stack = crate::interpreter::CallStack::with_max_depth(2);
    let s = enter(&mut vm, Value::from_f64(0.0));
    assert!(terminal_return(s, ROOT).is_none());
    assert_eq!((s.pc(), s.call_stack.depth()), (0, 1));
}

#[test]
fn conditional_method_graph_rejects_bad_target_witness_and_unpaid_paths() {
    use crate::instruction::MathSubOpcode::ExpF64;
    use crate::interpreter::bound_cache::prefix::Site;
    let mut vm = wrapped_methods(ExpF64, false);
    let input = Value::from_f64(0.0);
    let s = enter(&mut vm, input);
    let generation = s.registers.get_generation_epoch(2);
    let refuses = |s: &mut InterpreterState| {
        assert!(terminal_return(s, ROOT).is_none());
        assert_eq!(s.get_reg(Reg(0)).to_bits(), input.to_bits());
        assert!(s.get_reg(Reg(2)).is_unit());
        assert_eq!(s.registers.get_generation_epoch(2), generation);
        assert_eq!(s.global_instruction_count, 1);
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.pc(), 0);
        assert!(s.exception_handlers.is_empty());
    };
    for limit in 1..32 {
        s.config.max_instructions = limit;
        refuses(s);
    }
    s.config.max_instructions = 32;
    let mut pc = 0;
    let mut last = None;
    let f = s.module.get_function(ROOT).unwrap();
    let start = f.bytecode_offset as usize;
    let code = &s.module.bytecode.as_slice()[start..start + f.bytecode_length as usize];
    while pc < code.len() {
        let pos = pc;
        if matches!(super::decode_instruction(code, &mut pc).unwrap(), I::CallM { .. }) {
            last = Some(pos as u32);
        }
    }
    let key = Site::projected_numeric(s, ROOT, last.unwrap()).unwrap();
    let correct = s.bound_cache.prefix(&s.module, key).unwrap();
    assert_eq!(correct.target, FunctionId(2));
    let mut wrong = correct.clone();
    wrong.target = FunctionId(1);
    s.bound_cache.record_prefix(&s.module, key, wrong);
    refuses(s);
    s.bound_cache.record_prefix(&s.module, key, correct);
    let method = usize::from(s.transient.leaves.terminal.index[2] - 1);
    s.transient.leaves.terminal.plans[method].calls[0].witness = Some(TypeId::U64);
    refuses(s);
    s.transient.leaves.terminal.plans[method].calls[0].witness = Some(TypeId::FLOAT);
    let direct_calls = std::mem::take(&mut s.direct_calls);
    refuses(s);
    s.direct_calls = direct_calls;
    s.bound_cache = Default::default();
    refuses(s);

    // The other branch must not ask for either evicted method.
    s.set_reg(Reg(0), Value::from_f64(21.0));
    s.config.max_instructions = 9;
    let (_, out) = terminal_return(s, ROOT).expect("no selected method");
    assert!(matches!(out.unwrap(), DispatchResult::FinalReturn(v) if v.as_f64() == 21.0));
    assert_eq!(s.global_instruction_count, 9);
}

#[test]
fn conditional_method_budget_replays_the_exact_handler_and_generic_frame() {
    use crate::instruction::MathSubOpcode::ExpF64;
    // Warm both before setting the per-entry meter. The fast VM has
    // selected both methods. The counted VM still uses physical frames.
    for limit in 1..32 {
        let mut fast = wrapped_methods(ExpF64, false);
        let mut wire = wrapped_methods(ExpF64, true);
        for vm in [&mut fast, &mut wire] {
            vm.state.global_instruction_count = 0;
            vm.state.config.max_instructions = limit;
            let result = vm.execute_function_with_args(ROOT, &[Value::from_f64(0.0)]);
            assert!(matches!(result,
                Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1
            ), "limit {limit}");
            let s = &vm.state;
            let witnesses = s.call_stack.current_generic_witnesses();
            let handler = s.exception_handlers.peek();
            // A paid CallG has already attached Float. A paid TryBegin
            // owns the landing pad until TryEnd, including the typed drop.
            if matches!(limit, 8..=13 | 20..=25) {
                assert_eq!(witnesses.unwrap(), &[TypeRef::Concrete(TypeId::FLOAT)]);
            } else {
                assert!(witnesses.is_none());
            }
            if matches!(limit, 9..=12 | 21..=24) {
                let h = handler.unwrap();
                assert_eq!((h.handler_pc, h.stack_depth, h.reg_base), (18, 3, 10));
                assert_eq!(h.func_id, FunctionId(if limit < 20 { 3 } else { 4 }));
            } else {
                assert!(handler.is_none());
            }
        }
        let (a, b) = (&fast.state, &wire.state);
        assert_eq!(a.pc(), b.pc(), "limit {limit}");
        assert_eq!(a.call_stack.depth(), b.call_stack.depth());
        assert_eq!(a.call_stack.current().unwrap().function, b.call_stack.current().unwrap().function);
        assert_eq!(a.registers.top(), b.registers.top());
        for slot in 0..a.registers.top() as u32 {
            assert_eq!(a.registers.get_absolute(slot).to_bits(), b.registers.get_absolute(slot).to_bits());
            assert_eq!(a.registers.get_generation_epoch(slot), b.registers.get_generation_epoch(slot));
        }
    }
}

#[test]
fn closed_call_selection_rechecks_witness_and_retires_exact_slots() {
    use crate::instruction::MathSubOpcode::{ExpF64, LogF64, SinF64, SqrtF64};
    for op in [SinF64, SqrtF64, ExpF64, LogF64] {
        for x in [-0.0f64, 2.25, 0.000001] {
            let mut fast = closed_machine(op);
            let mut slow = closed_machine(op);
            let a = enter(&mut fast, Value::from_f64(x));
            let b = enter(&mut slow, Value::from_f64(x));
            let (steps, expected) = sequential(b);
            let (_, out) = terminal_return(a, ROOT).expect("selected closed edge");
            let DispatchResult::FinalReturn(actual) = out.unwrap() else {
                panic!("wrong exit")
            };
            assert_eq!(actual.bits(), expected.bits());
            assert_eq!(a.global_instruction_count, steps);
            assert_eq!(steps, 10);
            for s in [&mut *a, &mut *b] {
                assert_eq!(s.registers.top(), 0);
                assert!(s.exception_handlers.is_empty());
                assert!(s.call_stack.current_generic_witnesses().is_none());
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
fn closed_call_refuses_unpaid_fuel_wrong_or_missing_receipt_and_pending_cancel() {
    use crate::instruction::MathSubOpcode::SqrtF64;
    let mut vm = closed_machine(SqrtF64);
    let initial = Value::from_f64(4.0);
    let s = enter(&mut vm, initial);
    for limit in 1..10 {
        s.config.max_instructions = limit;
        assert!(terminal_return(s, ROOT).is_none());
        assert_eq!(s.pc(), 0);
        assert_eq!(s.get_reg(Reg(0)), initial);
        assert_eq!(s.global_instruction_count, 1);
        assert!(s.exception_handlers.is_empty());
    }
    s.config.max_instructions = 0;
    s.global_instruction_count = POLL_MASK;
    s.config.cancel_flag = Some(std::sync::Arc::new(std::sync::atomic::AtomicBool::new(
        true,
    )));
    assert!(terminal_return(s, ROOT).is_none());
    assert_eq!(s.global_instruction_count, POLL_MASK);
    s.config.cancel_flag = None;
    let edge = &mut s.transient.leaves.terminal.plans[0].calls[0];
    edge.witness = Some(TypeId::U64);
    assert!(terminal_return(s, ROOT).is_none());
    s.transient.leaves.terminal.plans[0].calls[0].witness = Some(TypeId::FLOAT);
    s.direct_calls = Default::default();
    assert!(terminal_return(s, ROOT).is_none());
    assert_eq!(s.pc(), 0);
    assert_eq!(s.get_reg(Reg(0)), initial);
}

#[test]
fn closed_math_respects_drop_work_even_for_a_trivial_witness() {
    use crate::instruction::MathSubOpcode::{ExpF64, LogF64};
    for op in [ExpF64, LogF64] {
        let mut vm = closed_machine(op);
        let input = Value::from_f64(2.0);
        let s = enter(&mut vm, input);
        let work = s.config.typed_copy_limits.max_work;
        let generation = s.registers.get_generation_epoch(0);
        // A valid closed plan is already selected. Recheck the work
        // limit on every entry, including the drop in the child frame.
        assert!(super::lookup(s, ROOT).is_some());
        s.config.typed_copy_limits.max_work = 0;
        assert!(terminal_return(s, ROOT).is_none());
        assert_eq!((s.pc(), s.global_instruction_count), (0, 1));
        assert_eq!(s.get_reg(Reg(0)).bits(), input.bits());
        assert_eq!(s.registers.get_generation_epoch(0), generation);
        assert!(s.exception_handlers.is_empty());
        s.config.typed_copy_limits.max_work = work;
        assert!(terminal_return(s, ROOT).is_some());
        assert_eq!(s.global_instruction_count, 10);
    }
}

#[test]
fn unbound_type_vectors_and_incomplete_exception_landing_pads_are_rejected() {
    use super::closed::{check_call, cleanup};
    let closed = [
        Opcode::CallG as u8,
        2,
        1,
        1,
        crate::bytecode::CONCRETE_TYPE_TAG,
        TypeId::FLOAT.0 as u8,
        1,
        1,
    ];
    assert!(check_call(&closed, 0).is_some());
    for (pos, byte) in [(3, 0), (3, 2), (4, 1), (4, 2)] {
        let mut open = closed;
        open[pos] = byte;
        assert!(check_call(&open, 0).is_none());
    }
    let mut bytes = Default::default();
    crate::bytecode::encode_instruction(&I::RethrowException, &mut bytes);
    assert!(cleanup(&bytes, 0, 3, Some(TypeId::FLOAT)).is_some());
    bytes.push(Opcode::Ret as u8);
    assert!(cleanup(&bytes, 0, 3, Some(TypeId::FLOAT)).is_none());
}

#[test]
fn word_poll_terminal_bits() {
    use std::sync::{Arc, atomic::AtomicBool};
    use std::time::{Duration, Instant};

    let mut vm = machine(BitwiseOp::And, !SIGN);
    let mut reference = machine(BitwiseOp::And, !SIGN);
    let x = Value::from_f64(-1.25);
    let (steps, expected) = sequential(enter(&mut reference, x));
    let s = enter(&mut vm, x);
    let opening = s.heap.stats().clone();
    let generation = s.registers.get_generation_epoch(0);
    // The first instruction of the real frame has already been charged.
    let start = 257 - steps;
    s.global_instruction_count = start;
    let live = Instant::now() + Duration::from_secs(60);
    let before = Value::from_i64(i64::MAX).bits();
    for (cancel, expired, limit) in [
        (Some(false), false, 256),
        (Some(true), false, 256),
        (None, true, 256),
        (None, false, 255),
    ] {
        s.dispatch_deadline = Some(if expired { Instant::now() } else { live });
        s.config.cancel_flag = cancel.map(|flag| Arc::new(AtomicBool::new(flag)));
        s.config.max_instructions = limit;
        assert!(terminal_return(s, ROOT).is_none());
        assert_eq!((s.pc(), s.global_instruction_count), (0, start));
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.get_reg(Reg(0)), x);
        assert_eq!(s.registers.get_generation_epoch(0), generation);
        assert!(s.get_reg(Reg(3)).is_unit());
    }
    s.config.max_instructions = 256;
    let (_, result) = terminal_return(s, ROOT).expect("non-growing terminal");
    let DispatchResult::FinalReturn(actual) = result.unwrap() else {
        panic!("missing terminal return")
    };
    assert_eq!(actual.bits(), expected.bits());
    assert_eq!(s.global_instruction_count, 256);
    assert_eq!(s.call_stack.depth(), 0);
    assert_eq!(s.heap.stats().total_allocs, opening.total_allocs);
    assert_eq!(s.heap.stats().total_frees, opening.total_frees);
    assert_eq!(Value::from_i64(i64::MAX).bits(), before + 1);
}

#[test]
fn word_poll_selected_bits() {
    use std::sync::{Arc, atomic::AtomicBool};
    use std::time::{Duration, Instant};

    for (method, opcode) in [(false, Opcode::Call), (true, Opcode::CallM)] {
        for (cancel, limit) in [(None, 256), (Some(false), 256), (Some(true), 256), (None, 255)] {
            let mut vm = edge(method, false);
            let input = Value::from_f64(-3.25);
            let s = start_edge(&mut vm, CALLER, input);
            let opening = s.heap.stats().clone();
            s.config.cancel_flag = cancel.map(|flag| Arc::new(AtomicBool::new(flag)));
            // The Call was paid. No instruction of its body was paid yet.
            let start = 256 - u64::from(s.transient.leaves.terminal.plans[0].steps);
            s.global_instruction_count = start;
            s.config.max_instructions = limit;
            s.dispatch_deadline = Some(Instant::now() + Duration::from_secs(60));
            let before = Value::from_i64(i64::MAX).bits();
            assert!(matches!(
                DISPATCH_TABLE[opcode as usize](s),
                Ok(DispatchResult::Continue)
            ));
            assert_eq!(s.heap.stats().total_allocs, opening.total_allocs);
            assert_eq!(s.heap.stats().total_frees, opening.total_frees);
            assert_eq!(Value::from_i64(i64::MAX).bits(), before + 1);
            if cancel.is_some() || limit < 256 {
                assert_eq!(s.call_stack.depth(), 2);
                assert_eq!(s.call_stack.current().unwrap().function, ROOT);
                assert_eq!((s.pc(), s.global_instruction_count), (0, start));
                assert_eq!(s.get_reg(Reg(0)), input);
            } else {
                assert_eq!(s.call_stack.depth(), 1);
                assert_eq!(s.global_instruction_count, 256);
                assert_eq!(s.get_reg(Reg(0)).try_as_f64(), Some(3.25));
            }
        }
    }
}

fn unary_program(op: crate::instruction::UnaryFloatOp) -> VbcModule {
    let mut module = VbcModule::new("unary_edge".into());
    function(
        &mut module,
        "transform",
        TypeId::FLOAT,
        TypeId::FLOAT,
        1,
        &[
            I::UnaryF { op, dst: Reg(0), src: Reg(0) },
            I::Ret { value: Reg(0) },
        ],
    );
    function(
        &mut module,
        "caller",
        TypeId::FLOAT,
        TypeId::FLOAT,
        CALLER_WIDTH,
        &[
            I::Call {
                dst: Reg(0),
                func_id: ROOT.0,
                args: RegRange::new(Reg(0), 1),
            },
            I::Ret { value: Reg(0) },
        ],
    );
    module
}

#[test]
fn unary_edges_match_ordinary_dispatch_and_charge_the_whole_call() {
    use crate::instruction::UnaryFloatOp as F;

    fn compare(op: F, x: f64, fused: bool) -> f64 {
        let input = Value::from_f64(x);
        let [mut fast, mut reference] = [false, true].map(|counted| {
            let mut vm = instantiate(unary_program(op));
            vm.execute_function_with_args(ROOT, &[Value::from_f64(1.25)]).unwrap();
            assert_eq!(vm.state.transient.leaves.terminal.plans.len(), 1, "{op:?}");
            vm.state.config.count_instructions = counted;
            vm
        });
        let a = start_edge(&mut fast, FLOAT_CALLER, input);
        let b = start_edge(&mut reference, FLOAT_CALLER, input);
        for (state, direct) in [(&mut *a, fused), (&mut *b, false)] {
            assert!(matches!(
                DISPATCH_TABLE[Opcode::Call as usize](state),
                Ok(DispatchResult::Continue)
            ));
            assert_eq!(state.call_stack.depth(), if direct { 1 } else { 2 }, "{op:?}");
            assert_eq!(state.global_instruction_count, if direct { 3 } else { 1 });
            assert_eq!(state.registers.get_absolute(1).try_as_i64(), Some(17));
            if !direct {
                assert_eq!(state.registers.get_absolute(0).bits(), input.bits());
            }
        }
        let (normal, expected) = sequential(b);
        let (remaining, actual) = sequential(a);
        assert_eq!(normal + 1, a.global_instruction_count + remaining);
        assert_eq!(actual.bits(), expected.bits(), "{op:?}({x})");
        actual.try_as_f64().unwrap()
    }

    for op in (0..=F::Recip as u8).map(|code| F::try_from(code).unwrap()) {
        let x = if op == F::Acosh { 1.5 } else { 0.5 };
        compare(op, x, true);
    }
    assert_eq!(compare(F::Abs, -0.0, true).to_bits(), 0);
    assert_eq!(compare(F::Neg, 0.0, true).to_bits(), SIGN);
    assert_eq!(compare(F::Abs, -3.625, true), 3.625);
    assert_eq!(compare(F::Recip, -0.0, true), f64::NEG_INFINITY);
    assert!(compare(F::Abs, f64::NAN, false).is_nan());
}

#[test]
fn nested_canonical_abs_retires_only_with_full_fuel_and_replays_under_jvp() {
    use crate::instruction::{MlSubOpcode, UnaryFloatOp};
    let mut m = VbcModule::new("nested_unary".into());
    let tangent = m.add_constant(Constant::Float(2.0));
    let ty = TypeId::FLOAT;
    let call = |func_id, dst, start| I::Call {
        dst: Reg(dst),
        func_id,
        args: RegRange::new(Reg(start), 1),
    };
    function(
        &mut m,
        "evaluate",
        ty,
        ty,
        WIDTH,
        &[
            I::Mov {
                dst: Reg(1),
                src: Reg(0),
            },
            call(1, 2, 1),
            I::Mov {
                dst: Reg(3),
                src: Reg(2),
            },
            I::Ret { value: Reg(3) },
        ],
    );
    let drop_input = || I::DropTyped {
        src: Reg(0),
        type_ref: TypeRef::Concrete(ty),
    };
    function(
        &mut m,
        "project",
        ty,
        ty,
        3,
        &[
            I::TryBegin { handler_offset: 6 },
            I::UnaryF {
                op: UnaryFloatOp::Abs,
                dst: Reg(1),
                src: Reg(0),
            },
            I::Mov {
                dst: Reg(2),
                src: Reg(1),
            },
            drop_input(),
            I::TryEnd,
            I::Ret { value: Reg(2) },
            drop_input(),
            I::RethrowException,
        ],
    );
    // ML envelope: subopcode, payload length, three one-byte registers.
    let jvp = |op: MlSubOpcode, dst, a, b| I::Raw {
        opcode: Opcode::MlExtended,
        data: vec![op as u8, 3, dst, a, b],
    };
    function(
        &mut m,
        "differentiate",
        ty,
        ty,
        5,
        &[
            I::LoadK {
                dst: Reg(1),
                const_id: tangent.0,
            },
            jvp(MlSubOpcode::JvpSeed, 2, 0, 1),
            call(ROOT.0, 3, 0),
            jvp(MlSubOpcode::JvpFinish, 4, 2, 3),
            I::Ret { value: Reg(4) },
        ],
    );

    let input = Value::from_f64(-3.25);
    let mut ordinary = instantiate(m.clone());
    let mut fast = instantiate(m);
    let b = enter(&mut ordinary, input);
    let (steps, expected) = sequential(b);
    assert_eq!(steps, 10);
    assert_eq!(expected.try_as_f64(), Some(3.25));
    let a = enter(&mut fast, input);
    a.config.max_instructions = steps - 1;
    assert!(terminal_return(a, ROOT).is_none());
    assert_eq!(a.transient.leaves.terminal.plans[0].calls.len(), 1);
    assert_eq!((a.pc(), a.global_instruction_count), (0, 1));
    assert_eq!(a.get_reg(Reg(0)).bits(), input.bits());
    assert!(a.get_reg(Reg(2)).is_unit());
    assert!(a.exception_handlers.is_empty());
    a.config.max_instructions = steps;
    let (_, outcome) = terminal_return(a, ROOT).expect("must consume the complete nested body");
    let DispatchResult::FinalReturn(value) = outcome.unwrap() else {
        panic!("wrong exit")
    };
    assert_eq!(value.bits(), expected.bits());
    assert_eq!(a.global_instruction_count, steps);
    assert!(a.exception_handlers.is_empty());
    a.transient.leave(false);
    a.config.max_instructions = 0;
    // A cached pure plan must not consume a live forward-mode call. A
    // primal-only shortcut gives zero here instead of sign(-3.25) * 2.
    let before = a.global_instruction_count;
    let derivative = fast
        .execute_function_with_args(FunctionId(2), &[input])
        .unwrap();
    assert_eq!(derivative.try_as_f64(), Some(-2.0));
    assert_eq!(fast.state.global_instruction_count - before, steps + 5);
    assert!(!fast.state.grad_recording && fast.state.scalar_recording.is_none());
}

fn conditional_module(literal: f64) -> VbcModule {
    use crate::instruction::CompareOp;
    let mut m = VbcModule::new("typed_join".into());
    let high = m.add_constant(Constant::Float(20.0));
    let low = m.add_constant(Constant::Float(literal));
    let ty = TypeId::FLOAT;
    let drop = || I::DropTyped { src: Reg(2), type_ref: TypeRef::Concrete(ty) };
    function(
        &mut m, "select", ty, ty, WIDTH,
        &[
            I::LoadK { dst: Reg(2), const_id: high.0 },
            I::CmpF { op: CompareOp::Gt, dst: Reg(3), a: Reg(0), b: Reg(2) },
            drop(),
            I::JmpNot { cond: Reg(3), offset: 3 },
            I::Mov { dst: Reg(1), src: Reg(0) },
            I::Jmp { offset: 4 },
            I::LoadK { dst: Reg(2), const_id: low.0 },
            I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(1), a: Reg(0), b: Reg(2) },
            drop(),
            I::Ret { value: Reg(1) },
        ],
    );
    function(
        &mut m, "caller", ty, ty, CALLER_WIDTH,
        &[
            I::Call { dst: Reg(0), func_id: ROOT.0, args: RegRange::new(Reg(0), 1) },
            I::Ret { value: Reg(0) },
        ],
    );
    m
}

#[test]
fn conditional_frame_pays_only_executed_drops_and_rejects_partial_fuel() {
    for x in [21.0, 20.0, -0.0, 0.0, f64::INFINITY, f64::NEG_INFINITY] {
        let input = Value::from_f64(x);
        let m = conditional_module(1.0);
        let mut fast = cold(m.clone());
        let mut slow = cold(m);
        let a = enter(&mut fast, input);
        let b = enter(&mut slow, input);
        let (steps, expected) = sequential(b);
        assert_eq!(steps, if x > 20.0 { 7 } else { 8 });
        let before = a.registers.get_generation_epoch(2);
        assert!(terminal_return(a, ROOT).is_none());
        for budget in 1..steps {
            a.config.max_instructions = budget;
            assert!(terminal_return(a, ROOT).is_none());
            assert_eq!((a.pc(), a.global_instruction_count), (0, 1));
            assert_eq!(a.registers.get_generation_epoch(2), before);
            assert!(a.get_reg(Reg(2)).is_unit());
            assert_eq!(a.get_reg(Reg(0)).bits(), input.bits());
        }
        a.config.max_instructions = 0;
        a.global_instruction_count = POLL_MASK - 1;
        a.config.cancel_flag = Some(std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false)));
        assert!(terminal_return(a, ROOT).is_none());
        assert_eq!((a.pc(), a.global_instruction_count), (0, POLL_MASK - 1));
        assert_eq!(a.registers.get_generation_epoch(2), before);
        a.config.cancel_flag = None;
        a.global_instruction_count = u64::MAX - 1;
        assert!(terminal_return(a, ROOT).is_none());
        assert_eq!((a.pc(), a.global_instruction_count), (0, u64::MAX - 1));
        a.global_instruction_count = 1;
        a.config.max_instructions = steps;
        a.config.trace_enabled = true;
        assert!(terminal_return(a, ROOT).is_none());
        a.config.trace_enabled = false;
        let (site, result) = terminal_return(a, ROOT).expect("admitted complete path");
        assert_eq!(a.module.bytecode[site], Opcode::Ret as u8);
        let DispatchResult::FinalReturn(result) = result.unwrap() else {
            panic!("expected complete return");
        };
        assert_eq!(result.bits(), expected.bits());
        assert_eq!(a.global_instruction_count, steps);
        a.registers.push_frame(WIDTH);
        b.registers.push_frame(WIDTH);
        for slot in 0..u32::from(WIDTH) {
            assert_eq!(a.registers.get_generation_epoch(slot), b.registers.get_generation_epoch(slot));
        }
    }
}

#[test]
fn conditional_private_call_rechecks_the_path_and_the_paid_handler_matches_dispatch() {
    let m = conditional_module(1.0);
    let mut fast = instantiate(m.clone());
    let mut slow = instantiate(m);
    for vm in [&mut fast, &mut slow] {
        // instantiate ran the first input. This second path prepares the
        // callee plan. start_edge checks the caller's convention below.
        let cache = &vm.state.transient.leaves.terminal;
        assert_eq!(cache.index.get(ROOT.0 as usize), Some(&super::SEEN));
        assert!(cache.plans.is_empty());
        vm.execute_function_with_args(ROOT, &[Value::from_f64(21.0)]).unwrap();
        assert_eq!(vm.state.transient.leaves.terminal.plans.len(), 1);
    }
    let input = Value::from_f64(20.0);
    let a = start_edge(&mut fast, FLOAT_CALLER, input);
    let b = start_edge(&mut slow, FLOAT_CALLER, input);
    b.config.count_instructions = true;
    let args = RegRange::new(Reg(0), 1);
    a.config.max_instructions = 9;
    let mut retirement = Default::default();
    {
        // The private graph has not yet paid for Call. Only the shorter
        // branch fits. Reuse the same binding but read the active input.
        let binding = super::PrivateCall::bind(a, ROOT, args, Reg(0)).unwrap();
        assert!(binding.evaluate(&mut retirement, |_, _| input).is_none());
        assert!(binding.evaluate(&mut retirement, |_, _| Value::from_bool(false)).is_none());
        let (dst, value, extra, delta) = binding.evaluate(&mut retirement, |_, _| Value::from_f64(21.)).unwrap();
        assert_eq!((dst, value.bits(), extra), (Reg(0), Value::from_f64(21.).bits(), 7));
        assert_eq!(delta, &[2, 2, 3, 2, 2, 2]);
    }
    a.config.max_instructions = 10;
    let binding = super::PrivateCall::bind(a, ROOT, args, Reg(0)).unwrap();
    let (_, result, extra, delta) = binding.evaluate(&mut retirement, |_, _| input).unwrap();
    assert_eq!((result.bits(), extra), (Value::from_f64(21.).bits(), 8));
    assert_eq!(delta, &[2, 2, 4, 2, 2, 2]);
    assert_eq!((a.pc(), a.global_instruction_count, a.get_reg(Reg(0)).bits()), (1, 1, input.bits()));

    a.config.max_instructions = 9;
    for s in [&mut *a, &mut *b] {
        assert!(matches!(DISPATCH_TABLE[Opcode::Call as usize](s), Ok(DispatchResult::Continue)));
    }
    assert_eq!(a.call_stack.depth(), 1);
    assert_eq!(b.call_stack.depth(), 2);
    assert_eq!(a.global_instruction_count, 9);
    let (left, actual) = sequential(a);
    let (right, expected) = sequential(b);
    assert_eq!((left, right), (1, 9));
    assert_eq!(actual.bits(), expected.bits());
    let width = CALLER_WIDTH + WIDTH;
    a.registers.push_frame(width);
    b.registers.push_frame(width);
    for slot in 0..u32::from(width) {
        assert_eq!(a.registers.get_generation_epoch(slot), b.registers.get_generation_epoch(slot));
    }
}

#[test]
fn conditional_does_not_speculate_the_other_arms_load_or_publish_failed_drops() {
    let literal = f64::from_bits(0x7ff9_0000_0000_0042);
    assert!(Value::try_from_f64_bits(literal.to_bits()).is_none());
    let mut vm = cold(conditional_module(literal));
    let s = enter(&mut vm, Value::from_f64(20.0));
    let initial = s.registers.get_generation_epoch(2);
    assert!(terminal_return(s, ROOT).is_none());
    assert!(terminal_return(s, ROOT).is_none());
    assert_eq!((s.pc(), s.global_instruction_count), (0, 1));
    assert_eq!(s.registers.get_generation_epoch(2), initial);
    assert!(s.get_reg(Reg(1)).is_unit() && s.get_reg(Reg(2)).is_unit());
    let x = Value::from_f64(21.0);
    s.set_reg(Reg(0), x);
    let (_, result) = terminal_return(s, ROOT).expect("unselected constant is not read");
    assert!(matches!(result, Ok(DispatchResult::FinalReturn(v)) if v.bits() == x.bits()));
    assert_eq!(s.global_instruction_count, 7);
}

#[test]
fn conditional_join_requires_matching_live_definitions_on_every_predecessor() {
    use crate::instruction::CompareOp;
    let vm = cold(conditional_module(1.));
    for src in [3, 4] {
        // The second incoming path supplies either a Bool or nothing.
        // Both are incompatible with the Float returned by the first.
        let mut code = VbcModule::new("invalid_join".into());
        encode_instructions_with_fixup(&[
            I::CmpF { op: CompareOp::Eq, dst: Reg(3), a: Reg(0), b: Reg(0) },
            I::JmpNot { cond: Reg(3), offset: 3 },
            I::Mov { dst: Reg(1), src: Reg(0) },
            I::Jmp { offset: 2 },
            I::Mov { dst: Reg(1), src: Reg(src) },
            I::Ret { value: Reg(1) },
        ], &mut code.bytecode);
        let mut plan = super::Plan { width: WIDTH, inputs: 1, ..Default::default() };
        assert!(super::selection::Graph::build(&vm.state, &code.bytecode, &mut plan).is_none());
    }
}

#[test]
fn conditional_requires_forward_instruction_boundaries_and_bounded_work() {
    use crate::bytecode::encode_instruction;
    use crate::instruction::CompareOp;
    let vm = cold(conditional_module(1.0));
    let valid = |code: &[u8]| {
        let mut plan = super::Plan { width: WIDTH, inputs: 1, ..Default::default() };
        super::selection::Graph::build(&vm.state, code, &mut plan).is_some()
    };
    let compare = || I::CmpF { op: CompareOp::Ge, dst: Reg(3), a: Reg(0), b: Reg(0) };
    for offset in [-7, -1, 1, 2] {
        let mut m = VbcModule::new("bad_target".into());
        encode_instruction(&compare(), &mut m.bytecode);
        encode_instruction(&I::JmpIf { cond: Reg(3), offset }, &mut m.bytecode);
        encode_instruction(&I::Ret { value: Reg(0) }, &mut m.bytecode);
        assert!(!valid(&m.bytecode));
    }
    // Fifteen diamonds create many paths but only 46 instructions.
    let mut ops = verum_common::List::new();
    for _ in 0..15 {
        ops.push(compare());
        ops.push(I::JmpNot { cond: Reg(3), offset: 2 });
        ops.push(I::Mov { dst: Reg(1), src: Reg(0) });
    }
    ops.push(I::Ret { value: Reg(0) });
    let mut m = VbcModule::new("joins".into());
    encode_instructions_with_fixup(ops.as_slice(), &mut m.bytecode);
    assert!(valid(&m.bytecode));
    let mut too_long = VbcModule::new("over_budget".into());
    for _ in 0..3 {
        encode_instruction(&compare(), &mut too_long.bytecode);
    }
    too_long.bytecode.extend_from_slice(&m.bytecode);
    assert!(!valid(&too_long.bytecode));
}

#[test]
fn conditional_direct_math_charges_the_selected_ops_and_rejects_a_predicate_input() {
    use crate::instruction::{CompareOp, MathSubOpcode};
    let body = |src: u8| {
        let mut m = VbcModule::new("conditional_math".into());
        let high = m.add_constant(Constant::Float(20.0));
        let one = m.add_constant(Constant::Float(1.0));
        function(
            &mut m, "select", TypeId::FLOAT, TypeId::FLOAT, WIDTH,
            &[
                I::LoadK { dst: Reg(2), const_id: high.0 },
                I::CmpF { op: CompareOp::Gt, dst: Reg(3), a: Reg(0), b: Reg(2) },
                I::JmpNot { cond: Reg(3), offset: 3 },
                I::Mov { dst: Reg(1), src: Reg(0) },
                I::Jmp { offset: 5 },
                I::MathExtended { sub_op: MathSubOpcode::ExpF64 as u8, operands: vec![1, src] },
                I::LoadK { dst: Reg(2), const_id: one.0 },
                I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(1), a: Reg(2), b: Reg(1) },
                I::MathExtended { sub_op: MathSubOpcode::LogF64 as u8, operands: vec![1, 1] },
                I::Ret { value: Reg(1) },
            ],
        );
        m
    };
    let m = body(0);
    for x in [21.0, 20.0, -0.0, f64::NEG_INFINITY] {
        let input = Value::from_f64(x);
        let mut wire = cold(m.clone());
        let mut fast = cold(m.clone());
        let (steps, expected) = sequential(enter(&mut wire, input));
        assert_eq!(steps, if x > 20.0 { 6 } else { 8 });
        let state = enter(&mut fast, input);
        assert!(terminal_return(state, ROOT).is_none());
        state.config.max_instructions = steps - 1;
        assert!(terminal_return(state, ROOT).is_none());
        assert_eq!((state.pc(), state.global_instruction_count), (0, 1));
        assert!(state.get_reg(Reg(1)).is_unit());
        state.config.max_instructions = steps;
        let (_, answer) = terminal_return(state, ROOT).expect("closed conditional math path");
        assert!(matches!(answer, Ok(DispatchResult::FinalReturn(v)) if v.bits() == expected.bits()));
        assert_eq!(state.global_instruction_count, steps);
    }
    let vm = cold(m);
    let mut plan = super::Plan { width: WIDTH, inputs: 1, ..Default::default() };
    assert!(super::selection::Graph::build(&vm.state, &body(3).bytecode, &mut plan).is_none());
}
