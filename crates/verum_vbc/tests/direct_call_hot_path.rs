//! Direct calls must preserve the frame boundary, instruction accounting and fault PC.
use std::sync::atomic::AtomicBool;
use verum_common::List;
use verum_vbc::{
    FunctionId, Instruction, Value, VbcModule,
    bytecode::encode_instruction,
    encoding::{decode_reg, decode_reg_range, decode_varint},
    instruction::{BinaryIntOp, Reg, RegRange},
    interpreter::{
        DebugControl, DebugRunOutcome, Interpreter, InterpreterError, autodiff::TensorId,
        dispatch_loop_debug, dispatch_loop_table,
    },
    module::{FunctionDescriptor, ParamDescriptor},
    types::{StringId, TypeId, TypeRef},
};

fn function(m: &mut VbcModule, name: &str, registers: u16, parameters: u8, code: &[Instruction]) {
    let mut f = FunctionDescriptor::new(m.intern_string(name));
    f.id = FunctionId(m.functions.len() as u32);
    f.register_count = registers;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    for _ in 0..parameters {
        f.params.push(ParamDescriptor {
            name: StringId::EMPTY,
            type_ref: TypeRef::Concrete(TypeId::INT),
            is_mut: false,
            default: None,
            type_name: StringId::EMPTY,
        });
    }
    f.bytecode_offset = m.bytecode.len() as u32;
    for op in code {
        encode_instruction(op, &mut m.bytecode);
    }
    f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
    m.add_function(f);
    m.header.function_table_count = m.functions.len() as u32;
}

fn call(first: Reg, target: u32) -> Instruction {
    Instruction::Call {
        dst: first,
        func_id: target,
        args: RegRange::new(first, 2),
    }
}

fn program(first: Reg, target: u32, caller_size: u16) -> VbcModule {
    let mut m = VbcModule::new("direct".into());
    function(
        &mut m,
        "main",
        caller_size,
        0,
        &[
            Instruction::LoadSmallI {
                dst: first,
                value: 45,
            },
            Instruction::LoadSmallI {
                dst: Reg(first.0 + 1),
                value: 3,
            },
            call(first, target),
            call(first, target),
            Instruction::Ret { value: first },
        ],
    );
    while m.functions.len() < target as usize {
        function(&mut m, "padding", 0, 0, &[]);
    }
    function(
        &mut m,
        "step",
        3,
        2,
        &[
            Instruction::BinaryI {
                dst: Reg(2),
                op: BinaryIntOp::Sub,
                a: Reg(0),
                b: Reg(1),
            },
            Instruction::Ret { value: Reg(2) },
        ],
    );
    m
}

#[test]
fn compact_wide_and_growing_frames_match_recording_and_preserve_accounting() {
    for (first, target, caller_size) in [(0, 1, 2), (128, 128, 130), (129, 127, 1023)] {
        let module = program(Reg(first), target, caller_size);
        for recording in [false, true] {
            let mut vm = Interpreter::try_new_validated(module.clone().into()).unwrap();
            vm.state.config.count_instructions = true;
            vm.state.grad_recording = recording;
            if recording {
                // An ordinary integer argument must erase any recycled tape binding.
                vm.state
                    .grad_reg_nodes
                    .insert(u32::from(caller_size), (TensorId(7), 3.0_f64.to_bits()));
            }
            let result = vm.execute_function(FunctionId(0)).unwrap();
            assert_eq!(result.try_as_i64(), Some(39));
            assert!(
                !vm.state
                    .grad_reg_nodes
                    .contains_key(&u32::from(caller_size))
            );
            let stats = &vm.state.stats;
            assert_eq!((stats.instructions, stats.calls, stats.returns), (9, 2, 3));
            assert_eq!(vm.state.global_instruction_count, 9);
            assert_eq!(vm.state.registers.top(), 0);
        }
    }
}

#[test]
fn frame_validation_identifies_the_missing_callee_before_its_caller() {
    for debug in [false, true] {
        for (callee, expected) in [(99, 99), (1, 98)] {
            let mut vm = Interpreter::try_new_validated(program(Reg(1), 1, 3).into()).unwrap();
            let state = &mut vm.state;
            for id in [98, callee] {
                state
                    .call_stack
                    .push_frame(FunctionId(id), 3, 0, Reg(0))
                    .unwrap();
                state.registers.push_frame(3);
            }
            let result = if debug {
                dispatch_loop_debug(state, |_, _, _| panic!("executed an invalid frame"))
                    .map(|_| ())
            } else {
                dispatch_loop_table(state).map(|_| ())
            };
            assert!(matches!(
                result,
                Err(InterpreterError::FunctionNotFound(FunctionId(id))) if id == expected
            ));
            // The normal loop charges a dispatch attempt before validating
            // the frame. Neither loop may fetch or advance the first opcode.
            assert_eq!(state.call_stack.current().unwrap().pc, 0);
        }
    }
}

#[test]
fn debugger_sees_fresh_arguments_generations_and_empty_locals_at_each_entry() {
    let mut vm = Interpreter::try_new_validated(program(Reg(1), 1, 3).into()).unwrap();
    let state = &mut vm.state;
    state
        .call_stack
        .push_frame(FunctionId(0), 3, 0, Reg(0))
        .unwrap();
    state.registers.push_frame(3);
    let mut first_generation = None;
    let mut visits = 0;
    let outcome = dispatch_loop_debug(state, |state, id, pc| {
        if id == FunctionId(1) && pc == 0 {
            let base = state.reg_base();
            assert_eq!(base, 3);
            assert_eq!(state.get_reg(Reg(0)).try_as_i64(), Some(45 - 3 * visits));
            assert_eq!(state.get_reg(Reg(1)).try_as_i64(), Some(3));
            assert!(state.get_reg(Reg(2)).is_unit());
            let generation = state.registers.get_generation(base);
            if let Some(old) = first_generation {
                assert_eq!(generation, old + 2); // pop and push
            }
            first_generation = Some(generation);
            visits += 1;
        }
        DebugControl::Continue
    })
    .unwrap();
    assert_eq!(visits, 2);
    assert!(
        matches!(outcome, DebugRunOutcome::Terminated(value) if value.try_as_i64() == Some(39))
    );
}

#[test]
fn reused_windows_preserve_each_argument_and_renew_every_slot() {
    // Exercise every partition of a short window, both sides of its
    // boundary and a wide full argument range.
    for width in 1..=10u8 {
        for supplied in 0..=width {
            check_reused_window(width, supplied);
        }
    }
    for supplied in [0, 1, 128, 254, 255] {
        check_reused_window(255, supplied);
    }
}

fn check_reused_window(width: u8, supplied: u8) {
    let mut m = VbcModule::new("reuse".into());
    let dst = Reg(u16::from(supplied));
    let caller_size = dst.0 + 1;
    let width = u16::from(width);
    function(
        &mut m,
        "caller",
        caller_size,
        0,
        &[
            Instruction::Call {
                dst,
                func_id: 1,
                args: RegRange::new(Reg(0), supplied),
            },
            Instruction::Ret { value: dst },
        ],
    );
    function(
        &mut m,
        "callee",
        width,
        supplied,
        &[
            Instruction::LoadSmallI {
                dst: Reg(0),
                value: 17,
            },
            Instruction::Ret { value: Reg(0) },
        ],
    );
    let mut vm = Interpreter::try_new_validated(m.into()).unwrap();
    let state = &mut vm.state;
    state
        .call_stack
        .push_frame(FunctionId(0), caller_size, 0, Reg(0))
        .unwrap();
    state.registers.push_frame(caller_size);
    let input = |i: u16| Value::from_i64(-1 - i64::from(i));
    for i in 0..dst.0 {
        state.registers.set(0, Reg(i), input(i));
    }
    // Seed stale non-Unit bits and unequal generations in the entire
    // retired window, including the argument slots.
    let base = state.registers.push_frame(width);
    let mut previous = List::new();
    for i in 0..width {
        state.registers.set(base, Reg(i), Value::from_i64(42));
        let slot = base + u32::from(i);
        if i % 2 == 1 {
            state.registers.bump_generation(slot);
        }
        previous.push(state.registers.get_generation_epoch(slot));
    }
    state.registers.pop_frame(base);
    let mut visited = false;
    let outcome = dispatch_loop_debug(state, |state, id, pc| {
        if id == FunctionId(1) && pc == 0 {
            visited = true;
            assert_eq!(state.reg_base(), base);
            for i in 0..width {
                let expected = if i < dst.0 { input(i) } else { Value::unit() };
                assert_eq!(state.get_reg(Reg(i)).to_bits(), expected.to_bits());
                let (generation, epoch) = previous[usize::from(i)];
                assert_eq!(
                    state.registers.get_generation_epoch(base + u32::from(i)),
                    (generation + 2, epoch)
                );
            }
        }
        DebugControl::Continue
    })
    .unwrap();
    assert!(visited);
    assert!(matches!(outcome, DebugRunOutcome::Terminated(v) if v.try_as_i64() == Some(17)));
    assert_eq!(state.registers.top(), 0);
}

#[test]
fn a_direct_call_cannot_skip_the_next_budget_or_cancellation_poll() {
    for cancel in [false, true] {
        let mut vm = Interpreter::try_new_validated(program(Reg(0), 1, 2).into()).unwrap();
        let (count, limit) = if cancel {
            vm.state.global_instruction_count = 252;
            vm.state.config.cancel_flag = Some(AtomicBool::new(true).into());
            (256, 0)
        } else {
            vm.state.config.max_instructions = 3;
            (4, 3)
        };
        assert!(matches!(vm.execute_function(FunctionId(0)),
            Err(InterpreterError::InstructionLimitExceeded { count: n, limit: l }) if (n, l) == (count, limit)));
        assert_eq!(vm.state.call_stack.depth(), 2);
        assert_eq!(vm.state.pc(), 0);
    }
}

#[test]
fn stale_argument_still_reports_the_callee_and_original_caller_slot() {
    use verum_vbc::{
        interpreter::{CbgrTarget, CbgrViolationKind},
        types::{CbgrTier, Mutability},
    };
    let mut m = VbcModule::new("borrows".into());
    function(
        &mut m,
        "caller",
        2,
        0,
        &[
            Instruction::LoadSmallI {
                dst: Reg(0),
                value: 7,
            },
            Instruction::Ref {
                dst: Reg(1),
                src: Reg(0),
            },
            Instruction::DropRef { src: Reg(0) },
            Instruction::Call {
                dst: Reg(0),
                func_id: 1,
                args: RegRange::new(Reg(1), 1),
            },
            Instruction::Ret { value: Reg(0) },
        ],
    );
    function(
        &mut m,
        "read",
        2,
        1,
        &[
            Instruction::Deref {
                dst: Reg(1),
                ref_reg: Reg(0),
            },
            Instruction::Ret { value: Reg(1) },
        ],
    );
    m.functions[1].params[0].type_ref = TypeRef::Reference {
        inner: Box::new(TypeRef::Concrete(TypeId::INT)),
        mutability: Mutability::Immutable,
        tier: CbgrTier::Tier0,
    };
    let mut vm = Interpreter::try_new_validated(m.into()).unwrap();
    vm.state.enable_cbgr_diagnostics(1).unwrap();
    let error = vm.execute_function(FunctionId(0)).unwrap_err();
    let InterpreterError::CbgrPanic { failure, .. } = error else {
        panic!("expected stale argument, got {error:?}");
    };
    assert_eq!(failure.kind, CbgrViolationKind::GenerationMismatch);
    assert!(matches!(failure.target, CbgrTarget::Register(0)));
    let report = vm.state.cbgr_report().unwrap();
    assert_eq!(report.events.len(), 1);
    assert_eq!(
        (report.events[0].function_id, report.events[0].pc),
        (Some(1), 0)
    );
}

#[test]
fn filesystem_probe_only_consumes_arguments_of_selected_path_operations() {
    use verum_vbc::{
        interpreter::{CbgrTarget, CbgrViolationKind},
        types::{CbgrTier, Mutability},
    };
    // Passing a stale reference is observable only when something reads it.
    // These VBC bodies deliberately ignore all arguments, including read(&Int).
    for (owner, name, ty, count, consumes_path) in [
        ("app", "read", TypeId::INT, 1, false),
        ("app", "read", TypeId::TEXT, 1, false),
        ("app", "ignore", TypeId::INT, 1, false),
        ("core.io.file", "read", TypeId::INT, 1, false),
        ("core.io.file", "ignore", TypeId::TEXT, 1, false),
        ("core.io.file", "write", TypeId::TEXT, 1, false),
        ("core.io.file", "read", TypeId::TEXT, 0, false),
        ("core.io.file", "read", TypeId::TEXT, 1, true),
        ("core.io.file", "core.io.file.read", TypeId::TEXT, 1, true),
    ] {
        let mut m = VbcModule::new("probe".into());
        function(
            &mut m,
            "caller",
            2,
            1,
            &[
                Instruction::Ref { dst: Reg(1), src: Reg(0) },
                Instruction::DropRef { src: Reg(0) },
                Instruction::Call {
                    dst: Reg(0),
                    func_id: 1,
                    args: RegRange::new(Reg(1), count),
                },
                Instruction::Ret { value: Reg(0) },
            ],
        );
        m.functions[0].params[0].type_ref = TypeRef::Concrete(ty);
        function(
            &mut m,
            name,
            2,
            count,
            &[
                Instruction::LoadSmallI { dst: Reg(1), value: 23 },
                Instruction::Ret { value: Reg(1) },
            ],
        );
        let origin = m.intern_string(owner);
        m.functions[1].origin_module = Some(origin);
        if let Some(first) = m.functions[1].params.first_mut() {
            first.type_ref = TypeRef::reference(
                TypeRef::Concrete(ty),
                Mutability::Immutable,
                CbgrTier::Tier0,
            );
        }
        let input = if ty == TypeId::INT {
            Value::from_i64(7)
        } else {
            Value::from_small_string("a").unwrap()
        };
        let mut vm = Interpreter::try_new_validated(m.into()).unwrap();
        vm.state.enable_cbgr_diagnostics(1).unwrap();
        for _ in 0..2 {
            let result = vm.execute_function_with_args(FunctionId(0), &[input]);
            let report = vm.state.cbgr_report().unwrap();
            if consumes_path {
                let Err(InterpreterError::CbgrPanic { failure, .. }) = result else {
                    panic!("expected stale path for {name}, got {result:?}");
                };
                assert_eq!(failure.kind, CbgrViolationKind::GenerationMismatch);
                assert!(matches!(failure.target, CbgrTarget::Register(0)));
                assert_eq!(report.events.len(), 1);
                assert_eq!((report.events[0].function_id, report.events[0].pc), (Some(0), 5));
                break;
            }
            assert_eq!(result.unwrap().try_as_i64(), Some(23), "{owner} {name}");
            assert!(report.events.is_empty());
        }
    }
}

#[test]
fn recursive_call_hits_depth_limit_before_allocating_an_extra_frame() {
    use verum_vbc::interpreter::InterpreterConfig;
    let mut m = VbcModule::new("recursion".into());
    function(
        &mut m,
        "recur",
        2,
        2,
        &[call(Reg(0), 0), Instruction::Ret { value: Reg(0) }],
    );
    let config = InterpreterConfig {
        max_stack_depth: 4,
        ..InterpreterConfig::default()
    };
    let mut vm = Interpreter::try_new_with_config(m.into(), config).unwrap();
    let args = [Value::from_i64(13), Value::from_i64(37)];
    let result = vm.execute_function_with_args(FunctionId(0), &args);
    assert!(matches!(
        result,
        Err(InterpreterError::StackOverflow {
            depth: 4,
            max_depth: 4
        })
    ));
    assert_eq!(vm.state.registers.top(), 8);
    assert_eq!(vm.state.call_stack.depth(), 4);
    assert_eq!(vm.state.get_reg(Reg(0)).try_as_i64(), Some(13));
    assert_eq!(vm.state.get_reg(Reg(1)).try_as_i64(), Some(37));
}

fn check_bad_call(m: VbcModule) {
    // Compare against independent, sequential reads bounded by the caller.
    let code = &m.bytecode[..m.functions[0].bytecode_length as usize];
    let mut next = 1;
    let mut expected_pc = next;
    let error = decode_reg(code, &mut next)
        .and_then(|_| {
            expected_pc = next;
            decode_varint(code, &mut next)
        })
        .and_then(|_| {
            expected_pc = next;
            decode_reg_range(code, &mut next)
        })
        .unwrap_err();
    assert!(verum_vbc::validate::validate_module(&m).is_err());
    // Trusted in-process execution still checks every operand at dispatch.
    let mut vm = Interpreter::new(m.into());
    let actual = vm.execute_function(FunctionId(0)).unwrap_err();
    assert!(
        matches!(&actual, InterpreterError::InvalidBytecode { pc, message }
        if *pc == expected_pc && message == &error.to_string()),
        "{actual:?}"
    );
    assert_eq!(vm.state.pc() as usize, expected_pc);
    assert_eq!(vm.state.call_stack.depth(), 1);
}

#[test]
fn truncation_and_varint_overflow_keep_the_first_failed_operand_pc() {
    let mut m = VbcModule::new("broken".into());
    function(&mut m, "caller", 130, 0, &[call(Reg(128), 128)]);
    // Keep the missing bytes in the module, just beyond this function's bounds.
    for end in 1..m.bytecode.len() {
        m.functions[0].bytecode_length = end as u32;
        check_bad_call(m.clone());
    }
    m.bytecode.truncate(3); // opcode and two-byte destination
    m.bytecode.extend_from_slice(&[0x80; 10]);
    m.functions[0].bytecode_length = m.bytecode.len() as u32;
    check_bad_call(m);
}
