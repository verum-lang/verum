//! T6888. Hold scalar bytecode fixed while changing the direct Call selector.
//! The interpreter can replace a caller slot or produce a non-scalar carrier
//! even when the descriptor and bytecode of the ordinary body say Int.
use std::sync::Arc;
use verum_common::Maybe;
use verum_vbc::{
    Value,
    bytecode::encode_instruction,
    instruction::{BinaryIntOp, Instruction as I, Reg, RegRange},
    interpreter::{Interpreter, InterpreterConfig, InterpreterError, InterpreterImage},
    jit::{JitCache, JitPolicy, LiveFrameExits},
    module::{FunctionDescriptor, FunctionId, ParamDescriptor, VbcModule},
    typed_facts::TypedExecutionFacts,
    types::{TypeId, TypeRef},
};

const ENTRY: FunctionId = FunctionId(0);
const ARG: Reg = Reg(0);
const RESULT: Reg = Reg(1);
const ORDINARY: &str = "foreign.identity";
const UPPER: &str = "foreign.Char.make_ascii_uppercase";
const NATIVE: bool = cfg!(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "linux", target_os = "macos", target_os = "freebsd", target_os = "windows")
));

fn image(name: &str, input: Maybe<i64>, output: Reg, trap_before_call: bool) -> InterpreterImage {
    let mut m = VbcModule::new("call_parity".into());
    let mut caller = FunctionDescriptor::new(m.intern_string("caller"));
    caller.id = ENTRY;
    caller.return_type = TypeRef::Concrete(TypeId::INT);
    caller.register_count = 2;
    let mut emit = |op| encode_instruction(&op, &mut m.bytecode);
    emit(I::LoadI {
        dst: ARG,
        value: input.unwrap_or(97),
    });
    if trap_before_call {
        emit(I::LoadI {
            dst: RESULT,
            value: 0,
        });
        emit(I::BinaryI {
            op: BinaryIntOp::Div,
            dst: ARG,
            a: ARG,
            b: RESULT,
        });
    }
    emit(I::Call {
        dst: RESULT,
        func_id: 1,
        args: RegRange {
            start: ARG,
            count: u8::from(input.is_some()),
        },
    });
    emit(I::Ret { value: output });
    caller.bytecode_length = m.bytecode.len() as u32;
    m.add_function(caller);

    let mut callee = FunctionDescriptor::new(m.intern_string(name));
    callee.id = FunctionId(1);
    callee.return_type = TypeRef::Concrete(TypeId::INT);
    callee.register_count = 1;
    callee.bytecode_offset = m.bytecode.len() as u32;
    if input.is_some() {
        callee.params.push(ParamDescriptor {
            name: m.intern_string("x"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
    } else {
        encode_instruction(
            &I::LoadI {
                dst: ARG,
                value: 97,
            },
            &mut m.bytecode,
        );
    }
    encode_instruction(&I::Ret { value: ARG }, &mut m.bytecode);
    callee.bytecode_length = m.bytecode.len() as u32 - callee.bytecode_offset;
    m.add_function(callee);
    m.header.function_table_count = 2;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    InterpreterImage::from_linked(Arc::new(m)).unwrap()
}

fn vm(image: InterpreterImage, jit_policy: JitPolicy, max_instructions: u64) -> Interpreter {
    image
        .instantiate(InterpreterConfig {
            jit_policy,
            timeout_ms: 0,
            max_instructions,
            count_instructions: false,
            cancel_flag: None,
            ..Default::default()
        })
        .unwrap()
}

fn exits(vm: &Interpreter) -> LiveFrameExits {
    vm.state
        .baseline_jit()
        .map(JitCache::live_frame_exits)
        .unwrap_or_default()
}

fn check(name: &str, input: Maybe<i64>, output: Reg, expected: Value) {
    let make = || image(name, input, output, false);
    let plain = vm(make(), JitPolicy::Disabled, 0)
        .execute_function(ENTRY)
        .unwrap();
    assert_eq!(
        plain.to_bits(),
        expected.to_bits(),
        "Tier 0 {name} {output:?}"
    );
    let mut native = vm(make(), JitPolicy::AllowNative, 0);
    let actual = native.execute_function(ENTRY).unwrap();
    let observed = exits(&native);
    assert_eq!(
        actual.to_bits(),
        plain.to_bits(),
        "{name} {output:?} {observed:?}"
    );
    if NATIVE && name == ORDINARY {
        // A native child reached from an interpreted parent can also count as
        // one exit. Require independent admission of the complete parent.
        let m = &native.state.module;
        assert!(JitCache::new(m, 2).get_or_compile(m, ENTRY).is_some());
        assert_eq!(
            observed,
            LiveFrameExits {
                returned: 1,
                deoptimized: 0
            }
        );
    } else {
        assert_eq!(observed.returned, 0, "{name} executed an ordinary body");
    }
}

#[test]
fn ordinary_direct_calls_reach_native_execution() {
    check(ORDINARY, Some(97), RESULT, Value::from_i64(97));
    check(ORDINARY, None, RESULT, Value::from_i64(97));
}

#[test]
fn char_mutators_change_the_argument_and_return_unit() {
    for (name, input, expected) in [(UPPER, 97, 65), ("Char.make_ascii_lowercase", 65, 97)] {
        check(name, Some(input), ARG, Value::from_i64(expected));
        check(name, Some(input), RESULT, Value::unit());
    }
}

#[test]
fn text_new_returns_empty_text_instead_of_the_scalar_body() {
    check(
        "foreign.Text.new",
        None,
        RESULT,
        Value::from_small_string("").unwrap(),
    );
}

#[test]
fn a_deopt_before_call_preserves_the_first_failure() {
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let mut machine = vm(image(ORDINARY, Some(97), RESULT, true), policy, 0);
        assert!(matches!(
            machine.execute_function(ENTRY),
            Err(InterpreterError::DivisionByZero)
        ));
        let observed = exits(&machine);
        assert_eq!(observed.returned, 0);
        assert_eq!(
            observed.deoptimized,
            u64::from(NATIVE && policy == JitPolicy::AllowNative)
        );
    }
}

#[test]
fn metered_calls_charge_only_the_selected_route() {
    // Three caller instructions. Only the ordinary target adds its Ret.
    for (name, steps, expected) in [(ORDINARY, 4, 97), (UPPER, 3, 65)] {
        for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
            for limit in 1..=steps {
                let mut machine = vm(image(name, Some(97), ARG, false), policy, limit);
                let result = machine.execute_function(ENTRY);
                if limit == steps {
                    assert_eq!(result.unwrap().try_as_i64(), Some(expected));
                } else {
                    assert!(
                        matches!(result, Err(InterpreterError::InstructionLimitExceeded {
                        count, limit: actual
                    }) if actual == limit && count == limit + 1)
                    );
                }
                assert_eq!(machine.state.global_instruction_count, steps.min(limit + 1));
            }
        }
    }
}

// A Call encodes at most 255 arguments. Its first source here is r1,
// so the last argument can be in r255. The outer descriptor deliberately
// exceeds the native window, isolating the child's live and direct paths.
fn window_image(arity: u8, width: u16) -> InterpreterImage {
    use verum_vbc::jit::verify::MAX_JIT_REGISTERS;
    let mut m = VbcModule::new("wide_window".into());
    let n = u16::from(arity);
    for (id, name, params, registers) in [
        (ENTRY, "wide", n, width),
        (FunctionId(1), "outer", n + 1, MAX_JIT_REGISTERS + 1),
    ] {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = id;
        f.register_count = registers;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        f.bytecode_offset = m.bytecode.len() as u32;
        for i in 0..params {
            f.params.push(ParamDescriptor {
                name: m.intern_string(&format!("p{i}")),
                type_ref: f.return_type.clone(),
                ..Default::default()
            });
        }
        let dst = Reg(registers - 1);
        let mut emit = |op| encode_instruction(&op, &mut m.bytecode);
        if id == ENTRY {
            emit(I::BinaryI {
                op: BinaryIntOp::Sub,
                dst: ARG,
                a: ARG,
                b: Reg(63),
            });
            emit(I::BinaryI {
                op: BinaryIntOp::Mul,
                dst: ARG,
                a: ARG,
                b: Reg(64),
            });
            emit(I::BinaryI {
                op: BinaryIntOp::Add,
                dst,
                a: ARG,
                b: Reg(n - 1),
            });
        } else {
            emit(I::Call {
                dst,
                func_id: ENTRY.0,
                args: RegRange::new(Reg(1), arity),
            });
        }
        emit(I::Ret { value: dst });
        f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
        assert_eq!(m.add_function(f), id);
    }
    m.header.function_table_count = 2;
    m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
    InterpreterImage::from_linked(Arc::new(m)).unwrap()
}

#[test]
fn wide_argument_windows_agree_at_live_direct_and_metered_entries() {
    use verum_common::List;
    use verum_vbc::jit::{
        CompiledScalarRegion, JitCompileError, NativeExit,
        exec_mem::ExecMemError,
        verify::{JitRejectReason, MAX_JIT_REGISTERS as MAX},
    };
    for (arity, width) in [(65, 65), (65, MAX), (u8::MAX, MAX), (u8::MAX, MAX + 1)] {
        let mut machine = vm(window_image(arity, width), JitPolicy::AllowNative, 0);
        let m = machine.state.module();
        let code =
            match CompiledScalarRegion::compile(JitPolicy::AllowNative, m, ENTRY, &m.typed_facts) {
                Ok(code) if width <= MAX => Some(code),
                Err(JitCompileError::Rejected(JitRejectReason::RegisterWindowTooLarge {
                    register_count,
                    limit: MAX,
                })) if register_count == width && width > MAX => None,
                Err(JitCompileError::ExecMem(
                    ExecMemError::UnsupportedTarget(_) | ExecMemError::HostPermissionDenied(_),
                )) if width <= MAX => None,
                Ok(_) => panic!("admitted oversized window of {width} words"),
                Err(e) => panic!("unexpected rejection at {arity}/{width}: {e:?}"),
            };
        let mut oracle = vm(window_image(arity, width), JitPolicy::Disabled, 0);
        for sign in [1_i64, -3] {
            let raw = List::from_iter((0..arity).map(|i| sign * (11 + i64::from(i))));
            let want = (raw[0] - raw[63]) * raw[64] + raw[usize::from(arity) - 1];
            if let Some(code) = &code {
                assert!(matches!(
                    code.execute(&raw.as_slice()[1..], 0),
                    Err(InterpreterError::InvalidOperand { .. })
                ));
                assert!(
                    matches!(code.execute(raw.as_slice(),0).unwrap(),NativeExit::Returned { value,.. } if value == want)
                );
            }
            let mut args = List::from(vec![Value::from_i64(-9999)]);
            args.extend(raw.iter().copied().map(Value::from_i64));
            for (id, input, cost) in [
                (ENTRY, &args.as_slice()[1..], 4),
                (FunctionId(1), args.as_slice(), 6),
            ] {
                let expected = oracle.execute_function_with_args(id, input).unwrap();
                assert_eq!(expected.try_as_i64(), Some(want));
                for metered in [false, true] {
                    let before = exits(&machine);
                    let start = machine.state.global_instruction_count;
                    machine.state.config.max_instructions = if metered { start + cost } else { 0 };
                    let actual = machine.execute_function_with_args(id, input).unwrap();
                    assert_eq!(actual.to_bits(), expected.to_bits());
                    assert_eq!(machine.state.call_stack.depth(), 0);
                    assert_eq!(machine.state.registers.top(), 0);
                    let after = exits(&machine);
                    assert_eq!(after.returned, before.returned + u64::from(code.is_some()));
                    assert_eq!(after.deoptimized, before.deoptimized);
                    // Unmetered direct entry charges only the caller's Call
                    // and Ret. A pushed native frame would add one charge.
                    let charged = if metered || code.is_none() {
                        cost
                    } else if id == ENTRY {
                        1
                    } else {
                        2
                    };
                    assert_eq!(machine.state.global_instruction_count - start, charged);
                }
            }
        }
    }
}

#[test]
fn tracing_must_observe_the_ordinary_call_even_with_jit_enabled() {
    // Trace flags are read once per process. Isolate this check from the
    // native admission tests, even under the parallel Rust test harness.
    if std::env::var_os("VERUM_TRACE_CALLS").is_some() {
        let mut machine = vm(
            image(ORDINARY, Some(97), RESULT, false),
            JitPolicy::AllowNative,
            0,
        );
        assert_eq!(
            machine.execute_function(ENTRY).unwrap().try_as_i64(),
            Some(97)
        );
        assert_eq!(exits(&machine).returned, 0);
        return;
    }
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            std::thread::current().name().unwrap(),
            "--nocapture",
        ])
        .env("VERUM_TRACE_CALLS", "1")
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    assert!(
        output
            .stderr
            .windows(b"[trace-call] handler=Call func_id=1 ".len())
            .any(|w| w == b"[trace-call] handler=Call func_id=1 "),
        "{output:?}"
    );
}

#[test]
fn replaced_image_cannot_inherit_the_previous_scalar_call() {
    for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
        let mut machine = vm(image(ORDINARY, Some(97), ARG, false), policy, 0);
        assert_eq!(
            machine.execute_function(ENTRY).unwrap().try_as_i64(),
            Some(97)
        );
        for (name, expected) in [(UPPER, 65), (ORDINARY, 97), (UPPER, 65)] {
            machine.state.module = image(name, Some(97), ARG, false).module().clone();
            machine.reset();
            for _ in 0..2 {
                assert_eq!(
                    machine.execute_function(ENTRY).unwrap().try_as_i64(),
                    Some(expected)
                );
            }
        }
    }
}

#[test]
fn process_tracing_observes_each_decline() {
    if std::env::var_os("VERUM_TRACE_PROCESS").is_some() {
        let mut machine = vm(
            image("foreign.spawn_noop", Some(97), RESULT, false),
            JitPolicy::AllowNative,
            0,
        );
        for _ in 0..2 {
            assert_eq!(
                machine.execute_function(ENTRY).unwrap().try_as_i64(),
                Some(97)
            );
        }
        assert_eq!(exits(&machine).returned, 0);
        return;
    }
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            std::thread::current().name().unwrap(),
            "--nocapture",
        ])
        .env("VERUM_TRACE_PROCESS", "1")
        .output()
        .unwrap();
    assert!(output.status.success(), "{output:?}");
    let text = std::str::from_utf8(&output.stderr).unwrap();
    assert_eq!(
        text.matches("[process_runtime] called func_name='foreign.spawn_noop'")
            .count(),
        2,
        "{text}"
    );
}

#[test]
fn revoking_native_permission_blocks_cold_and_warm_entries() {
    use verum_vbc::jit::{CompiledScalarRegion, JitCompileError, exec_mem::ExecMemError};

    for callee_only in [false, true] {
        let mut program = image(ORDINARY, Some(97), RESULT, false);
        if callee_only {
            // Leave the parent in Tier 0 to exercise the zero-frame Call route.
            let mut module = Arc::clone(program.module());
            let m = Arc::make_mut(&mut module);
            let child = m.typed_facts.get(FunctionId(1)).unwrap().clone();
            m.typed_facts = TypedExecutionFacts::new();
            m.typed_facts.insert(child).unwrap();
            program = InterpreterImage::from_linked(module).unwrap();
        }
        let mut machine = vm(program, JitPolicy::AllowNative, 0);
        let execute = |machine: &mut Interpreter| {
            assert_eq!(machine.execute_function(ENTRY).unwrap().try_as_i64(), Some(97));
        };
        let bytes = |machine: &Interpreter| machine.state.baseline_jit().unwrap().arena_code_bytes();

        machine.state.config.jit_policy = JitPolicy::Disabled;
        execute(&mut machine);
        assert_eq!(bytes(&machine), 0);
        assert_eq!(exits(&machine), LiveFrameExits::default());

        machine.state.config.jit_policy = JitPolicy::AllowNative;
        execute(&mut machine);
        let warm = exits(&machine);
        let compiled = bytes(&machine);
        if warm.returned == 0 {
            let m = machine.state.module();
            assert!(matches!(
                CompiledScalarRegion::compile(
                    JitPolicy::AllowNative, m, FunctionId(1), &m.typed_facts,
                ),
                Err(JitCompileError::ExecMem(
                    ExecMemError::UnsupportedTarget(_) | ExecMemError::HostPermissionDenied(_)
                ))
            ));
        }

        machine.state.config.jit_policy = JitPolicy::Disabled;
        execute(&mut machine);
        assert_eq!(exits(&machine), warm);
        assert_eq!(bytes(&machine), compiled);

        // An interpreted caller must not bypass capture at its direct Call.
        machine.state.config.jit_policy = JitPolicy::AllowNative;
        machine.state.enable_cbgr_diagnostics(4).unwrap();
        execute(&mut machine);
        assert!(machine.state.cbgr_report().is_some());
        assert_eq!(exits(&machine), warm);
        assert_eq!(bytes(&machine), compiled);
    }

    let mut never_admitted = vm(image(ORDINARY, Some(97), RESULT, false), JitPolicy::Disabled, 0);
    never_admitted.state.config.jit_policy = JitPolicy::AllowNative;
    assert_eq!(never_admitted.execute_function(ENTRY).unwrap().try_as_i64(), Some(97));
    assert!(never_admitted.state.baseline_jit().is_none());
}

// T6929. The last two representable steps are LoadI and Call.
// Even without a configured limit the child must stop before its Ret.
#[test]
fn counter_ceiling_stops_frame_and_direct_call_at_the_child_entry() {
    for child_only in [false, true] {
        let mut module = Arc::clone(image(ORDINARY, Some(97), RESULT, false).module());
        if child_only {
            let m = Arc::make_mut(&mut module);
            let child = m.typed_facts.get(FunctionId(1)).unwrap().clone();
            m.typed_facts = TypedExecutionFacts::new();
            m.typed_facts.insert(child).unwrap();
        }
        for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
            for limit in [u64::MAX, 0] {
                let mut machine = vm(
                    InterpreterImage::from_linked(module.clone()).unwrap(),
                    policy,
                    limit,
                );
                machine.state.global_instruction_count = u64::MAX - 2;
                let result = machine.execute_function(ENTRY);
                assert!(
                    matches!(
                        result,
                        Err(InterpreterError::InstructionLimitExceeded {
                            count: u64::MAX,
                            limit: u64::MAX
                        })
                    ),
                    "{policy:?} {limit} {child_only}: {result:?}"
                );
                assert_eq!(machine.state.global_instruction_count, u64::MAX);
                let stack = &machine.state.call_stack;
                let frame = stack.current().unwrap();
                assert_eq!(
                    (stack.depth(), frame.function, frame.pc),
                    (2, FunctionId(1), 0)
                );
                assert_eq!(machine.state.get_reg(ARG).try_as_i64(), Some(97));
                assert_eq!(exits(&machine).returned, 0);
            }
        }
    }
}
