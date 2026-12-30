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
    target_arch = "aarch64",
    any(target_os = "linux", target_os = "macos")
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
