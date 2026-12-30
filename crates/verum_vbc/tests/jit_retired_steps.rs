//! T6848. Machine entry, exact logical budget and native-to-VM recovery.
#![cfg(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux")))]

use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use verum_vbc::bytecode::encode_instructions_with_fixup;
use verum_vbc::instruction::{BinaryIntOp, CompareOp, Instruction as I, Reg, UnaryIntOp};
use verum_vbc::interpreter::{Interpreter, InterpreterConfig, InterpreterError, InterpreterImage};
use verum_vbc::jit::{JitPolicy, LiveFrameExits};
use verum_vbc::module::{FunctionDescriptor, FunctionId, VbcModule};
use verum_vbc::typed_facts::TypedExecutionFacts;
use verum_vbc::types::{TypeId, TypeRef};

fn metered(body: &[I], limit: u64, cancel: bool) -> Interpreter {
    let mut module = VbcModule::new("retired".into());
    let mut f = FunctionDescriptor::new(module.intern_string("steps"));
    f.id = FunctionId(0);
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.register_count = 4;
    f.bytecode_length = encode_instructions_with_fixup(body, &mut module.bytecode) as u32;
    module.add_function(f);
    module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
    let bytes = verum_vbc::serialize::serialize_interpreter_cache(&mut module).unwrap();
    let mut image = InterpreterImage::decode_cache(&bytes).unwrap();
    image.prepare_dispatch();
    let mut cfg = InterpreterConfig::default();
    cfg.jit_policy = JitPolicy::AllowNative;
    cfg.count_instructions = false;
    cfg.max_instructions = limit;
    cfg.timeout_ms = 0;
    cfg.cancel_flag = cancel.then(|| Arc::new(AtomicBool::new(true)));
    image.instantiate(cfg).unwrap()
}

fn loop_body(end: i64) -> [I; 6] {
    [
        I::LoadSmallI { dst: Reg(0), value: 0 },
        I::LoadI { dst: Reg(1), value: end },
        I::UnaryI { op: UnaryIntOp::Inc, dst: Reg(0), src: Reg(0) },
        I::CmpI { op: CompareOp::Lt, dst: Reg(2), a: Reg(0), b: Reg(1) },
        I::JmpIf { cond: Reg(2), offset: -2 },
        I::Ret { value: Reg(0) },
    ]
}

fn assert_steps(vm: &Interpreter, count: u64, deopt: bool) {
    assert_eq!(vm.state.global_instruction_count, count);
    let exits = vm.state.baseline_jit().unwrap().live_frame_exits();
    assert_eq!(
        exits,
        LiveFrameExits { returned: u64::from(!deopt), deoptimized: u64::from(deopt) },
    );
}

#[test]
fn returns_and_backedge_reentry_retire_the_same_33_commands() {
    // Two initial loads, ten triples of Inc/Cmp/Jmp, then Ret.
    for limit in [32, 33, 60] {
        let mut vm = metered(&loop_body(10), limit, false);
        let result = vm.execute_function(FunctionId(0));
        if limit == 32 {
            assert!(matches!(
                result,
                Err(InterpreterError::InstructionLimitExceeded { count: 33, limit: 32 })
            ));
        } else {
            assert_eq!(result.unwrap().as_i64(), 10);
        }
        assert_steps(&vm, 33, limit < 60);
    }
}

#[test]
fn guard_replays_only_the_fault_not_the_taken_branch_or_its_untaken_arm() {
    let body = [
        I::LoadSmallI { dst: Reg(0), value: 6 },
        I::LoadSmallI { dst: Reg(1), value: 0 },
        I::LoadTrue { dst: Reg(2) },
        I::JmpIf { cond: Reg(2), offset: 2 },
        I::LoadSmallI { dst: Reg(1), value: 2 },
        I::Nop,
        I::BinaryI { op: BinaryIntOp::Div, dst: Reg(3), a: Reg(0), b: Reg(1) },
        I::Ret { value: Reg(3) },
    ];
    let mut vm = metered(&body, 8, false);
    assert!(matches!(vm.execute_function(FunctionId(0)), Err(InterpreterError::DivisionByZero)));
    assert_steps(&vm, 6, true);
}

#[test]
fn cancellation_uses_the_first_dispatch_poll_even_if_the_step_limit_is_larger() {
    let mut vm = metered(&loop_body(1000), 4096, true);
    assert!(matches!(
        vm.execute_function(FunctionId(0)),
        Err(InterpreterError::InstructionLimitExceeded { count: 256, limit: 0 })
    ));
    assert_steps(&vm, 256, true);
}
