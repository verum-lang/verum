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

// T6873. loop_body(100) issues 2 + 100 * 3 + 1 commands. Poll 256
// falls between the 85th increment and its comparison.
fn pending_op(vm: &Interpreter) -> I {
    let frame = vm.state.call_stack.current().expect("stopped frame");
    assert_eq!(frame.function, FunctionId(0));
    let f = vm.state.module.get_function(frame.function).unwrap();
    let start = f.bytecode_offset as usize;
    let wire = &vm.state.module.bytecode[start..start + f.bytecode_length as usize];
    let mut pc = frame.pc as usize;
    verum_vbc::bytecode::decode_instruction(wire, &mut pc).unwrap()
}

fn assert_before_poll_compare(vm: &Interpreter) {
    assert_steps(vm, 256, true);
    assert_eq!(vm.state.get_reg(Reg(0)).try_as_i64(), Some(85));
    assert!(matches!(
        pending_op(vm),
        I::CmpI { op: CompareOp::Lt, dst: Reg(2), a: Reg(0), b: Reg(1) }
    ));
}

#[test]
fn gc_threshold_controls_the_native_poll_without_losing_roots_or_steps() {
    for (due, limit) in [(false, 0), (true, 0), (true, 255)] {
        let mut vm = metered(&loop_body(100), limit, false);
        let root = vm.state.heap.alloc_byte_literal(b"root").unwrap().as_ptr();
        let dead = vm.state.heap.alloc_byte_literal(b"unrooted").unwrap().as_ptr();
        vm.state.user_tls_slots.insert(7, verum_vbc::Value::from_ptr(root));
        let live = vm.state.heap.object_count();
        let collections = vm.state.heap.stats().collections;
        vm.state.set_safepoint_gc_threshold(live + usize::from(!due));

        let result = vm.execute_function(FunctionId(0));
        if limit == 255 {
            // charge_step polls before rejecting the first unpaid operation.
            assert!(matches!(
                result,
                Err(InterpreterError::InstructionLimitExceeded { count: 256, limit: 255 })
            ));
            assert_before_poll_compare(&vm);
        } else {
            assert_eq!(result.unwrap().as_i64(), 100);
            assert_steps(&vm, 303, due);
        }
        assert_eq!(vm.state.heap.stats().collections - collections, u64::from(due));
        assert_eq!(vm.state.heap.object_count(), live - usize::from(due));
        assert!(vm.state.heap.contains(root));
        assert_eq!(vm.state.heap.contains(dead), !due);
    }
}

#[test]
fn gc_below_threshold_preserves_cancellation_and_deadline_polls() {
    for cancel in [true, false] {
        let mut vm = metered(&loop_body(100), 0, cancel);
        vm.state.set_safepoint_gc_threshold(usize::MAX);
        if !cancel {
            // Arm a real deadline without depending on a timeout race.
            vm.state.config.timeout_ms = 3_600_000;
        }
        let result = vm.execute_function(FunctionId(0));
        if cancel {
            assert!(matches!(
                result,
                Err(InterpreterError::InstructionLimitExceeded { count: 256, limit: 0 })
            ));
            assert_before_poll_compare(&vm);
        } else {
            assert_eq!(result.unwrap().as_i64(), 100);
            assert_steps(&vm, 303, true);
        }
        assert_eq!(vm.state.heap.stats().collections, 0);
    }
}

#[test]
fn gc_below_threshold_respects_finite_and_representable_step_limits() {
    for (start, limit, succeeds) in [
        (0, 302, false),
        (0, 303, true),
        (u64::MAX - 302, 0, false),
        (u64::MAX - 303, 0, true),
    ] {
        let mut vm = metered(&loop_body(100), limit, false);
        vm.state.set_safepoint_gc_threshold(usize::MAX);
        vm.state.global_instruction_count = start;
        let result = vm.execute_function(FunctionId(0));
        let count = start.saturating_add(303);
        if succeeds {
            assert_eq!(result.unwrap().as_i64(), 100);
        } else {
            let cap = if limit == 0 { u64::MAX } else { limit };
            assert!(matches!(
                result,
                Err(InterpreterError::InstructionLimitExceeded { count: n, limit: m })
                    if (n, m) == (count, cap)
            ));
            assert_eq!(vm.state.get_reg(Reg(0)).try_as_i64(), Some(100));
            assert!(matches!(pending_op(&vm), I::Ret { value: Reg(0) }));
        }
        // At most 303 representable commands cannot cover 100 worst-case
        // six-command segments. The native prefix must rejoin Tier 0.
        assert_steps(&vm, count, true);
        assert_eq!(vm.state.heap.stats().collections, 0);
    }
}
