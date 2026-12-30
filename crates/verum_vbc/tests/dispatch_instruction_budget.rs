//! T6859. Seed the actual dispatcher at the boundary, without a long-running guest.
use std::sync::{Arc, atomic::AtomicBool};
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, Reg, VbcModule,
    bytecode::encode_instruction,
    interpreter::{
        DebugControl, DebugRunOutcome, InterpreterError, InterpreterState, dispatch_loop_debug,
        dispatch_loop_table,
    },
    value::Value,
};

fn frame(count: u64, limit: u64, only_return: bool) -> (InterpreterState, u32) {
    let mut module = VbcModule::new("budget".to_string());
    let name = module.intern_string("main");
    let mut second_pc = 0;
    if !only_return {
        encode_instruction(
            &Instruction::LoadSmallI {
                dst: Reg(0),
                value: 17,
            },
            &mut module.bytecode,
        );
        second_pc = module.bytecode.len() as u32;
        encode_instruction(
            &Instruction::LoadSmallI {
                dst: Reg(0),
                value: 23,
            },
            &mut module.bytecode,
        );
    }
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut module.bytecode);
    let id = module.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name,
        register_count: 1,
        bytecode_offset: 0,
        bytecode_length: module.bytecode.len() as u32,
        ..Default::default()
    });
    let mut state = InterpreterState::new(Arc::new(module));
    let base = state.registers.push_frame(1);
    state.call_stack.push_frame(id, 1, base, Reg(0)).unwrap();
    state.config.max_instructions = limit;
    state.config.count_instructions = true;
    state.global_instruction_count = count;
    state.set_reg(Reg(0), Value::from_i64(-7));
    (state, second_pc)
}

fn run(state: &mut InterpreterState, debug: bool) -> Result<Value, InterpreterError> {
    if !debug {
        return dispatch_loop_table(state);
    }
    match dispatch_loop_debug(state, |_, _, _| DebugControl::Continue)? {
        DebugRunOutcome::Terminated(value) => Ok(value),
        DebugRunOutcome::Stopped { .. } => panic!("unexpected debug stop"),
    }
}

fn refused(state: &mut InterpreterState, debug: bool, count: u64, limit: u64) {
    match run(state, debug) {
        Err(InterpreterError::InstructionLimitExceeded {
            count: seen,
            limit: cap,
        }) => {
            assert_eq!((seen, cap), (count, limit));
        }
        other => panic!("expected budget error, got {other:?}"),
    }
    assert_eq!(state.global_instruction_count, count);
}

#[test]
fn final_representable_step_can_return() {
    for debug in [false, true] {
        for limit in [0, u64::MAX] {
            let (mut state, _) = frame(u64::MAX - 1, limit, true);
            assert_eq!(run(&mut state, debug).unwrap().try_as_i64(), Some(-7));
            assert_eq!(state.global_instruction_count, u64::MAX);
            assert_eq!(state.stats.instructions, 1);
        }
    }
}

#[test]
fn unrepresentable_step_never_writes_a_register_or_advances_pc() {
    for debug in [false, true] {
        for limit in [0, u64::MAX] {
            for start in [u64::MAX - 1, u64::MAX] {
                let (mut state, second_pc) = frame(start, limit, false);
                let charged = start < u64::MAX;
                // Resuming through the other dispatcher must not grant a fresh step.
                for mode in [debug, !debug] {
                    refused(&mut state, mode, u64::MAX, u64::MAX);
                    assert_eq!(
                        state.call_stack.current().unwrap().pc,
                        if charged { second_pc } else { 0 }
                    );
                    assert_eq!(
                        state.get_reg(Reg(0)).try_as_i64(),
                        Some(if charged { 17 } else { -7 })
                    );
                    assert_eq!(state.stats.instructions, u64::from(charged));
                }
            }
        }
    }
}

#[test]
fn finite_attempt_count_and_cancellation_precedence_are_preserved() {
    for debug in [false, true] {
        let (mut state, second_pc) = frame(0, 1, false);
        refused(&mut state, debug, 2, 1);
        assert_eq!(state.call_stack.current().unwrap().pc, second_pc);
        assert_eq!(state.get_reg(Reg(0)).try_as_i64(), Some(17));
        assert_eq!(state.stats.instructions, 1);

        let (mut state, _) = frame(u64::MAX - 1, u64::MAX - 1, false);
        refused(&mut state, debug, u64::MAX, u64::MAX - 1);
        assert_eq!(state.stats.instructions, 0);
        assert_eq!(state.get_reg(Reg(0)).try_as_i64(), Some(-7));

        let (mut state, _) = frame(255, 255, false);
        state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
        refused(&mut state, debug, 256, 0);
        assert_eq!(state.stats.instructions, 0);
        assert_eq!(state.get_reg(Reg(0)).try_as_i64(), Some(-7));
    }
}

#[test]
fn debug_stop_precedes_even_an_exhausted_counter() {
    let (mut state, _) = frame(u64::MAX, 0, false);
    let stop = dispatch_loop_debug(&mut state, |_, _, _| DebugControl::Stop).unwrap();
    assert!(matches!(stop, DebugRunOutcome::Stopped { pc: 0, .. }));
    assert_eq!(state.global_instruction_count, u64::MAX);
    // A wrapping implementation would hit a spurious cancellation poll at zero.
    state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
    refused(&mut state, true, u64::MAX, u64::MAX);
    assert_eq!(state.stats.instructions, 0);
    assert_eq!(state.call_stack.current().unwrap().pc, 0);
    assert_eq!(state.get_reg(Reg(0)).try_as_i64(), Some(-7));
}
