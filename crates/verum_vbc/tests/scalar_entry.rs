//! Observable boundaries of the public dispatcher, independent of profiling.
use std::sync::{Arc, atomic::AtomicBool};
use verum_vbc::{
    FunctionId, Instruction, Reg, TypeId, TypeRef, Value, VbcModule,
    bytecode::encode_instructions,
    interpreter::{Interpreter, InterpreterError, dispatch_loop_table_with_entry_depth},
    module::FunctionDescriptor,
};

fn activation(counted: bool) -> (Interpreter, [u32; 10]) {
    let mut module = VbcModule::new("entry".into());
    let mut main = FunctionDescriptor::new(module.intern_string("main"));
    main.id = FunctionId(0);
    main.register_count = 1;
    main.return_type = TypeRef::Concrete(TypeId::INT);
    let mut offsets = [0; 10];
    for value in 1..=9 {
        encode_instructions(
            &[Instruction::LoadI { dst: Reg(0), value }],
            &mut module.bytecode,
        );
        offsets[value as usize] = module.bytecode.len() as u32;
    }
    encode_instructions(&[Instruction::Ret { value: Reg(0) }], &mut module.bytecode);
    main.bytecode_length = module.bytecode.len() as u32;
    module.add_function(main);
    module.header.function_table_count = 1;
    let mut vm = Interpreter::try_new_validated(Arc::new(module)).unwrap();
    let state = &mut vm.state;
    state.config.count_instructions = counted;
    let base = state
        .call_stack
        .push_frame(FunctionId(0), 1, 0, Reg(0))
        .unwrap();
    assert_eq!(base, state.registers.push_frame(1));
    state.set_reg(Reg(0), Value::from_i64(0));
    (vm, offsets)
}

#[test]
fn continuing_at_the_entry_depth_returns_after_one_operation() {
    for counted in [true, false] {
        let (mut vm, offsets) = activation(counted);
        let state = &mut vm.state;
        let depth = state.call_stack.depth();
        for (i, offset) in offsets.iter().enumerate().skip(1) {
            let value = dispatch_loop_table_with_entry_depth(state, depth).unwrap();
            assert_eq!(value.try_as_i64(), Some(i as i64));
            assert_eq!(state.pc(), *offset);
            assert_eq!(state.global_instruction_count, i as u64);
            assert_eq!(state.call_stack.depth(), depth);
        }
    }
}

#[test]
fn cancellation_precedes_overlapping_fuel_at_each_window_alignment() {
    for counted in [true, false] {
        for previous in 247..=255 {
            let (mut vm, offsets) = activation(counted);
            let state = &mut vm.state;
            state.global_instruction_count = previous;
            state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
            state.config.max_instructions = 255;
            let result = dispatch_loop_table_with_entry_depth(state, 0);
            assert!(matches!(
                result,
                Err(InterpreterError::InstructionLimitExceeded {
                    count: 256,
                    limit: 0
                })
            ));
            let executed = 255 - previous;
            assert_eq!(state.pc(), offsets[executed as usize]);
            assert_eq!(state.get_reg(Reg(0)).try_as_i64(), Some(executed as i64));
            assert_eq!(state.global_instruction_count, 256);
            state.config.cancel_flag = None;
            state.config.max_instructions = 0;
            let result = dispatch_loop_table_with_entry_depth(state, 0).unwrap();
            assert_eq!(result.try_as_i64(), Some(9));
            assert_eq!(state.global_instruction_count, 256 + 10 - executed);
        }
    }
}
