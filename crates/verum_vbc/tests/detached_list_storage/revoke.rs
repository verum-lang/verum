//! A suspend exposes both descriptor and table to the host. Neither
//! permission can be revived by a subsequent, otherwise valid return.
use super::*;
use verum_vbc::{
    Value,
    interpreter::{InterpreterError, OBJECT_HEADER_SIZE, dispatch_loop_table},
};

#[test]
fn pausing_while_a_reader_holds_a_shared_table_revokes_both_grants() {
    let args = ["*", "+"].map(|s| Value::from_small_string(s).unwrap());
    for warm in [false, true] {
        let mut vm = build(Mode::Private, true, Some(loans::Case::Shared));
        if warm {
            vm.execute_function_with_args(FunctionId(0), &args).unwrap();
        }
        let before = vm.state.heap.stats().total_frees;
        // Two AsBytes, one Call, eight producer instructions and six
        // caller instructions up to and including the second Call.
        let budget = vm.state.global_instruction_count + 17;
        vm.state.config.max_instructions = budget;
        let stopped = vm.execute_function_with_args(FunctionId(0), &args);
        assert!(
            matches!(stopped, Err(InterpreterError::InstructionLimitExceeded { count, limit })
            if limit == budget && count == budget + 1)
        );
        let state = &mut vm.state;
        let frame = state.call_stack.current().unwrap();
        assert_eq!((frame.function, frame.pc), (FunctionId(4), 0));
        let bytes = state.get_reg(Reg(0));
        let table = state.get_reg(Reg(1));
        assert!(table.is_cbgr_regref());
        let owner = state.registers.get_absolute(table.cbgr_regref_abs());
        let payload = |v: Value| v.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE);
        let header = state.heap.get_object(payload(owner)).unwrap();
        let backing = Value::from_bits(u64::from_ne_bytes(
            header.data_slice()[16..24].try_into().unwrap(),
        ));
        state.config.max_instructions = 0;
        dispatch_loop_table(state).unwrap();
        assert_eq!(state.heap.stats().total_frees - before, 1);
        assert!(state.heap.get_object(payload(bytes)).is_some());
        let storage = state.heap.get_object(payload(backing)).unwrap();
        let data = storage.data_slice();
        let first = Value::from_bits(u64::from_ne_bytes(data[..8].try_into().unwrap()));
        assert_eq!(first.try_as_i64(), Some(42));
    }
}
