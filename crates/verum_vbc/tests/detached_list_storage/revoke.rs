//! A suspend exposes both descriptor and table to the host. Neither
//! permission can be revived by a subsequent, otherwise valid return.
use super::*;
use verum_vbc::{
    Value,
    interpreter::{InterpreterError, OBJECT_HEADER_SIZE, dispatch_loop_table},
};

#[test]
fn pausing_while_a_reader_holds_a_shared_table_revokes_both_grants() {
    check(loans::Case::Shared);
}

#[test]
fn integer_loan_cannot_survive_exposed_cbgr_reference() {
    check(loans::Case::Integer);
}

#[test]
fn suspending_before_the_first_view_denies_a_cached_integer_plan() {
    let args = ["*", "+"].map(|s| Value::from_small_string(s).unwrap());
    let mut vm = build(Mode::Private, true, Some(loans::Case::Guarded));
    vm.execute_function_with_args(FunctionId(0), &args).unwrap();
    let before = vm.state.heap.stats().clone();
    // is_empty and the taken JmpNot leave the frame just before AsBytes.
    let budget = vm.state.global_instruction_count + 2;
    vm.state.config.max_instructions = budget;
    assert!(matches!(
        vm.execute_function_with_args(FunctionId(0), &args),
        Err(InterpreterError::InstructionLimitExceeded { count, limit })
            if limit == budget && count == budget + 1
    ));
    assert_eq!(vm.state.heap.stats().total_allocs, before.total_allocs);
    assert!(vm.state.get_reg(Reg(3)).is_bool());
    vm.state.config.max_instructions = 0;
    let value = dispatch_loop_table(&mut vm.state).unwrap();
    assert_eq!(value.try_as_i64(), Some(85));
    let stats = vm.state.heap.stats();
    assert_eq!(stats.total_allocs - before.total_allocs, 4);
    assert_eq!(stats.total_frees - before.total_frees, 1);
}

fn check(case: loans::Case) {
    let args = ["*", "+"].map(|s| Value::from_small_string(s).unwrap());
    for warm in [false, true] {
        let mut vm = build(Mode::Private, true, Some(case));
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
