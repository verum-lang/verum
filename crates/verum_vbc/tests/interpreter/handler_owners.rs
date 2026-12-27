//! Returning or reusing a frame must not transfer its cleanup PC.
use super::{
    ExceptionHandler, InterpreterError, InterpreterState, handle_try_end, leave_frame,
    unwind_to_handler,
};
use crate::{FunctionId, TypeId, TypeRef, VbcModule, instruction::Reg};
use std::sync::Arc;

fn nested() -> InterpreterState {
    let mut state = InterpreterState::new(Arc::new(VbcModule::new("return.owner".into())));
    for _ in 0..2 {
        state
            .call_stack
            .push_frame(FunctionId(0), 4, 0, Reg(0))
            .unwrap();
        state.registers.push_frame(4);
    }
    state.set_pc(3);
    state
}

fn handler(depth: usize, pc: usize) -> ExceptionHandler {
    ExceptionHandler {
        stack_depth: depth,
        reg_base: (depth - 1) * 4,
        func_id: FunctionId(0),
        handler_pc: pc,
        grad_guard_watermark: 0,
        hessian_watermark: None,
    }
}

#[test]
fn invalid_owner_does_not_move_pc_or_unwind_the_caller() {
    let mut state = nested();
    state.exception_handlers.push(handler(1, 5));
    for bad in [
        ExceptionHandler {
            stack_depth: 0,
            ..handler(1, 4)
        },
        handler(3, 4),
        ExceptionHandler {
            reg_base: 4,
            ..handler(1, 4)
        },
        ExceptionHandler {
            func_id: FunctionId(7),
            ..handler(1, 4)
        },
    ] {
        assert!(matches!(
            unwind_to_handler(&mut state, bad),
            Err(InterpreterError::InvalidBytecode { .. })
        ));
        assert_eq!(state.pc(), 3);
        assert_eq!(state.call_stack.depth(), 2);
        assert_eq!(state.registers.top(), 8);
        assert_eq!(state.exception_handlers.len(), 1);
    }
    assert!(matches!(
        handle_try_end(&mut state),
        Err(InterpreterError::InvalidBytecode { .. })
    ));
    assert_eq!(state.exception_handlers.len(), 1);
    let target = state.exception_handlers.pop().unwrap();
    unwind_to_handler(&mut state, target).unwrap();
    assert_eq!(state.call_stack.depth(), 1);
    assert_eq!(state.pc(), 5);
    assert_eq!(state.registers.top(), 4);
}

#[test]
fn recursive_return_retires_inner_handlers_and_the_staged_witness_only() {
    let mut state = nested();
    state.exception_handlers.push(handler(1, 12));
    state.exception_handlers.push(handler(2, 12));
    state.exception_handlers.push(handler(2, 21));
    handle_try_end(&mut state).unwrap();
    assert_eq!(state.exception_handlers.len(), 2);
    state.pending_call_witness = Some(Box::new([TypeRef::Concrete(TypeId::INT)]));
    leave_frame(&mut state, 2);
    assert!(state.pending_call_witness.is_none());
    assert_eq!(state.exception_handlers.len(), 1);
    assert_eq!(state.exception_handlers.peek().unwrap().stack_depth, 1);
    leave_frame(&mut state, 2);
    assert_eq!(state.exception_handlers.len(), 1);
}
