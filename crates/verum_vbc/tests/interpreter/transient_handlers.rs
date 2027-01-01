use super::{CallStack, ExceptionHandler, ExceptionHandlerStack, FunctionId};
use crate::instruction::Reg;

#[test]
fn a_retired_cleanup_requires_live_owners_at_every_handler_depth() {
    let outer = FunctionId(1);
    let caller = FunctionId(2);
    let producer = FunctionId(3);
    let mut stack = CallStack::new();
    stack.push_frame(outer, 4, 0, Reg(0)).unwrap();
    stack.push_frame(caller, 6, 0, Reg(0)).unwrap();
    stack.push_frame(producer, 3, 0, Reg(0)).unwrap();
    let entry = |stack_depth, reg_base, func_id, handler_pc| ExceptionHandler {
        stack_depth,
        reg_base,
        func_id,
        handler_pc,
        grad_guard_watermark: 0,
        hessian_watermark: None,
    };
    let mut handlers = ExceptionHandlerStack::new();
    handlers.push(entry(1, 0, outer, 42));
    handlers.push(entry(2, 4, caller, 41));
    assert!(handlers.excludes_target(&stack, 2, 42));
    for other in [
        entry(2, 4, outer, 42),
        entry(2, 4, outer, 41),
        entry(2, 4, caller, 42),
        entry(2, 3, caller, 41),
        entry(3, 10, producer, 41),
        entry(4, 13, producer, 41),
        entry(1, 0, outer, 41),
        entry(0, 0, outer, 41),
    ] {
        handlers.push(other);
        assert!(!handlers.excludes_target(&stack, 2, 42));
        handlers.pop().unwrap();
    }
    stack.pop_frame().unwrap();
    assert!(handlers.excludes_target(&stack, 2, 42));
    for _ in 2..16 {
        handlers.push(entry(2, 4, caller, 41));
    }
    assert!(handlers.excludes_target(&stack, 2, 42));
    handlers.push(entry(2, 4, caller, 41));
    assert!(!handlers.excludes_target(&stack, 2, 42));

    handlers.clear();
    handlers.push(entry(2, 4, caller, 42));
    stack.push_frame(caller, 6, 0, Reg(0)).unwrap();
    assert!(!handlers.excludes_target(&stack, 3, 42));
}

impl super::InterpreterState {
    // A direct unit invocation of the JIT skips the outer dispatcher's
    // verified operand scope. Recreate it without relaxing any live checks.
    pub(crate) fn in_test_dispatch<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.transient.enter(0, &self.module);
        assert!(!saved);
        let result = run(self);
        self.transient.leave(saved);
        result
    }
}
