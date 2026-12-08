#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    interpreter::{DebugControl, DebugRunOutcome, InterpreterState, dispatch_loop_debug},
};

#[test]
fn debug_dispatch_suspends_steps_and_resumes_to_exact_result() {
    let src = r#"
module dbg_test;
fn helper(x: Int) -> Int {
    let doubled = x * 2;
    doubled + 1
}
fn main() -> Int {
    let a = 10;
    let b = helper(a);
    b + 21
}
"#;
    let ast = Parser::new(src).parse_module().expect("parse");
    let module = Arc::new(
        VbcCodegen::with_config(CodegenConfig::new("dbg_test").with_debug_info())
            .compile_module(&ast)
            .expect("compile"),
    );
    let main_id = module.find_function_by_name("dbg_test.main").expect("main");
    let main_desc = module.get_function(main_id).expect("desc");

    let mut state = InterpreterState::new(module.clone());
    let reg_base = state.registers.push_frame(main_desc.register_count);
    state
        .call_stack
        .push_frame(main_id, main_desc.register_count, reg_base, verum_vbc::instruction::Reg(0))
        .expect("push frame");

    // Step 1: suspend immediately on first instruction (stop-on-entry).
    let entry = dispatch_loop_debug(&mut state, |_, _, _| DebugControl::Stop).expect("entry");
    let (entry_fn, entry_pc) = match entry {
        DebugRunOutcome::Stopped { function, pc } => (function, pc),
        DebugRunOutcome::Terminated(v) => panic!("expected entry stop, got terminated({v:?})"),
    };
    assert_eq!(entry_fn, main_id);
    assert_eq!(entry_pc, 0);

    // Step 2: advance exactly 1 instruction, then stop again.
    let mut stepped = false;
    let after_one = dispatch_loop_debug(&mut state, |_, _, _| {
        if !stepped {
            stepped = true;
            DebugControl::Continue
        } else {
            DebugControl::Stop
        }
    })
    .expect("step one");
    assert!(matches!(after_one, DebugRunOutcome::Stopped { pc, .. } if pc > 0));

    // Step 3: continue until entering `helper`.
    let helper_id = module.find_function_by_name("dbg_test.helper").expect("helper");
    let mut skipped_first = false;
    let at_helper = dispatch_loop_debug(&mut state, |_, func, _| {
        if !skipped_first {
            skipped_first = true;
            return DebugControl::Continue;
        }
        if func == helper_id {
            DebugControl::Stop
        } else {
            DebugControl::Continue
        }
    })
    .expect("break in helper");
    assert!(matches!(
        at_helper,
        DebugRunOutcome::Stopped { function, .. } if function == helper_id
    ));
    assert_eq!(state.call_stack.depth(), 2);

    // Step 4: continue to completion and verify exact return value: (10 * 2 + 1) + 21 = 42.
    let done = dispatch_loop_debug(&mut state, |_, _, _| DebugControl::Continue).expect("finish");
    match done {
        DebugRunOutcome::Terminated(v) => assert_eq!(v.as_i64(), 42),
        DebugRunOutcome::Stopped { function, pc } => {
            panic!("expected termination, stopped at {function:?}:{pc}")
        }
    }
}
