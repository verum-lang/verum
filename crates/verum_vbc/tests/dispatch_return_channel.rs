//! Verification tests for the narrow 1-byte dispatch return channel (T6604).

use std::sync::Arc;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, Reg, RegRange, VbcModule,
    bytecode::encode_instruction,
    instruction::BinaryIntOp,
    interpreter::{
        DebugControl, DebugRunOutcome, DispatchResult, Interpreter, InterpreterError,
        dispatch_loop_debug,
        return_channel::{DispatchReturnSlot, DispatchStatus, layout_metrics},
    },
    module::ParamDescriptor,
    value::Value,
};

#[test]
fn narrow_return_channel_shrinks_hot_return_abi_and_preserves_all_outcomes() {
    let m = layout_metrics();
    assert_eq!(m.narrow_status_bytes, 1);
    assert!(
        m.legacy_result_bytes >= 32,
        "expected legacy Result<DispatchResult, InterpreterError> to exceed register return width, got {}B",
        m.legacy_result_bytes
    );
    assert!(m.cold_slot_bytes < m.legacy_result_bytes);
    eprintln!(
        "[T6604] ABI return width: legacy Result={}B (Ok={}B, Err={}B) vs narrow DispatchStatus={}B (cold slot={}B) => {}x smaller return value",
        m.legacy_result_bytes,
        m.dispatch_result_bytes,
        m.interpreter_error_bytes,
        m.narrow_status_bytes,
        m.cold_slot_bytes,
        m.legacy_result_bytes / m.narrow_status_bytes
    );

    let mut slot = DispatchReturnSlot::new();

    // 1. Hot Continue writes nothing to the cold side-slot.
    assert_eq!(slot.record(Ok(DispatchResult::Continue)), DispatchStatus::Continue);
    assert!(slot.is_empty());
    assert!(matches!(slot.take(DispatchStatus::Continue), Ok(DispatchResult::Continue)));

    // 2. ControlFlow variants round-trip exact Values.
    for (res, expected) in [
        (DispatchResult::Return(Value::from_i64(42)), 42),
        (DispatchResult::FinalReturn(Value::from_i64(-7)), -7),
        (DispatchResult::Yield(Value::from_i64(100)), 100),
    ] {
        assert_eq!(slot.record(Ok(res)), DispatchStatus::ControlFlow);
        assert!(!slot.is_empty());
        let got = slot.take(DispatchStatus::ControlFlow).unwrap();
        assert!(slot.is_empty());
        let val = match got {
            DispatchResult::Return(v)
            | DispatchResult::FinalReturn(v)
            | DispatchResult::Yield(v) => v,
            other => panic!("unexpected variant: {other:?}"),
        };
        assert_eq!(val.try_as_i64(), Some(expected));
    }

    // 3. Rethrow round-trips cleanly.
    assert_eq!(slot.record(Ok(DispatchResult::Rethrow)), DispatchStatus::ControlFlow);
    assert!(matches!(slot.take(DispatchStatus::ControlFlow), Ok(DispatchResult::Rethrow)));

    // 4. Cold Fault preserves exact InterpreterError without truncation.
    let err = InterpreterError::DivisionByZero;
    assert_eq!(slot.record(Err(err)), DispatchStatus::Fault);
    assert!(matches!(
        slot.take(DispatchStatus::Fault),
        Err(InterpreterError::DivisionByZero)
    ));

    // 5. Negative control: empty slot on ControlFlow/Fault fails closed.
    assert!(slot.take(DispatchStatus::ControlFlow).is_err());
    assert!(slot.take(DispatchStatus::Fault).is_err());
}

#[test]
fn live_narrow_dispatch_executes_calls_loops_faults_and_debug_stepping() {
    let mut module = VbcModule::new("narrow_dispatch_live".to_string());

    // fn helper(x) { x + 7 }
    let helper_name = module.intern_string("helper");
    let h_start = module.bytecode.len();
    encode_instruction(&Instruction::LoadSmallI { dst: Reg(1), value: 7 }, &mut module.bytecode);
    encode_instruction(
        &Instruction::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(2) }, &mut module.bytecode);
    let h_len = module.bytecode.len() - h_start;
    let helper_id = module.add_function(FunctionDescriptor {
        id: FunctionId(0),
        name: helper_name,
        params: vec![ParamDescriptor::default()].into(),
        register_count: 3,
        bytecode_offset: h_start as u32,
        bytecode_length: h_len as u32,
        ..Default::default()
    });

    // fn caller() { helper(35) } -> 42
    let caller_name = module.intern_string("caller");
    let c_start = module.bytecode.len();
    encode_instruction(&Instruction::LoadSmallI { dst: Reg(0), value: 35 }, &mut module.bytecode);
    encode_instruction(
        &Instruction::Call {
            dst: Reg(1),
            func_id: helper_id.0,
            args: RegRange::new(Reg(0), 1),
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(1) }, &mut module.bytecode);
    let c_len = module.bytecode.len() - c_start;
    let caller_id = module.add_function(FunctionDescriptor {
        id: FunctionId(1),
        name: caller_name,
        params: Default::default(),
        register_count: 3,
        bytecode_offset: c_start as u32,
        bytecode_length: c_len as u32,
        ..Default::default()
    });

    // fn div_zero() { 10 / 0 } -> Fault(DivisionByZero)
    let div_name = module.intern_string("div_zero");
    let d_start = module.bytecode.len();
    encode_instruction(&Instruction::LoadSmallI { dst: Reg(0), value: 10 }, &mut module.bytecode);
    encode_instruction(&Instruction::LoadSmallI { dst: Reg(1), value: 0 }, &mut module.bytecode);
    encode_instruction(
        &Instruction::BinaryI {
            op: BinaryIntOp::Div,
            dst: Reg(2),
            a: Reg(0),
            b: Reg(1),
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(2) }, &mut module.bytecode);
    let d_len = module.bytecode.len() - d_start;
    let div_id = module.add_function(FunctionDescriptor {
        id: FunctionId(2),
        name: div_name,
        params: Default::default(),
        register_count: 3,
        bytecode_offset: d_start as u32,
        bytecode_length: d_len as u32,
        ..Default::default()
    });

    let mut vm = Interpreter::new(Arc::new(module));
    // 1. Live call + return through NARROW_DISPATCH_TABLE.
    assert_eq!(vm.execute_function(caller_id).unwrap().try_as_i64(), Some(42));

    // 2. Live cold Fault propagation through NARROW_DISPATCH_TABLE + recovery on next run.
    assert!(matches!(
        vm.execute_function(div_id),
        Err(InterpreterError::DivisionByZero)
    ));
    vm.reset();
    assert_eq!(vm.execute_function(caller_id).unwrap().try_as_i64(), Some(42));

    // 3. Live debug stepping through dispatch_loop_debug using NARROW_DISPATCH_TABLE.
    vm.reset();
    let desc = vm.state.module.get_function(caller_id).unwrap().clone();
    vm.state
        .call_stack
        .push_frame(caller_id, desc.register_count, 0, Reg(0))
        .unwrap();
    vm.state.registers.try_push_frame(desc.register_count).unwrap();
    let mut steps = 0usize;
    let stopped = dispatch_loop_debug(&mut vm.state, |_s, _f, _pc| {
        steps += 1;
        if steps == 2 {
            DebugControl::Stop
        } else {
            DebugControl::Continue
        }
    })
    .unwrap();
    assert!(matches!(stopped, DebugRunOutcome::Stopped { .. }));
    let done = dispatch_loop_debug(&mut vm.state, |_s, _f, _pc| DebugControl::Continue).unwrap();
    assert!(matches!(done, DebugRunOutcome::Terminated(v) if v.try_as_i64() == Some(42)));
}
