//! An observed failure and a suspended invocation can have the same
//! stack depth. Only the former starts a fresh return lifetime.
use crate::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef, Value, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::RegRange,
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterError, InterpreterImage, OBJECT_HEADER_SIZE,
        dispatch_loop_table, dispatch_table::call_function_sync, state::PendingException,
    },
    jit::JitPolicy,
    module::ParamDescriptor,
};
use verum_common::Heap;

const READ: FunctionId = FunctionId(0);
const MAKE: FunctionId = FunctionId(1);

#[rustfmt::skip]
fn machine() -> Interpreter {
    let mut module = VbcModule::new("host_returns".into());
    let array = TypeRef::Array { element: Heap::new(TypeRef::Concrete(TypeId::INT)), length: 2 };
    let mut read = FunctionDescriptor::new(module.intern_string("read"));
    read.id = READ;
    read.register_count = 7;
    read.return_type = TypeRef::Concrete(TypeId::INT);
    for (name, ty) in [("x", TypeId::INT), ("fail", TypeId::BOOL)] {
        read.params.push(ParamDescriptor {
            name: module.intern_string(name), type_ref: TypeRef::Concrete(ty), ..Default::default()
        });
    }
    let drop = || I::DropTyped { src: Reg(3), type_ref: array.clone() };
    read.bytecode_length = encode_instructions_with_fixup(&[
        I::LoadUnit { dst: Reg(3) },
        I::TryBegin { handler_offset: 11 },
        I::Ref { dst: Reg(6), src: Reg(0) },
        I::Call { dst: Reg(2), func_id: MAKE.0, args: RegRange::new(Reg(0), 1) },
        I::Mov { dst: Reg(3), src: Reg(2) },
        I::LoadI { dst: Reg(4), value: 0 },
        I::GetE { dst: Reg(5), arr: Reg(3), idx: Reg(4) },
        I::JmpNot { cond: Reg(1), offset: 2 },
        I::Throw { error: Reg(5) },
        drop(),
        I::TryEnd,
        I::Ret { value: Reg(5) },
        drop(),
        I::RethrowException,
    ], &mut module.bytecode) as u32;
    assert_eq!(module.add_function(read), READ);
    let mut make = FunctionDescriptor::new(module.intern_string("pair"));
    make.id = MAKE;
    make.register_count = 4;
    make.return_type = array;
    make.params.push(ParamDescriptor {
        name: module.intern_string("x"), type_ref: TypeRef::Concrete(TypeId::INT), ..Default::default()
    });
    make.bytecode_offset = module.bytecode.len() as u32;
    encode_instructions_with_fixup(&[
        I::NewList { dst: Reg(1), capacity_hint: 2 },
        I::ListPush { list: Reg(1), val: Reg(0) },
        I::ListPush { list: Reg(1), val: Reg(0) },
        I::Mov { dst: Reg(2), src: Reg(1) },
        I::Mov { dst: Reg(3), src: Reg(2) },
        I::Ret { value: Reg(3) },
    ], &mut module.bytecode);
    make.bytecode_length = module.bytecode.len() as u32 - make.bytecode_offset;
    assert_eq!(module.add_function(make), MAKE);
    module.finalize_header();
    InterpreterImage::from_linked(module.into()).unwrap().instantiate(InterpreterConfig {
        cbgr_enabled: true,
        timeout_ms: 0,
        jit_policy: JitPolicy::Disabled,
        ..Default::default()
    }).unwrap()
}

fn args(x: i64, fail: bool) -> [Value; 2] {
    [Value::from_i64(x), Value::from_bool(fail)]
}

fn fail(vm: &mut Interpreter, x: i64) -> Value {
    let error = vm
        .execute_function_with_args(READ, &args(x, true))
        .unwrap_err();
    assert!(
        matches!(error, InterpreterError::Panic {message} if message == format!("unhandled exception: {x}"))
    );
    assert!(vm.state.current_exception.is_none());
    assert!(vm.state.exception_handlers.is_empty());
    assert!(vm.state.get_reg(Reg(3)).is_unit());
    vm.state.get_reg(Reg(2))
}

fn identities(vm: &Interpreter, value: Value) -> [(usize, u32, u16); 2] {
    let object = |v: Value| {
        vm.state
            .heap
            .get_object(v.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))
            .unwrap()
    };
    let owner = object(value);
    let data = owner.data_slice();
    let backing = object(Value::from_bits(u64::from_ne_bytes(
        data[16..24].try_into().unwrap(),
    )));
    [owner, backing].map(|o| (o.as_ptr().addr(), o.generation(), o.epoch()))
}

#[test]
fn repeated_host_success_preserves_rethrown_windows_and_retires_only_new_pairs() {
    let mut vm = machine();
    let mut retained = verum_common::List::new();
    for marker in [17, 31] {
        let old = fail(&mut vm, marker);
        let s = &vm.state;
        let loan = s.get_reg(Reg(6));
        assert!(loan.is_cbgr_regref());
        assert_eq!(loan.cbgr_regref_abs(), s.reg_base());
        retained.push((s.reg_base(), marker, loan, old, identities(&vm, old)));
        let trace = s.call_stack.stack_trace();
        let top = s.registers.top();
        let allocated = s.heap.allocated();
        assert_eq!(s.heap.object_count(), 2 * retained.len());
        for x in 40..64 {
            let result = vm
                .execute_function_with_args(READ, &args(x, false))
                .unwrap();
            assert_eq!(result.try_as_i64(), Some(x));
            let s = &vm.state;
            assert_eq!(s.call_stack.stack_trace(), trace);
            assert_eq!(s.registers.top(), top);
            assert_eq!(s.heap.object_count(), 2 * retained.len());
            assert_eq!(s.heap.allocated(), allocated);
            for &(base, saved, loan, value, identity) in &retained {
                assert_eq!(s.registers.get(base, Reg(0)).try_as_i64(), Some(saved));
                assert_eq!(s.registers.get(base, Reg(2)), value);
                assert_eq!(s.registers.get(base, Reg(6)), loan);
                assert_eq!(
                    s.registers.get_generation(base),
                    loan.cbgr_regref_generation()
                );
                assert_eq!(identities(&vm, value), identity);
                assert_eq!(
                    s.list_elements(value).unwrap().as_slice(),
                    &[Value::from_i64(saved); 2]
                );
            }
        }
    }
}

#[test]
fn synchronous_callback_and_stopped_host_are_not_fresh_entries() {
    let mut vm = machine();
    let old = fail(&mut vm, 17);
    let trace = vm.state.call_stack.stack_trace();
    let outer = Value::from_i64(91);
    vm.state.current_exception = Some(PendingException::Thrown(outer));
    let live = vm.state.heap.object_count();
    let got = call_function_sync(&mut vm.state, READ, &args(40, false)).unwrap();
    assert_eq!(got.try_as_i64(), Some(40));
    assert_eq!(vm.state.heap.object_count(), live + 2);
    assert_eq!(vm.state.call_stack.stack_trace(), trace);
    assert_eq!(vm.state.get_reg(Reg(0)).try_as_i64(), Some(17));
    assert!(
        matches!(vm.state.current_exception.take(), Some(PendingException::Thrown(v)) if v == outer)
    );
    assert_eq!(vm.state.get_reg(Reg(2)), old);
    // A real nested call parked the closed host boundary for its duration.
    vm.execute_function_with_args(READ, &args(41, false))
        .unwrap();
    assert_eq!(vm.state.heap.object_count(), live + 2);

    let mut vm = machine();
    vm.state.config.max_instructions = 1;
    assert!(matches!(
        vm.execute_function_with_args(READ, &args(17, false)),
        Err(InterpreterError::InstructionLimitExceeded { .. })
    ));
    vm.state.config.max_instructions = 0;
    let saved = vm.state.call_stack.stack_trace();
    let got = call_function_sync(&mut vm.state, READ, &args(24, false)).unwrap();
    assert_eq!(got.try_as_i64(), Some(24));
    assert_eq!(vm.state.heap.object_count(), 2);
    assert_eq!(vm.state.call_stack.stack_trace(), saved);
    assert_eq!(
        dispatch_loop_table(&mut vm.state).unwrap().try_as_i64(),
        Some(17)
    );
    assert_eq!(vm.state.heap.object_count(), 2);
}

#[test]
fn a_reused_frame_at_the_same_pc_cannot_inherit_the_failed_boundary() {
    let mut vm = machine();
    let old = fail(&mut vm, 17);
    let f = vm.state.call_stack.pop_frame().unwrap();
    vm.state.registers.pop_frame(f.reg_base);
    vm.state
        .call_stack
        .push_frame(f.function, f.reg_count, 0, Reg(0))
        .unwrap();
    vm.state.registers.push_frame(f.reg_count);
    vm.state.set_pc(f.pc);
    let before = vm.state.heap.object_count();
    vm.execute_function_with_args(READ, &args(23, false))
        .unwrap();
    assert_eq!(vm.state.heap.object_count(), before + 2);
    assert_eq!(
        vm.state.list_elements(old).unwrap().as_slice(),
        &[Value::from_i64(17); 2]
    );
}

#[test]
fn retained_loan_into_a_reused_window_blocks_only_that_handoff() {
    let mut vm = machine();
    let old = fail(&mut vm, 17);
    let before = vm.state.heap.object_count();
    let trace = vm.state.call_stack.stack_trace();
    // The popped producer's r3 is now the next host call's binding.
    // Even a stale loan into that slot must decline the new handoff.
    let reused = vm.state.registers.top() as u32 + 3;
    let loan = Value::cbgr_regref(reused, crate::interpreter::registers::GEN_INITIAL, false);
    for (x, scratch) in [(42, loan), (43, Value::unit())] {
        vm.state.set_reg(Reg(4), scratch);
        let value = vm
            .execute_function_with_args(READ, &args(x, false))
            .unwrap();
        assert_eq!(value.try_as_i64(), Some(x));
        assert_eq!(vm.state.call_stack.stack_trace(), trace);
        assert_eq!(vm.state.get_reg(Reg(0)).try_as_i64(), Some(17));
        assert_eq!(vm.state.get_reg(Reg(2)), old);
        assert_eq!(vm.state.get_reg(Reg(4)), scratch);
        assert_eq!(vm.state.heap.object_count(), before + 2);
    }
}

#[test]
fn a_budget_stop_does_not_authorize_a_second_host_dispatch() {
    let mut vm = machine();
    vm.state.config.max_instructions = 1;
    assert!(matches!(
        vm.execute_function_with_args(READ, &args(17, false)),
        Err(InterpreterError::InstructionLimitExceeded { .. })
    ));
    vm.state.config.max_instructions = 0;
    let before = vm.state.heap.object_count();
    let trace = vm.state.call_stack.stack_trace();
    assert_eq!(vm.state.call_stack.depth(), 1);
    let result = vm
        .execute_function_with_args(READ, &args(24, false))
        .unwrap();
    assert_eq!(result.try_as_i64(), Some(24));
    assert_eq!(vm.state.call_stack.depth(), 1);
    assert_eq!(vm.state.heap.object_count(), before + 2);
    assert_eq!(vm.state.call_stack.stack_trace(), trace);
    assert_eq!(vm.state.get_reg(Reg(0)).try_as_i64(), Some(17));
    assert_eq!(
        dispatch_loop_table(&mut vm.state).unwrap().try_as_i64(),
        Some(17)
    );
    assert_eq!(vm.state.heap.object_count(), before + 2);
}

#[test]
fn same_image_reset_forgets_the_retained_boundary() {
    let mut vm = machine();
    fail(&mut vm, 17);
    assert!(vm.state.transient.host.phase == super::Phase::Retained);
    vm.state.reset();
    assert!(vm.state.transient.host.phase == super::Phase::Idle);
    assert!(vm.state.call_stack.is_empty());
    let baseline = vm.state.heap.object_count();
    assert_eq!(
        vm.execute_function_with_args(READ, &args(41, false))
            .unwrap()
            .try_as_i64(),
        Some(41)
    );
    assert_eq!(vm.state.heap.object_count(), baseline);
    assert!(vm.state.transient.host.phase == super::Phase::Idle);
}
