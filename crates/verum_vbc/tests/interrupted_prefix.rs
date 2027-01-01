//! A host entry owns its pending instruction operands even on interruption.
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};
use verum_vbc::{
    FunctionDescriptor, FunctionId, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{Instruction as I, Reg, RegRange},
    interpreter::{Interpreter, InterpreterConfig, InterpreterError, InterpreterImage},
    module::ParamDescriptor,
    serialize::serialize_module,
    types::{TypeDescriptor, TypeId, TypeKind, TypeParamDescriptor, TypeParamId, TypeRef},
};
const WRAPPER: TypeId = TypeId(TypeId::FIRST_USER);
const INT: TypeRef = TypeRef::Concrete(TypeId::INT);

fn add(m: &mut VbcModule, name: &str, receiver: Option<TypeId>, code: &[I]) {
    let mut f = FunctionDescriptor::new(m.intern_string(name));
    f.has_source_body = true;
    f.id = FunctionId(m.functions.len() as u32);
    f.register_count = 3;
    f.return_type = INT;
    if let Some(ty) = receiver {
        f.parent_type = Some(ty);
        f.params.push(ParamDescriptor {
            name: m.intern_string("self"),
            type_ref: TypeRef::Concrete(ty),
            ..Default::default()
        });
    }
    if name == "Int.probe" {
        f.is_generic = true;
        f.type_params.push(TypeParamDescriptor {
            id: TypeParamId(0),
            name: m.intern_string("T"),
            ..Default::default()
        });
    }
    f.bytecode_offset = m.bytecode.len() as u32;
    encode_instructions_with_fixup(code, &mut m.bytecode);
    f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
    m.add_function(f);
    m.header.function_table_count = m.functions.len() as u32;
}

fn vm() -> Interpreter {
    let mut m = VbcModule::new("prefix".into());
    let name = m.intern_string("Wrapper");
    m.types.push(TypeDescriptor {
        id: WRAPPER,
        name,
        kind: TypeKind::Record,
        ..Default::default()
    });
    let call = |id| I::CallM {
        dst: Reg(1),
        receiver: Reg(0),
        method_id: id,
        args: RegRange::default(),
    };
    let abs = m.intern_string("abs").0;
    let probe = m.intern_string("Int.probe").0;
    let num = I::LoadI {
        dst: Reg(0),
        value: -2,
    };
    let ret = I::Ret { value: Reg(1) };
    add(
        &mut m,
        "witness",
        None,
        &[
            num.clone(),
            I::SetCallWitness {
                type_args: vec![INT],
            },
            call(probe),
            ret.clone(),
        ],
    );
    add(
        &mut m,
        "ordinary",
        None,
        &[num.clone(), call(probe), ret.clone()],
    );
    add(
        &mut m,
        "hop",
        None,
        &[
            I::New {
                dst: Reg(0),
                type_id: WRAPPER.0,
                field_count: 0,
            },
            call(abs),
            ret.clone(),
        ],
    );
    add(&mut m, "number", None, &[num, call(abs), ret.clone()]);
    add(
        &mut m,
        "Wrapper.deref",
        Some(WRAPPER),
        &[
            I::LoadI {
                dst: Reg(1),
                value: -7,
            },
            ret.clone(),
        ],
    );
    add(
        &mut m,
        "Int.probe",
        Some(TypeId::INT),
        &[
            I::LoadT {
                dst: Reg(2),
                type_ref: TypeRef::Generic(TypeParamId(0)),
            },
            I::LoadI {
                dst: Reg(1),
                value: 42,
            },
            ret,
        ],
    );
    InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap()
}

// Arrange for the dispatcher to stop exactly on the pending CallM.
fn stop(vm: &mut Interpreter, id: u32, cost: u64, cancel: bool) {
    let flag = Arc::new(AtomicBool::new(cancel));
    if cancel {
        vm.state.global_instruction_count = 255 - cost;
        vm.state.config.cancel_flag = Some(flag.clone());
    } else {
        vm.state.config.max_instructions = cost;
    }
    let e = vm.execute_function(FunctionId(id)).unwrap_err();
    let expected = if cancel { (256, 0) } else { (cost + 1, cost) };
    assert!(
        matches!(e, InterpreterError::InstructionLimitExceeded { count, limit }
        if (count, limit) == expected),
        "{e:?}"
    );
    assert!(vm.state.pending_call_witness.is_none());
    assert!(vm.state.pending_deref_receiver.is_none());
    flag.store(false, Ordering::Relaxed);
    vm.state.config.max_instructions = 0;
}

#[test]
fn interrupted_witness_does_not_supply_the_next_entrys_type() {
    let expected = vm()
        .execute_function(FunctionId(1))
        .unwrap_err()
        .to_string();
    assert_eq!(
        vm().execute_function(FunctionId(0)).unwrap().try_as_i64(),
        Some(42)
    );
    for cancel in [false, true] {
        let mut v = vm();
        stop(&mut v, 0, 2, cancel);
        assert_eq!(
            v.execute_function(FunctionId(1)).unwrap_err().to_string(),
            expected
        );
        assert!(v.state.pending_call_witness.is_none());
    }
}

#[test]
fn interrupted_deref_retry_cannot_replace_an_unrelated_receiver() {
    assert_eq!(
        vm().execute_function(FunctionId(2)).unwrap().try_as_i64(),
        Some(7)
    );
    for cancel in [false, true] {
        let mut v = vm();
        stop(&mut v, 2, 4, cancel);
        assert_eq!(
            v.execute_function(FunctionId(3)).unwrap().try_as_i64(),
            Some(2)
        );
        assert!(v.state.pending_deref_receiver.is_none());
    }
}

#[test]
fn a_nested_host_entry_preserves_the_suspended_callers_operands() {
    use verum_vbc::value::Value;
    let mut v = vm();
    v.state
        .call_stack
        .push_frame(FunctionId(0), 3, 0, Reg(0))
        .unwrap();
    v.state.registers.push_frame(3);
    v.state.pending_deref_receiver = Some(Value::from_i64(-11));
    v.state.pending_call_witness = Some([TypeRef::Concrete(TypeId::BOOL)].into());
    assert_eq!(
        v.execute_function(FunctionId(3)).unwrap().try_as_i64(),
        Some(2)
    );
    assert_eq!(
        v.state.pending_deref_receiver.unwrap().try_as_i64(),
        Some(-11)
    );
    assert_eq!(
        v.state.pending_call_witness.as_deref(),
        Some([TypeRef::Concrete(TypeId::BOOL)].as_slice())
    );
}

#[rustfmt::skip]
fn suspended_host() -> Interpreter {
    use verum_vbc::{CbgrTier, Mutability, jit::JitPolicy};
    let mut m = VbcModule::new("suspended_host".into());
    for (name, n, last) in [
        ("outer", 17, I::GetException { dst: Reg(2) }),
        ("inner", 24, I::RethrowException),
    ] {
        add(&mut m, name, None, &[
            I::LoadI { dst: Reg(0), value: n },
            I::RefMut { dst: Reg(1), src: Reg(0) },
            I::TryBegin { handler_offset: 2 },
            I::Throw { error: Reg(0) },
            last,
            I::Ret { value: Reg(2) },
        ]);
    }
    add(&mut m, "write_through_loan", None, &[
        I::LoadI { dst: Reg(1), value: 29 },
        I::DerefMut { ref_reg: Reg(0), value: Reg(1) },
        I::LoadI { dst: Reg(2), value: 41 },
        I::Ret { value: Reg(2) },
    ]);
    let name = m.intern_string("loan");
    m.get_function_mut(FunctionId(2)).unwrap().params.push(ParamDescriptor {
        name, type_ref: TypeRef::reference(INT, Mutability::Mutable, CbgrTier::Tier0),
        ..Default::default()
    });
    m.finalize_header();
    InterpreterImage::from_linked(m.into()).unwrap().instantiate(InterpreterConfig {
        cbgr_enabled: true, timeout_ms: 0, jit_policy: JitPolicy::Disabled,
        ..Default::default()
    }).unwrap()
}

#[test]
fn a_second_host_entry_cannot_consume_an_outer_handler_or_pending_exception() {
    use verum_vbc::interpreter::dispatch_loop_table;
    // Stop after TryBegin or after the first Throw, before GetException.
    for stop in [3, 4] {
        let mut vm = suspended_host();
        vm.state.config.max_instructions = stop;
        assert!(matches!(
            vm.execute_function(FunctionId(0)),
            Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == stop + 1
        ));
        let saved = vm.state.call_stack.stack_trace();
        let top = vm.state.registers.top();
        let version = vm.state.registers.get_generation_epoch(0);
        let loan = vm.state.get_reg(Reg(1));
        assert!(loan.is_cbgr_regref());
        assert_eq!(loan.cbgr_regref_generation(), version.0);
        let handler = |vm: &Interpreter| {
            vm.state
                .exception_handlers
                .peek()
                .map(|h| (h.stack_depth, h.reg_base, h.func_id, h.handler_pc))
        };
        let active = handler(&vm);
        assert_eq!(active.is_some(), stop == 3);

        // The protected inner call is synchronous. A fuel error is reported
        // verbatim, but only the suspended outer frame may be resumed.
        for allowance in [3, 4, 0] {
            let limit = if allowance == 0 {
                0
            } else {
                vm.state.global_instruction_count + allowance
            };
            vm.state.config.max_instructions = limit;
            let error = vm.execute_function(FunctionId(1)).unwrap_err();
            if allowance == 0 {
                assert!(
                    matches!(error, InterpreterError::Panic {message} if message == "unhandled exception: 24")
                );
            } else {
                assert!(
                    matches!(error, InterpreterError::InstructionLimitExceeded { count, limit: n }
                    if n == limit && count == limit + 1 && vm.state.global_instruction_count == count)
                );
            }
            assert_eq!(vm.state.call_stack.stack_trace(), saved);
            assert_eq!(vm.state.registers.top(), top);
            assert_eq!(vm.state.get_reg(Reg(0)).try_as_i64(), Some(17));
            assert_eq!(vm.state.get_reg(Reg(1)), loan);
            assert_eq!(vm.state.registers.get_generation_epoch(0), version);
            assert_eq!(handler(&vm), active);
            assert_eq!(vm.state.current_exception.is_some(), stop == 4);
        }

        // The host receives 41. Its explicit mutable loan writes 29, and
        // must neither be overwritten by 41 nor restored to the old 17.
        let result = vm
            .execute_function_with_args(FunctionId(2), &[loan])
            .unwrap();
        assert_eq!(result.try_as_i64(), Some(41));
        assert_eq!(vm.state.call_stack.stack_trace(), saved);
        assert_eq!(vm.state.get_reg(Reg(0)).try_as_i64(), Some(29));
        assert_eq!(vm.state.registers.get_generation_epoch(0), version);
        assert_eq!(handler(&vm), active);
        let answer = dispatch_loop_table(&mut vm.state).unwrap();
        assert_eq!(answer.try_as_i64(), Some(if stop == 3 { 29 } else { 17 }));
        assert!(vm.state.call_stack.is_empty());
        assert!(vm.state.current_exception.is_none());
        assert!(vm.state.exception_handlers.is_empty());
    }
}
