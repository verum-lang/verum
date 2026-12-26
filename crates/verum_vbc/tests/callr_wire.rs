//! The last operand of CallR is a byte count, not an encoded register range.
use verum_common::List;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, Value, VbcModule,
    bytecode::{decode_instruction, encode_instruction},
    deserialize::deserialize_module_validated,
    disassemble::disassemble_module,
    instruction::Reg,
    interpreter::{Interpreter, InterpreterError},
    module::ParamDescriptor,
    serialize::serialize_module,
    types::{TypeId, TypeRef},
    validate::validate_module,
};

#[test]
fn count_is_one_byte_even_with_the_high_bit_set() {
    for argc in [0, 1, 127, 128, 255] {
        let call = Instruction::CallR {
            dst: Reg(0),
            func: Reg(1),
            argc,
        };
        let mut wire = Default::default();
        encode_instruction(&call, &mut wire);
        assert_eq!(wire, [0x5f, 0, 1, argc]);
        assert!(decode_instruction(&wire[..3], &mut 0).is_err());
        encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut wire);
        let mut pc = 0;
        assert!(matches!(decode_instruction(&wire, &mut pc).unwrap(),
            Instruction::CallR { dst: Reg(0), func: Reg(1), argc: n } if n == argc));
        assert_eq!(pc, 4);
        assert!(matches!(
            decode_instruction(&wire, &mut pc).unwrap(),
            Instruction::Ret { value: Reg(0) }
        ));
        assert_eq!(pc, wire.len());
    }
}

// r0 is unrelated data, r1 holds the function, r2.. are its arguments.
// A nullary call still has to preserve the immediately following return.
fn image(argc: u8, arity: u8) -> VbcModule {
    let mut module = VbcModule::new("wire".into());
    let mut driver = FunctionDescriptor::new(module.intern_string("wire.drive"));
    driver.id = FunctionId(0);
    driver.register_count = 2 + u16::from(argc);
    driver.params = (0..driver.register_count)
        .map(|_| ParamDescriptor::default())
        .collect();
    driver.return_type = TypeRef::Concrete(TypeId::INT);
    encode_instruction(
        &Instruction::CallR {
            dst: Reg(0),
            func: Reg(1),
            argc,
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut module.bytecode);
    driver.bytecode_length = module.bytecode.len() as u32;
    module.add_function(driver);

    let mut leaf = FunctionDescriptor::new(module.intern_string("wire.last"));
    leaf.id = FunctionId(1);
    leaf.bytecode_offset = module.bytecode.len() as u32;
    leaf.register_count = u16::from(arity).max(1);
    leaf.params = (0..arity)
        .map(|_| ParamDescriptor {
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        })
        .collect();
    leaf.return_type = TypeRef::Concrete(TypeId::INT);
    if arity == 0 {
        encode_instruction(
            &Instruction::LoadI {
                dst: Reg(0),
                value: 73,
            },
            &mut module.bytecode,
        );
    }
    encode_instruction(
        &Instruction::Ret {
            value: Reg(leaf.register_count - 1),
        },
        &mut module.bytecode,
    );
    leaf.bytecode_length = module.bytecode.len() as u32 - leaf.bytecode_offset;
    module.add_function(leaf);
    module.header.function_table_count = 2;
    module
}

#[test]
fn last_argument_reaches_the_callee_and_execution_resumes_at_the_sentinel() {
    for argc in [0, 1, 2, 128] {
        let module = image(argc, argc);
        let dump = disassemble_module(&module);
        assert!(
            dump.contains("CALL_R") && dump.contains(&format!("argc={argc}")),
            "{dump}"
        );
        let wire = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
        let mut args = List::new();
        args.push(Value::from_i64(-1));
        args.push(Value::from_function(FunctionId(1)));
        for n in 1..=argc {
            args.push(Value::from_i64(i64::from(n)));
        }
        for image in [module, wire] {
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            let value = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
            assert_eq!(
                value.try_as_i64(),
                Some(if argc == 0 { 73 } else { i64::from(argc) })
            );
        }
    }
}

#[test]
fn missing_adjacent_register_is_rejected_before_execution() {
    for argc in [0, 1, 128, 255] {
        let mut module = image(argc, argc);
        validate_module(&module).unwrap();
        module.functions[0].register_count -= 1;
        module.functions[0].params.pop();
        assert!(validate_module(&module).is_err());
        assert!(deserialize_module_validated(&serialize_module(&module).unwrap()).is_err());
    }
}

#[test]
fn dynamic_arity_and_function_tag_are_checked() {
    for arity in [0, 2] {
        let mut vm = Interpreter::try_new_validated(image(1, arity).into()).unwrap();
        let args = [
            Value::from_i64(0),
            Value::from_function(FunctionId(1)),
            Value::from_i64(42),
        ];
        assert!(matches!(
            vm.execute_function_with_args(FunctionId(0), &args),
            Err(InterpreterError::InvalidOperand { .. })
        ));
    }
    let mut vm = Interpreter::try_new_validated(image(0, 0).into()).unwrap();
    assert!(matches!(
        vm.execute_function_with_args(FunctionId(0), &[Value::from_i64(0); 2]),
        Err(InterpreterError::TypeMismatch { .. })
    ));
}

#[test]
fn unvalidated_entry_checks_the_caller_window_before_reading_registers() {
    let mut module = image(1, 1);
    module.functions[0].register_count = 2;
    module.functions[0].params.pop();
    let mut vm = Interpreter::try_new(module.into()).unwrap();
    let args = [Value::from_i64(0), Value::from_function(FunctionId(1))];
    assert!(matches!(
        vm.execute_function_with_args(FunctionId(0), &args),
        Err(InterpreterError::InvalidRegister {
            reg: Reg(2),
            frame_size: 2
        })
    ));
}

#[test]
fn raw_calls_cannot_supply_generic_witnesses_or_change_ownership_conventions() {
    let mut generic = image(1, 1);
    let name = generic.intern_string("T");
    generic.functions[1].is_generic = true;
    generic.functions[1]
        .type_params
        .push(verum_vbc::types::TypeParamDescriptor {
            name,
            ..Default::default()
        });
    let mut owned = image(1, 1);
    owned.functions[1].has_source_body = true;
    owned.functions[1].owned_value_parameters = true;
    for (module, diagnostic) in [
        (generic, "type witnesses"),
        (owned, "incompatible owned parameter calling conventions"),
    ] {
        let mut vm = Interpreter::try_new(module.into()).unwrap();
        let args = [
            Value::from_i64(0),
            Value::from_function(FunctionId(1)),
            Value::from_i64(42),
        ];
        let err = vm
            .execute_function_with_args(FunctionId(0), &args)
            .unwrap_err();
        assert!(
            matches!(&err, InterpreterError::InvalidBytecode { pc: 0, message }
            if message.contains(diagnostic)),
            "{err:?}"
        );
    }
}

#[test]
fn an_environment_slot_or_a_short_frame_cannot_accept_raw_arguments() {
    let args = [
        Value::from_i64(0),
        Value::from_function(FunctionId(1)),
        Value::from_i64(42),
    ];
    let mut closure = image(1, 1);
    closure.functions[1].closure_capture_count = Some(0);
    let mut short = image(1, 1);
    short.functions[1].register_count = 0;
    for module in [closure, short] {
        let mut vm = Interpreter::try_new(module.into()).unwrap();
        assert!(matches!(
            vm.execute_function_with_args(FunctionId(0), &args),
            Err(InterpreterError::InvalidOperand { .. })
        ));
    }
}
