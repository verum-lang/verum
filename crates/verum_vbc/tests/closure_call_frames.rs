//! CallClosure supplies value arguments after the VM capture prefix.
//! The environment parameter in the descriptor is not a VM argument.
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction, TypeId, TypeRef, Value, VbcModule,
    bytecode::encode_instruction,
    deserialize::deserialize_module_validated,
    instruction::{Reg, RegRange},
    interpreter::{Interpreter, InterpreterError},
    module::ParamDescriptor,
    serialize::serialize_module,
    validate::validate_module,
};

const INT: TypeRef = TypeRef::Concrete(TypeId::INT);

// None selects the bare FuncRef. Some(0) forms a real heap closure.
fn image(captures: Option<u16>, required: u8, given: u8, typed: bool) -> VbcModule {
    let mut m = VbcModule::new("frames".into());
    let mut driver = FunctionDescriptor::new(m.intern_string("frames.drive"));
    driver.id = FunctionId(0);
    driver.register_count = 6;
    driver.params = (0..6).map(|_| ParamDescriptor::default()).collect();
    driver.return_type = INT;
    if let Some(n) = captures {
        encode_instruction(
            &Instruction::NewClosure {
                dst: Reg(1),
                func_id: 1,
                captures: (0..n).map(|i| Reg(i + 4)).collect(),
                owns_captures: true,
                capture_types: Some((0..n).map(|_| Some(INT)).collect()),
                lexical_types: Default::default(),
            },
            &mut m.bytecode,
        );
    }
    let args = RegRange::new(Reg(2), given);
    let call = if typed {
        Instruction::CallClosureTyped {
            dst: Reg(0),
            closure: Reg(1),
            args,
            type_ref: TypeRef::Function {
                is_async: false,
                params: (0..given).map(|_| INT).collect(),
                return_type: Box::new(INT),
                contexts: Default::default(),
            },
        }
    } else {
        Instruction::CallClosure {
            dst: Reg(0),
            closure: Reg(1),
            args,
        }
    };
    encode_instruction(&call, &mut m.bytecode);
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut m.bytecode);
    driver.bytecode_length = m.bytecode.len() as u32;
    m.add_function(driver);

    let mut leaf = FunctionDescriptor::new(m.intern_string("frames.target"));
    leaf.id = FunctionId(1);
    leaf.closure_capture_count = captures;
    if captures.is_some() {
        leaf.params.push(ParamDescriptor {
            type_ref: TypeRef::Concrete(TypeId::PTR),
            ..Default::default()
        });
    }
    for _ in 0..required {
        leaf.params.push(ParamDescriptor {
            type_ref: INT,
            ..Default::default()
        });
    }
    leaf.semantic_params = Some(
        leaf.params
            .iter()
            .enumerate()
            .map(|(index, _)| (index != 0 || captures.is_none()).then_some(INT))
            .collect(),
    );
    leaf.semantic_return = Some(INT);
    leaf.return_type = INT;
    leaf.bytecode_offset = m.bytecode.len() as u32;
    let prefix = captures.unwrap_or(0);
    // Keep the frame large enough for malformed calls in the arity tests.
    leaf.register_count = (prefix + u16::from(required.max(given))).max(1);
    if required == 0 && prefix == 0 {
        encode_instruction(
            &Instruction::LoadI {
                dst: Reg(0),
                value: 73,
            },
            &mut m.bytecode,
        );
    }
    let last = (prefix + u16::from(required)).saturating_sub(1);
    encode_instruction(&Instruction::Ret { value: Reg(last) }, &mut m.bytecode);
    leaf.bytecode_length = m.bytecode.len() as u32 - leaf.bytecode_offset;
    m.add_function(leaf);
    m.header.function_table_count = 2;
    m
}

fn exercise(m: VbcModule, check: impl Fn(Result<Value, InterpreterError>)) {
    let wire = deserialize_module_validated(&serialize_module(&m).unwrap()).unwrap();
    let args = [
        Value::from_i64(-1),
        Value::from_function(FunctionId(1)),
        Value::from_i64(41),
        Value::from_i64(42),
        Value::from_i64(71),
        Value::from_i64(72),
    ];
    for image in [m, wire] {
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        check(vm.execute_function_with_args(FunctionId(0), &args));
    }
}

#[test]
fn exact_arguments_follow_the_actual_capture_prefix() {
    for typed in [false, true] {
        for captures in [None, Some(0), Some(2)] {
            for (count, expected) in [
                (0, if captures == Some(2) { 72 } else { 73 }),
                (1, 41),
                (2, 42),
            ] {
                exercise(image(captures, count, count, typed), |result| {
                    assert_eq!(result.unwrap().try_as_i64(), Some(expected));
                });
            }
        }
    }
}

#[test]
fn missing_and_extra_arguments_are_rejected_before_entering_the_body() {
    for captures in [None, Some(0), Some(2)] {
        for (need, given) in [(1, 0), (1, 2), (0, 1)] {
            exercise(image(captures, need, given, false), |result| {
                assert!(
                    matches!(result, Err(InterpreterError::InvalidOperand { message }) if message.starts_with("CallClosure argument count mismatch for "))
                );
            });
        }
    }
}

#[test]
fn typed_call_keeps_the_producer_signature_error() {
    for captures in [None, Some(0), Some(2)] {
        for given in [0, 2] {
            exercise(image(captures, 1, given, true), |result| {
                assert!(
                    matches!(result, Err(InterpreterError::InvalidOperand { message }) if message == "callable ownership producer does not match the parameter signature")
                );
            });
        }
    }
}

// Keep Ret inside the shortened register window. The only error is
// insufficient space for the last declared value, including any captures.
fn short_frame(captures: Option<u16>, count: u8, typed: bool) -> VbcModule {
    let mut m = image(captures, count, count, typed);
    let leaf = &mut m.functions[1];
    leaf.register_count -= 1;
    m.bytecode.truncate(leaf.bytecode_offset as usize);
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut m.bytecode);
    leaf.bytecode_length = m.bytecode.len() as u32 - leaf.bytecode_offset;
    m
}

#[test]
fn unchecked_caller_must_supply_every_requested_register() {
    for typed in [false, true] {
        let mut m = image(None, 2, 2, typed);
        m.functions[0].register_count = 3;
        m.functions[0].params.truncate(3);
        assert!(validate_module(&m).is_err());
        let mut vm = Interpreter::try_new(m.into()).unwrap();
        let args = [
            Value::from_i64(-1),
            Value::from_function(FunctionId(1)),
            Value::from_i64(41),
        ];
        assert!(matches!(
            vm.execute_function_with_args(FunctionId(0), &args),
            Err(InterpreterError::InvalidRegister {
                reg: Reg(3),
                frame_size: 3
            })
        ));
    }
}

#[test]
fn short_frames_are_rejected_even_when_the_value_arity_matches() {
    for typed in [false, true] {
        let bare = short_frame(None, 2, typed);
        exercise(bare, |result| {
            assert!(
                matches!(result, Err(InterpreterError::InvalidOperand { message }) if message.starts_with("CallClosure frame for "))
            );
        });
        let closure = short_frame(Some(2), 1, typed);
        let error = validate_module(&closure).unwrap_err();
        assert!(
            format!("{error:?}").contains(
                "closure environment convention requires its parameter and register layout"
            )
        );
    }
}
