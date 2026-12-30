//! Run the actual GetE/SetE pair on both packed and projected storage.
use verum_vbc::{
    Capabilities, CbgrSubOpcode, FatRef, FunctionDescriptor, FunctionId, Instruction, Reg, Value,
    VbcModule, bytecode,
    encoding::{ProjectionAccess, SliceProjectionLayout, encode_reg},
    interpreter::{Interpreter, InterpreterError, InterpreterResult},
};

fn execute(program: &[Instruction], args: &[Value]) -> InterpreterResult<Value> {
    let mut module = VbcModule::new("indexed_views".into());
    let mut entry = FunctionDescriptor::new(module.intern_string("access"));
    entry.id = FunctionId(0);
    entry.register_count = 6;
    bytecode::encode_instructions(program, &mut module.bytecode);
    entry.bytecode_length = module.bytecode.len() as u32;
    module.functions.push(entry);
    Interpreter::new(module.into()).execute_function_with_args(FunctionId(0), args)
}

fn access(write: bool) -> Instruction {
    if write {
        Instruction::SetE {
            arr: Reg(0),
            idx: Reg(1),
            value: Reg(2),
        }
    } else {
        Instruction::GetE {
            dst: Reg(2),
            arr: Reg(0),
            idx: Reg(1),
        }
    }
}

fn packed(
    bytes: &mut [u8; 3],
    caps: Capabilities,
    index: Value,
    write: bool,
) -> InterpreterResult<Value> {
    // Expose only the first two bytes. The third is a physical guard.
    let mut view = FatRef::slice(bytes.as_mut_ptr(), 0, 0, caps, 2);
    view.reserved = 1;
    execute(
        &[access(write), Instruction::Ret { value: Reg(2) }],
        &[Value::from_fat_ref(view), index, Value::from_i64(91)],
    )
}

fn projected(index: Value, write: bool, access_mode: ProjectionAccess) -> InterpreterResult<Value> {
    // List [17, 23] projects to the one-element suffix. Read back through
    // the original List to distinguish a real write from a detached copy.
    let mut operands = Default::default();
    for reg in [Reg(0), Reg(3), Reg(4), Reg(4)] {
        encode_reg(reg, &mut operands);
    }
    SliceProjectionLayout {
        stride: 0,
        access: access_mode,
    }
    .encode(&mut operands);
    let result = if write {
        Instruction::GetE {
            dst: Reg(2),
            arr: Reg(3),
            idx: Reg(4),
        }
    } else {
        Instruction::Nop
    };
    execute(
        &[
            Instruction::NewList {
                dst: Reg(3),
                capacity_hint: 2,
            },
            Instruction::LoadSmallI {
                dst: Reg(4),
                value: 1,
            },
            Instruction::LoadSmallI {
                dst: Reg(5),
                value: 17,
            },
            Instruction::ListPush {
                list: Reg(3),
                val: Reg(5),
            },
            Instruction::LoadSmallI {
                dst: Reg(5),
                value: 23,
            },
            Instruction::ListPush {
                list: Reg(3),
                val: Reg(5),
            },
            Instruction::CbgrExtended {
                sub_op: CbgrSubOpcode::RefSlice as u8,
                operands,
            },
            access(write),
            result,
            Instruction::Ret { value: Reg(2) },
        ],
        &[Value::nil(), index, Value::from_i64(91)],
    )
}

#[test]
fn packed_stores_preserve_rights_and_logical_bounds() {
    let mut bytes = [17, 23, 41];
    let one = Value::from_i64(1);
    let read = packed(&mut bytes, Capabilities::READ_ONLY, one, false).unwrap();
    assert_eq!(read.try_as_i64(), Some(23));
    assert!(matches!(
        packed(&mut bytes, Capabilities::READ_ONLY, one, true),
        Err(InterpreterError::CapabilityDenied { .. })
    ));
    for index in [-1, 2] {
        assert!(packed(&mut bytes, Capabilities::FULL, Value::from_i64(index), true).is_err());
    }
    assert_eq!(bytes, [17, 23, 41]);
    packed(&mut bytes, Capabilities::FULL, one, true).unwrap();
    assert_eq!(bytes, [17, 91, 41]);
}

#[test]
fn projected_stores_preserve_rights_and_logical_bounds() {
    use ProjectionAccess::{Inherit, Shared};
    let zero = Value::from_i64(0);
    assert_eq!(
        projected(zero, false, Shared).unwrap().try_as_i64(),
        Some(23)
    );
    assert!(matches!(
        projected(zero, true, Shared),
        Err(InterpreterError::CapabilityDenied { .. })
    ));
    for index in [-1, 1] {
        assert!(matches!(
            projected(Value::from_i64(index), true, Inherit),
            Err(InterpreterError::IndexOutOfBounds { length: 1, .. })
        ));
    }
    assert_eq!(
        projected(zero, true, Inherit).unwrap().try_as_i64(),
        Some(91)
    );
}

#[test]
fn representable_wide_indices_still_select_the_requested_element() {
    for index in [Value::from_u128(1), Value::from_i128(1)] {
        let mut bytes = [17, 23, 41];
        packed(&mut bytes, Capabilities::FULL, index, true).unwrap();
        assert_eq!(bytes, [17, 91, 41]);
    }
    for index in [Value::from_u128(0), Value::from_i128(0)] {
        let element = projected(index, false, ProjectionAccess::Shared).unwrap();
        assert_eq!(element.try_as_i64(), Some(23));
    }
}

#[test]
fn indices_must_represent_an_integer_without_narrowing() {
    for index in [
        Value::from_u128(1_u128 << 64),
        Value::from_i128(-(1_i128 << 64)),
        Value::from_bool(false),
    ] {
        for write in [true, false] {
            let mut bytes = [17, 23, 41];
            let result = packed(&mut bytes, Capabilities::FULL, index, write);
            assert_eq!(bytes, [17, 23, 41]);
            assert!(matches!(
                result,
                Err(InterpreterError::InvalidOperand { .. })
            ));
            assert!(matches!(
                projected(index, write, ProjectionAccess::Inherit),
                Err(InterpreterError::InvalidOperand { .. })
            ));
        }
    }
}
