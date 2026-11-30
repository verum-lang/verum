//! A physical slot cannot keep a borrow alive after its value has moved out.
use verum_vbc::{
    bytecode::encode_instruction,
    deserialize::deserialize_module,
    instruction::{Instruction as I, MemSubOpcode as M, Reg},
    interpreter::{Interpreter, InterpreterError},
    module::{FunctionDescriptor, FunctionId, VbcModule},
    serialize::serialize_module,
};

#[test]
fn replacing_a_slot_revokes_both_shared_and_mutable_element_tickets() {
    for borrow in [M::DequeStorageRef, M::DequeStorageRefMut] {
        let mut module = VbcModule::new("ring_revocation".into());
        let mut function = FunctionDescriptor::new(module.strings.intern("probe"));
        function.register_count = 7;
        let memory = |op: M, registers: &[u8]| I::MemExtended {
            sub_op: op.to_byte(),
            operands: registers.into(),
        };
        for instruction in [
            I::NewDeque {
                dst: Reg(0),
                capacity_hint: 4,
            },
            I::LoadI {
                dst: Reg(1),
                value: 0,
            },
            I::LoadI {
                dst: Reg(2),
                value: 41,
            },
            memory(M::DequeStorageWrite, &[3, 0, 1, 2]),
            I::LoadI {
                dst: Reg(2),
                value: 1,
            },
            I::SetF {
                obj: Reg(0),
                field_idx: 2,
                value: Reg(2),
            },
            memory(borrow, &[4, 0, 1]),
            memory(M::DequeStorageTake, &[5, 0, 1]),
            memory(M::DequeStorageWrite, &[3, 0, 1, 2]),
            I::Deref {
                dst: Reg(6),
                ref_reg: Reg(4),
            },
            I::Ret { value: Reg(6) },
        ] {
            encode_instruction(&instruction, &mut module.bytecode);
        }
        function.bytecode_length = module.bytecode.len() as u32;
        module.functions.push(function);
        let wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
        let error = Interpreter::try_new_validated(wire.into())
            .unwrap()
            .execute_function(FunctionId(0))
            .unwrap_err();
        assert!(
            matches!(error, InterpreterError::CbgrViolation { .. }),
            "{error:?}"
        );
    }
}

#[test]
fn resize_revokes_old_projections_only_after_storage_moves() {
    for (requested, head, revoked) in [
        (1, 0, false),
        (3, 0, false),
        (4, 0, false),
        (8, 0, true),
        (4, 3, true),
    ] {
        let mut module = VbcModule::new("ring_resize_loans".into());
        let mut function = FunctionDescriptor::new(module.intern_string("probe"));
        function.register_count = 8;
        let memory = |op: M, registers: &[u8]| I::MemExtended {
            sub_op: op.to_byte(),
            operands: registers.into(),
        };
        for instruction in [
            I::NewDeque {
                dst: Reg(0),
                capacity_hint: 4,
            },
            I::LoadI {
                dst: Reg(1),
                value: head,
            },
            I::LoadI {
                dst: Reg(2),
                value: 41,
            },
            memory(M::DequeStorageWrite, &[3, 0, 1, 2]),
            I::SetF {
                obj: Reg(0),
                field_idx: 1,
                value: Reg(1),
            },
            I::LoadI {
                dst: Reg(3),
                value: 2,
            },
            I::SetF {
                obj: Reg(0),
                field_idx: 2,
                value: Reg(3),
            },
            // Initialize the second logical slot too, including the wrapped case.
            I::LoadI {
                dst: Reg(6),
                value: (head + 1) % 4,
            },
            memory(M::DequeStorageWrite, &[3, 0, 6, 2]),
            memory(M::DequeStorageRef, &[4, 0, 1]),
            I::LoadI {
                dst: Reg(5),
                value: requested,
            },
            memory(M::DequeStorageResize, &[6, 0, 5]),
            I::Deref {
                dst: Reg(7),
                ref_reg: Reg(4),
            },
            I::Ret { value: Reg(7) },
        ] {
            encode_instruction(&instruction, &mut module.bytecode);
        }
        function.bytecode_length = module.bytecode.len() as u32;
        module.functions.push(function);
        module.header.function_table_count = 1;
        let wire = deserialize_module(&serialize_module(&module).unwrap()).unwrap();
        for image in [module, wire] {
            let result = Interpreter::try_new_validated(image.into())
                .unwrap()
                .execute_function(FunctionId(0));
            if revoked {
                assert!(
                    matches!(result, Err(InterpreterError::CbgrViolation { .. })),
                    "{requested}, {head}: {result:?}"
                );
            } else {
                assert_eq!(
                    result.unwrap().try_as_i64(),
                    Some(41),
                    "{requested}, {head}"
                );
            }
        }
    }
}

#[test]
fn ring_resize_checks_its_wire_version_and_three_registers() {
    let image = |op: M, operands: &[u8], minor| {
        let mut module = VbcModule::new("ring_resize_encoding".into());
        let mut function = FunctionDescriptor::new(module.intern_string("operation"));
        function.register_count = 302;
        for instruction in [
            I::MemExtended {
                sub_op: op.to_byte(),
                operands: operands.into(),
            },
            I::RetV,
        ] {
            encode_instruction(&instruction, &mut module.bytecode);
        }
        function.bytecode_length = module.bytecode.len() as u32;
        module.functions.push(function);
        module.header.function_table_count = 1;
        module.header.version_minor = minor;
        module
    };
    use verum_vbc::{encoding::encode_reg, validate::validate_module};
    let minor = verum_vbc::format::DEQUE_STORAGE_RESIZE_VERSION;
    let mut registers = Vec::new();
    for register in [Reg(300), Reg(301), Reg(7)] {
        encode_reg(register, &mut registers);
    }
    validate_module(&image(M::DequeStorageResize, &registers, minor)).unwrap();
    assert!(validate_module(&image(M::DequeStorageResize, &registers, minor - 1)).is_err());
    validate_module(&image(M::DequeStorageTake, &registers, minor - 1)).unwrap();
    for (operation, readable) in [(M::DequeStorageResize, false), (M::DequeStorageTake, true)] {
        let mut wire = serialize_module(&image(operation, &registers, minor)).unwrap();
        wire[6..8].copy_from_slice(&(minor - 1).to_le_bytes());
        assert_eq!(
            verum_vbc::deserialize::deserialize_module_validated(&wire).is_ok(),
            readable
        );
    }
    for invalid in [&[0, 1][..], &[0, 1, 2, 3], &[0, 1, 0x80], &[0, 1, 0xae, 2]] {
        assert!(
            validate_module(&image(M::DequeStorageResize, invalid, minor)).is_err(),
            "{invalid:?}"
        );
    }
}
