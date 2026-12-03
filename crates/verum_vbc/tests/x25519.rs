#![cfg(feature = "codegen")]
#[path = "fixtures/x25519.rs"]
mod fixture;

#[test]
fn published_vectors_execute_before_and_after_serialization() {
    let source = fixture::program();
    for module in [fixture::wire(&source), source] {
        let entry = module.find_function_by_name("key_agreement.main").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::try_new_validated(module.into()).unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().as_i64(), 73);
    }
}

#[test]
fn the_new_operation_is_rejected_under_an_old_version() {
    let mut module = fixture::program();
    module.header.version_minor = 99;
    let errors = verum_vbc::validate::validate_module(&module).unwrap_err();
    assert!(format!("{errors:?}").contains("X25519 scalar multiplication requires VBC 2.100"));
}

#[test]
fn malformed_inputs_cannot_read_beyond_the_register_frame() {
    use verum_vbc::bytecode::encode_instructions_with_fixup;
    use verum_vbc::{Instruction, Reg, instruction::MemSubOpcode};
    for extra in [false, true] {
        let mut module = fixture::program();
        let mut changed = false;
        for function in &mut module.functions {
            let Some(body) = &mut function.instructions else {
                continue;
            };
            let Some(Instruction::MemExtended { operands, .. }) = body.iter_mut().find(|op|
                matches!(op, Instruction::MemExtended { sub_op, .. } if *sub_op == MemSubOpcode::X25519ScalarMult.to_byte())
            ) else { continue };
            if extra {
                operands.push(0);
            } else {
                operands.clear();
                for _ in 0..verum_vbc::encoding::X25519_INPUT_WORDS {
                    verum_vbc::encoding::encode_reg(Reg(0), operands);
                }
                verum_vbc::encoding::encode_reg(Reg(function.register_count), operands);
            }
            function.bytecode_offset = module.bytecode.len() as u32;
            function.bytecode_length =
                encode_instructions_with_fixup(body, &mut module.bytecode) as u32;
            changed = true;
            break;
        }
        assert!(changed);
        let encoded = verum_vbc::serialize::serialize_module(&module).unwrap();
        let error = verum_vbc::deserialize::deserialize_module_validated(&encoded).unwrap_err();
        let expected = if extra {
            "sixteen word registers"
        } else {
            "RegisterOutOfBounds"
        };
        assert!(format!("{error:?}").contains(expected), "{error:?}");
    }
}
