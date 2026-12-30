use std::sync::Arc;
use verum_vbc::{
    archive::ArchiveBuilder,
    bytecode::{decode_instruction, encode_instruction},
    encoding::{decode_reg, decode_varint, encode_varint},
    instruction::{CbgrSubOpcode, Instruction, Reg},
    interpreter::{Interpreter, InterpreterError},
    linker::VbcLinker,
    module::{FunctionDescriptor, VbcModule},
    types::StringId,
};

fn program(owner: &str, name: &str, build: impl FnOnce(u32) -> Vec<Instruction>) -> VbcModule {
    let mut module = VbcModule::new(owner.to_owned());
    let name = module.intern_string(name).0;
    let mut desc = FunctionDescriptor::new(module.intern_string(&format!("{owner}.probe")));
    desc.register_count = 3;
    desc.has_source_body = true;
    for instr in build(name) {
        encode_instruction(&instr, &mut module.bytecode);
    }
    desc.bytecode_length = module.bytecode.len() as u32;
    module.add_function(desc);
    module
}

#[test]
fn named_operands_follow_their_string_when_archive_offsets_change() {
    let mut archive = ArchiveBuilder::new();
    let padding = program("prefix", "padding".repeat(55).as_str(), |_| {
        vec![Instruction::Ret { value: Reg(0) }]
    });
    // The older two-byte spelling of r1 stays intact when only the name is remapped.
    let registers = [0x81, 0x00, 0x80, 0x01];
    let mut source = program("subject", "declared-field-or-method", |id| {
        let mut ref_field = registers.to_vec();
        encode_varint(id.into(), &mut ref_field);
        vec![
            Instruction::Panic { message_id: id },
            Instruction::CmpG {
                eq: true,
                dst: Reg(2),
                a: Reg(0),
                b: Reg(1),
                protocol_id: id + 1,
            },
            Instruction::CtxGet {
                dst: Reg(2),
                ctx_type: id,
            },
            Instruction::CbgrExtended {
                sub_op: CbgrSubOpcode::RefFieldNamed as u8,
                operands: ref_field,
            },
            Instruction::Ret { value: Reg(0) },
        ]
    });
    source.functions[0].register_count = 257;
    for module in [padding, source] {
        archive.add_module(&module.name, &module, &[]).unwrap();
    }
    let mut linker = VbcLinker::new("aarch64-apple-darwin");
    linker.add_archive(&archive.finish()).unwrap();
    let bytes = verum_vbc::serialize::serialize_module(&linker.finalize()).unwrap();
    let module = verum_vbc::deserialize::deserialize_module(&bytes).unwrap();
    let target = module.find_function_by_name("subject.probe").unwrap();
    let desc = module.get_function(target).unwrap();
    let mut offset = desc.bytecode_offset as usize;
    let mut next = || decode_instruction(&module.bytecode, &mut offset).unwrap();
    let Instruction::Panic { message_id } = next() else {
        panic!()
    };
    assert_eq!(
        module.get_string(StringId(message_id)),
        Some("declared-field-or-method")
    );
    let Instruction::CmpG { protocol_id, .. } = next() else {
        panic!()
    };
    assert_eq!(protocol_id, message_id + 1);
    let Instruction::CtxGet { dst, ctx_type } = next() else {
        panic!()
    };
    assert_eq!((dst, ctx_type), (Reg(2), message_id));
    let Instruction::CbgrExtended { operands, .. } = next() else {
        panic!()
    };
    assert!(operands.starts_with(&registers));
    let mut offset = 0;
    assert_eq!(decode_reg(&operands, &mut offset).unwrap(), Reg(256));
    assert_eq!(decode_reg(&operands, &mut offset).unwrap(), Reg(1));
    assert_eq!(
        decode_varint(&operands, &mut offset).unwrap(),
        u64::from(message_id)
    );
    assert_eq!(offset, operands.len());
    let error = Interpreter::new(Arc::new(module))
        .execute_function(target)
        .unwrap_err();
    assert!(
        matches!(error,InterpreterError::Panic{message} if message.contains("declared-field-or-method"))
    );
}

#[test]
fn malformed_or_unbound_named_operands_fail_during_link() {
    for instr in [
        Instruction::Panic {
            message_id: u32::MAX,
        },
        Instruction::CbgrExtended {
            sub_op: CbgrSubOpcode::RefFieldNamed as u8,
            operands: vec![0, 0, 0x80],
        },
    ] {
        let module = program("damaged", "exists", |_| vec![instr]);
        assert!(
            VbcLinker::new("aarch64-apple-darwin")
                .add_user_module(module)
                .is_err()
        );
    }
}

#[test]
fn shared_user_module_links_into_independent_string_spaces() {
    let source = Arc::new(program("shared", "original", |message_id| {
        vec![Instruction::Panic { message_id }]
    }));
    let before = verum_vbc::serialize::serialize_module(source.as_ref()).unwrap();
    let mut previous = None;
    for width in [3, 240] {
        let mut linker = VbcLinker::new("aarch64-apple-darwin");
        linker
            .add_user_module(program("pad", &"x".repeat(width), |_| {
                vec![Instruction::Ret { value: Reg(0) }]
            }))
            .unwrap();
        linker.add_user_module(source.as_ref()).unwrap();
        let linked = linker.finalize();
        let id = linked.find_function_by_name("shared.probe").unwrap();
        let mut offset = linked.get_function(id).unwrap().bytecode_offset as usize;
        let Instruction::Panic { message_id } =
            decode_instruction(&linked.bytecode, &mut offset).unwrap()
        else {
            panic!("lost the shared function body");
        };
        assert_eq!(linked.get_string(StringId(message_id)), Some("original"));
        assert_ne!(previous, Some(message_id));
        previous = Some(message_id);
        assert_eq!(
            verum_vbc::serialize::serialize_module(source.as_ref()).unwrap(),
            before
        );
    }
}

#[test]
fn rejected_borrowed_module_can_be_repaired_and_linked_again() {
    let mut source = program("short", "name", |_| {
        vec![Instruction::Ret { value: Reg(0) }]
    });
    let length = source.functions[0].bytecode_length;
    source.functions[0].bytecode_length = length + 1;
    let mut broken = VbcLinker::new("aarch64-apple-darwin");
    assert!(matches!(
        broken.add_user_module(&source),
        Err(verum_vbc::linker::LinkError::TruncatedBytecode { offset: 0, want })
            if want == length as usize + 1
    ));
    source.functions[0].bytecode_length = length;
    let mut fresh = VbcLinker::new("aarch64-apple-darwin");
    fresh.add_user_module(&source).unwrap();
    assert_eq!(fresh.finalize().bytecode, source.bytecode);
}
