//! Contiguous string identities are evidence from this decode only.
use verum_vbc::{
    VbcError, VbcModule,
    bytecode::encode_instruction,
    deserialize::{deserialize_archive_member_validated, deserialize_module_validated},
    instruction::{Instruction, Reg},
    interpreter::InterpreterImage,
    module::FunctionDescriptor,
    serialize::{serialize_archive_member, serialize_interpreter_cache, serialize_module},
    types::{StringId, TypeId, TypeRef},
    validate::validate_module,
};

fn word(bytes: &[u8], at: usize) -> usize {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize
}

#[test]
fn string_admission_never_borrows_a_partial_prefix_from_the_next_section() {
    let mut module = VbcModule::new("main".into());
    assert_eq!(module.intern_string("auxx"), StringId(12));
    assert_eq!(module.intern_string("β"), StringId(20));
    let mut wire = serialize_module(&module).unwrap();
    let mut archive = serialize_archive_member(&module).unwrap();
    let mut cache = serialize_interpreter_cache(&mut module).unwrap();
    for size in 21u32..24 {
        let partial = size.to_le_bytes();
        wire[0x2c..0x30].copy_from_slice(&partial);
        archive[0x2c..0x30].copy_from_slice(&partial);
        cache.as_mut_slice()[0x2c..0x30].copy_from_slice(&partial);
        for (result, start) in [
            (
                deserialize_module_validated(&wire).map(drop),
                word(&wire, 0x28),
            ),
            (
                deserialize_archive_member_validated(&archive).map(drop),
                word(&archive, 0x28),
            ),
            (
                InterpreterImage::decode_cache(&cache).map(drop),
                word(&cache, 0x28),
            ),
        ] {
            assert!(matches!(result, Err(VbcError::UnexpectedEof {
                offset, expected: 4,
            }) if offset == start + 20));
        }
    }
}

#[test]
fn exact_cache_table_does_not_authorize_invalid_references_or_payloads() {
    let mut module = VbcModule::new("main".into());
    let name = module.intern_string("auxx");
    let mut function = FunctionDescriptor::new(name);
    function.register_count = 1;
    function.return_type = TypeRef::Concrete(TypeId::INT);
    encode_instruction(
        &Instruction::LoadSmallI {
            dst: Reg(0),
            value: 42,
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut module.bytecode);
    function.bytecode_length = module.bytecode.len() as u32;
    let entry = module.add_function(function);
    let bytes = serialize_interpreter_cache(&mut module).unwrap();
    let start = word(&bytes, 0x28);
    let pos = start + name.0 as usize;
    let mut image = InterpreterImage::decode_cache(&bytes).unwrap();
    image.prepare_dispatch();
    let mut vm = image.instantiate(Default::default()).unwrap();
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(42));
    assert_eq!(vm.module().get_string(name), Some("auxx"));

    // The old payload remains intact when the header hides the sentinel.
    let mut missing = bytes.clone();
    let size = word(&bytes, 0x2c);
    missing.as_mut_slice()[0x28..0x2c].copy_from_slice(&((start + 4) as u32).to_le_bytes());
    missing.as_mut_slice()[0x2c..0x30].copy_from_slice(&((size - 4) as u32).to_le_bytes());
    assert!(matches!(InterpreterImage::decode_cache(&missing),
        Err(VbcError::Deserialization(message)) if message.contains("string table")));

    let mut changed = bytes.clone();
    changed.as_mut_slice()[pos + 4..pos + 8].copy_from_slice(b"main");
    assert!(matches!(InterpreterImage::decode_cache(&changed),
        Err(VbcError::Deserialization(message)) if message.contains("string table")));
    changed.as_mut_slice()[pos + 4] = 0xff;
    assert!(matches!(
        InterpreterImage::decode_cache(&changed),
        Err(VbcError::InvalidUtf8 { .. })
    ));
    changed.as_mut_slice()[pos + 4] = b'p';
    assert!(matches!(
        InterpreterImage::decode_cache(&changed),
        Err(VbcError::ContentHashMismatch { .. })
    ));

    let mut size_limit = bytes.clone();
    size_limit.as_mut_slice()[pos..pos + 4].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(matches!(
        InterpreterImage::decode_cache(&size_limit),
        Err(VbcError::TableTooLarge {
            field: "string_entry_len",
            ..
        })
    ));

    let mut dependency = bytes;
    dependency.as_mut_slice()[0x50] ^= 1;
    assert!(matches!(
        InterpreterImage::decode_cache(&dependency),
        Err(VbcError::DependencyHashMismatch { .. })
    ));

    // Keep the table and both fingerprints valid, but reference the interior
    // of a prefix. Both a new wire image and an edited module must fail.
    let mut edited = vm.module().clone();
    edited.functions[0].name = StringId(name.0 + 1);
    assert!(matches!(validate_module(&edited),
        Err(VbcError::InvalidStringId(id)) if id == name.0 + 1));
    let invalid = serialize_interpreter_cache(&mut edited).unwrap();
    assert!(matches!(InterpreterImage::decode_cache(&invalid),
        Err(VbcError::InvalidStringId(id)) if id == name.0 + 1));
}
