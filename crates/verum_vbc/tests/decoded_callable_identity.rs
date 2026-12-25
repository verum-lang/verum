//! Only an uninterrupted decode can reuse the callable declaration check.
use verum_ast::{ItemKind, source_signature::capture_source_signature};
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcError, bytecode,
    deserialize::{
        deserialize_archive_member_validated, deserialize_module, deserialize_module_validated,
        deserialize_module_validated_with_options,
    },
    instruction::{Instruction, Reg, RegRange},
    module::{
        CallableDeclarationIdentity, FunctionDescriptor, FunctionId, VbcModule,
        XMOD_CALL_ID_BAND_BASE as BAND,
    },
    serialize::serialize_module,
    types::{TypeId, TypeRef},
    validate::{ValidationOptions, validate_module, validate_module_with_options},
};

fn fixture(reference: &str, destination: Reg) -> VbcModule {
    let mut module = VbcModule::new("fixture.calls".into());
    let name = module.intern_string(reference);
    module
        .external_function_names
        .push((FunctionId(BAND), name));
    let call = Instruction::Call {
        dst: destination,
        func_id: BAND,
        args: RegRange {
            start: Reg(0),
            count: 0,
        },
    };
    let load = Instruction::LoadSmallI {
        dst: Reg(0),
        value: 42,
    };
    for (name, instruction) in [("caller", call), ("callee", load)] {
        let mut function = FunctionDescriptor::new(module.intern_string(name));
        function.id = FunctionId(module.functions.len() as u32);
        function.return_type = TypeRef::Concrete(TypeId::INT);
        function.has_source_body = true;
        function.register_count = 2;
        function.bytecode_offset = module.bytecode.len() as u32;
        bytecode::encode_instruction(&instruction, &mut module.bytecode);
        bytecode::encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut module.bytecode);
        function.bytecode_length = module.bytecode.len() as u32 - function.bytecode_offset;
        module.add_function(function);
    }

    // The declaration's source spelling is independent of its linkage name.
    let mut ast = Parser::new("fn source_probe() -> Int { 42 }")
        .parse_module()
        .unwrap();
    let ItemKind::Function(decl) = ast.items.remove(0).kind else {
        panic!("expected a function")
    };
    let source_name = module.intern_string(decl.name.name.as_str());
    module.functions[1].source_signature = Some(capture_source_signature(&decl, false).unwrap());
    module.functions[1].declaration_identity = Some(CallableDeclarationIdentity {
        source_name,
        lexical_parent: None,
    });
    module
}

fn assert_identity_error(error: VbcError) {
    assert!(
        matches!(&error, VbcError::Deserialization(message)
        if message.contains("callable declaration identity disagrees with source signature")),
        "{error:?}"
    );
}

#[test]
fn identity_precedes_hash_checks_even_when_other_checks_are_disabled() {
    let mut bytes = serialize_module(&fixture("callee", Reg(0))).unwrap();
    let header = deserialize_module_validated(&bytes).unwrap().header;
    // Change only the string table and leave the signature and hash intact.
    let start = header.string_table_offset as usize;
    let strings = &mut bytes[start..start + header.string_table_size as usize];
    let name = b"source_probe";
    let index = strings.windows(name.len()).position(|s| s == name).unwrap();
    strings[index] = b'X';
    assert_identity_error(deserialize_module(&bytes).unwrap_err());
    assert_identity_error(deserialize_module_validated(&bytes).unwrap_err());
    assert_identity_error(deserialize_archive_member_validated(&bytes).unwrap_err());
    assert_identity_error(
        deserialize_module_validated_with_options(&bytes, &ValidationOptions::fast()).unwrap_err(),
    );
}

#[test]
fn public_validation_rechecks_mutated_identity() {
    let bytes = serialize_module(&fixture("callee", Reg(0))).unwrap();
    let mut module = deserialize_module_validated(&bytes).unwrap();
    let forged = module.functions[0].name;
    module.functions[1]
        .declaration_identity
        .as_mut()
        .unwrap()
        .source_name = forged;
    assert_identity_error(validate_module(&module).unwrap_err());
    assert_identity_error(
        validate_module_with_options(&module, &ValidationOptions::fast()).unwrap_err(),
    );
}

#[test]
fn symbolic_calls_still_require_the_declared_slot() {
    let bytes = serialize_module(&fixture("callee", Reg(0))).unwrap();
    let mut module = deserialize_module_validated(&bytes).unwrap();
    assert_eq!(module.resolve_band_id(BAND), Some(FunctionId(1)));
    module.resolved_band_map.insert(BAND, FunctionId(0));
    assert!(matches!(
        validate_module(&module),
        Err(VbcError::InvalidFunctionId(BAND))
    ));

    let imported = serialize_module(&fixture("foreign.callee", Reg(0))).unwrap();
    deserialize_archive_member_validated(&imported).unwrap();
    assert!(matches!(
        deserialize_module_validated(&imported),
        Err(VbcError::InvalidFunctionId(BAND))
    ));
}

#[test]
fn hashes_still_precede_instruction_checks_and_options_are_independent() {
    let mut bytes = serialize_module(&fixture("callee", Reg(9))).unwrap();
    let check_register = |result| {
        assert!(matches!(
            result,
            Err(VbcError::RegisterOutOfBounds { reg: 9, max: 2, .. })
        ))
    };
    check_register(deserialize_module_validated(&bytes));
    let hashes_only = ValidationOptions {
        skip_bytecode_validation: true,
        ..ValidationOptions::strict()
    };
    deserialize_module_validated_with_options(&bytes, &hashes_only).unwrap();
    // VBC header fields at 0x50 (dependency) and 0x48 (content).
    bytes[0x50] ^= 1;
    assert!(matches!(
        deserialize_module_validated(&bytes),
        Err(VbcError::DependencyHashMismatch { .. })
    ));
    bytes[0x48] ^= 1;
    assert!(matches!(
        deserialize_module_validated_with_options(&bytes, &hashes_only),
        Err(VbcError::ContentHashMismatch { .. })
    ));
    let instructions_only = ValidationOptions {
        skip_hash_check: true,
        ..ValidationOptions::strict()
    };
    check_register(deserialize_module_validated_with_options(
        &bytes,
        &instructions_only,
    ));
}
