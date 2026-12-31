//! Only an uninterrupted decode can reuse the callable declaration check.
use verum_ast::{ItemKind, source_signature::capture_source_signature};
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcError,
    archive::{ArchiveBuilder, VbcArchive},
    bytecode,
    deserialize::{
        deserialize_archive_member_validated, deserialize_module, deserialize_module_validated,
        deserialize_module_validated_with_options,
    },
    instruction::{Instruction, Reg, RegRange},
    interpreter::InterpreterImage,
    module::{
        CallableDeclarationIdentity, FunctionDescriptor, FunctionId, VbcModule,
        XMOD_CALL_ID_BAND_BASE as BAND,
    },
    serialize::{serialize_interpreter_cache, serialize_module},
    stub_ranges::{REMAP_POISON_ID, STAGE1_BASE, STAGE5_BASE, XMOD_FRESH_BAND_BASE},
    types::{TypeDescriptor, TypeId, TypeKind, TypeRef},
    validate::{ValidationOptions, validate_module, validate_module_with_options},
};

fn archive(bytes: &[u8]) -> VbcArchive {
    let mut builder = ArchiveBuilder::new();
    builder
        .add_module_data("fixture.calls", bytes.to_vec(), &[])
        .unwrap();
    builder.finish()
}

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
    module.functions[1].source_signature = Some(capture_source_signature(&decl, false).unwrap().into());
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

fn nested(parent: u32, child: u32) -> VbcModule {
    let mut module = fixture("callee", Reg(0));
    module.functions[0].id = FunctionId(parent);
    module.functions[1].id = FunctionId(child);
    // Equal signatures do not identify the parent. Only its absolute ID does.
    module.functions[0].source_signature = module.functions[1].source_signature.clone();
    module.functions[0].declaration_identity = module.functions[1].declaration_identity.clone();
    module.functions[1]
        .declaration_identity
        .as_mut()
        .unwrap()
        .lexical_parent = Some(FunctionId(parent));
    module
}

#[test]
fn cache_checks_parent_ids_before_accepting_even_an_ordered_table() {
    let mut cache = serialize_interpreter_cache(&mut nested(0, 1)).unwrap();
    let image = InterpreterImage::decode_cache(&cache).unwrap();
    let offset = image.module().header.function_table_offset as usize;
    assert_eq!(&cache.as_slice()[offset..offset + 4], &0u32.to_le_bytes());
    // Only the first ID changes. A lookup by position alone would mask both
    // errors until the later hash check.
    for (id, expected) in [
        (1u32, "duplicate callable ID in declaration graph"),
        (u32::MAX, "dangling callable lexical parent"),
    ] {
        cache.as_mut_slice()[offset..offset + 4].copy_from_slice(&id.to_le_bytes());
        assert!(matches!(
            InterpreterImage::decode_cache(&cache),
            Err(VbcError::Deserialization(message)) if message == expected
        ));
    }
}

#[test]
fn lexical_parents_use_absolute_ids_across_offsets_gaps_and_reordering() {
    use verum_vbc::callable_identity::validate_module as check;

    for (parent, child) in [
        (0, 1),
        (70, 71),
        (u32::MAX - 1, u32::MAX),
        (11, 27),
        (1, 0),
        (u32::MAX, 0),
    ] {
        let mut module = nested(parent, child);
        module.functions[1].func_id_base = 42;
        check(&module).unwrap();
        let foreign = module.intern_string("foreign");
        module.functions[0].origin_module = Some(foreign);
        assert_eq!(
            check(&module).unwrap_err().as_str(),
            "callable lexical parent belongs to another source module"
        );
        module.functions[0].origin_module = None;
        let edge = |module: &mut VbcModule, id| {
            module.functions[1]
                .declaration_identity
                .as_mut()
                .unwrap()
                .lexical_parent = Some(FunctionId(id));
        };
        edge(&mut module, child);
        assert_eq!(
            check(&module).unwrap_err().as_str(),
            "cyclic or excessive callable lexical scope"
        );
        edge(&mut module, if parent > 1 { parent - 1 } else { 2 });
        assert_eq!(
            check(&module).unwrap_err().as_str(),
            "dangling callable lexical parent"
        );
    }
}

#[test]
fn duplicate_legacy_ids_are_allowed_only_without_source_identity() {
    let mut module = fixture("callee", Reg(0));
    module.functions[0].id = FunctionId(1);
    for _ in 0..2 {
        assert_eq!(
            verum_vbc::callable_identity::validate_module(&module)
                .unwrap_err()
                .as_str(),
            "duplicate callable ID in declaration graph"
        );
        module.functions.swap(0, 1);
    }
    module.functions[1].declaration_identity = None;
    verum_vbc::callable_identity::validate_module(&module).unwrap();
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
    assert_identity_error(archive(&bytes).load_module_by_index(0).unwrap_err());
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
    archive(&imported).load_module_by_index(0).unwrap();
    assert!(matches!(
        deserialize_module_validated(&imported),
        Err(VbcError::InvalidFunctionId(BAND))
    ));
}

#[test]
fn a_wrapper_cannot_shadow_a_local_slot_or_repair_an_invalid_import() {
    let mut module = fixture("callee", Reg(0));
    let eq = module.intern_string("core.base.primitives.eq");
    let extra = BAND + 1;
    for id in [0, 1, 17, REMAP_POISON_ID, u32::MAX] {
        let mut bad = module.clone();
        bad.external_function_names.push((FunctionId(id), eq));
        let bytes = serialize_module(&bad).unwrap();
        assert!(matches!(
            InterpreterImage::decode(&bytes),
            Err(VbcError::InvalidFunctionId(key)) if key == id
        ));
        let mut live = deserialize_module(&bytes).unwrap();
        assert!(matches!(
            validate_module(&live),
            Err(VbcError::InvalidFunctionId(key)) if key == id
        ));
        assert_eq!(live.synthesize_intrinsic_band_wrappers(), 0);
        assert_eq!(live.resolve_band_id(id), None);
    }
    let mut live = deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap();
    live.resolved_band_map.insert(1, FunctionId(0));
    assert!(matches!(
        validate_module(&live),
        Err(VbcError::InvalidFunctionId(1))
    ));

    module.external_function_names.push((FunctionId(extra), eq));
    for other in [eq, module.functions[0].name] {
        let mut duplicate = module.clone();
        duplicate
            .external_function_names
            .push((FunctionId(extra), other));
        let bytes = serialize_module(&duplicate).unwrap();
        assert!(InterpreterImage::decode(&bytes).is_err());
        assert!(deserialize_archive_member_validated(&bytes).is_err());
        let mut live = deserialize_module(&bytes).unwrap();
        assert_eq!(live.synthesize_intrinsic_band_wrappers(), 0);
        assert_eq!(live.resolve_band_id(extra), None);
    }
}

#[test]
fn admitted_stage_and_cross_module_imports_bind_only_once() {
    let mut module = fixture("callee", Reg(0));
    let eq = module.intern_string("core.base.primitives.eq");
    let imports = [BAND + 1, XMOD_FRESH_BAND_BASE, STAGE1_BASE, STAGE5_BASE];
    for id in imports {
        module.external_function_names.push((FunctionId(id), eq));
    }
    let bytes = serialize_module(&module).unwrap();
    let mut image = InterpreterImage::decode(&bytes).unwrap();
    let mut live = deserialize_module_validated(&bytes).unwrap();
    assert_eq!(live.synthesize_intrinsic_band_wrappers(), imports.len());
    image.prepare_dispatch();
    let prepared = image.module().clone();
    assert_eq!(prepared.functions.len(), module.functions.len() + 1);
    assert_eq!(prepared.resolve_band_id(BAND), Some(FunctionId(1)));
    let wrapper = FunctionId(module.functions.len() as u32);
    for id in imports {
        assert_eq!(prepared.resolve_band_id(id), Some(wrapper));
    }
    assert_eq!(prepared.resolved_band_map, live.resolved_band_map);
    image.prepare_dispatch();
    assert!(std::sync::Arc::ptr_eq(&prepared, image.module()));
}

#[test]
fn cache_wrappers_use_lexical_order_reuse_and_exact_alias_evidence() {
    let mut source = fixture("callee", Reg(0));
    // The second wrapper name already exists as text only. The first
    // wrapper must be synthesized once despite two independent imports.
    let zeta = source.intern_string("__band_wrapper$core$zeta$eq");
    let alias = source.intern_string("core.mu.eq");
    let missing = source.intern_string("missing.declaration.eq");
    source.mount_aliases.push((alias, FunctionId(0), missing));
    for (slot, name) in [
        (1, "core.zeta.eq"),
        (2, "core.alpha.eq"),
        (3, "core.mu.eq"),
        (4, "core.alpha.eq"),
        (5, "other.eq"),
    ] {
        let sid = source.intern_string(name);
        source
            .external_function_names
            .push((FunctionId(BAND + slot), sid));
    }
    let start = source.functions.len() as u32;
    let wire = serialize_interpreter_cache(&mut source).unwrap();
    let mut image = InterpreterImage::decode_cache(&wire).unwrap();
    image.prepare_dispatch();
    let ready = image.module();
    let first = FunctionId(start);
    let second = FunctionId(start + 1);
    assert_eq!(ready.functions.len(), start as usize + 2);
    assert_eq!(
        ready.get_string(ready.get_function(first).unwrap().name),
        Some("__band_wrapper$core$alpha$eq")
    );
    assert_eq!(ready.get_function(second).unwrap().name, zeta);
    for (slot, expected) in [
        (1, Some(second)),
        (2, Some(first)),
        (3, None),
        (4, Some(first)),
        (5, None),
    ] {
        assert_eq!(ready.resolve_band_id(BAND + slot), expected);
    }
    // A recomputed map must reuse both bodies with exactly the same slots.
    let mut rebuilt = ready.as_ref().clone();
    rebuilt.resolve_external_bands();
    assert_eq!(rebuilt.synthesize_intrinsic_band_wrappers(), 3);
    assert_eq!(rebuilt.resolved_band_map, ready.resolved_band_map);
    assert_eq!(rebuilt.functions.len(), ready.functions.len());
    assert!(rebuilt.strings.iter().eq(ready.strings.iter()));
}

#[test]
fn cached_wrapper_name_is_not_authority_for_a_raw_import() {
    let mut source = fixture("callee", Reg(0));
    let forged = source.intern_string("__band_wrapper$core$zz$load_byte");
    source.functions[0].name = forged;
    // The earlier legal request triggers the census, including the
    // forged name. The raw operation still requires its own declaration.
    source.intern_string("__band_wrapper$core$alpha$eq");
    for (slot, name) in [(1, "core.zz.load_byte"), (2, "core.alpha.eq")] {
        let sid = source.intern_string(name);
        source
            .external_function_names
            .push((FunctionId(BAND + slot), sid));
    }
    let wire = serialize_interpreter_cache(&mut source).unwrap();
    let mut image = InterpreterImage::decode_cache(&wire).unwrap();
    image.prepare_dispatch();
    let ready = image.module();
    assert_eq!(ready.resolve_band_id(BAND + 1), None);
    assert_eq!(ready.resolve_band_id(BAND + 2), Some(FunctionId(2)));
}

#[test]
fn repeated_cached_alias_rechecks_appends_ambiguity_and_renames() {
    let mut source = fixture("callee", Reg(0));
    let target = source.intern_string("provider.answer");
    source.functions[0].name = target;
    let alias = source.intern_string("core.local.eq");
    // The hint points elsewhere, so the exact declaration index must decide.
    source.mount_aliases.push((alias, FunctionId(1), target));
    let bands = [BAND + 7, BAND + 2, BAND + 4];
    for id in bands {
        source.external_function_names.push((FunctionId(id), alias));
    }
    let wire = serialize_interpreter_cache(&mut source).unwrap();
    let mut image = InterpreterImage::decode_cache(&wire).unwrap();
    image.prepare_dispatch();
    let check = |module: &VbcModule, expected| {
        for id in bands {
            assert_eq!(module.resolve_band_id(id), expected);
        }
    };
    check(image.module(), Some(FunctionId(0)));

    let mut live = image.module().as_ref().clone();
    assert!(live.mount_alias_shadowed_by_definition("provider.answer"));
    let mut duplicate = live.functions[0].clone();
    duplicate.id = FunctionId(live.functions.len() as u32);
    let other = live.add_function(duplicate);
    // An existing index must see both definitions. Even a registered
    // intrinsic with the same leaf cannot repair an ambiguous alias.
    live.resolve_external_bands();
    assert_eq!(live.synthesize_intrinsic_band_wrappers(), 0);
    check(&live, None);

    let renamed = live.intern_string("provider.renamed");
    live.get_function_mut(FunctionId(0)).unwrap().name = renamed;
    assert_eq!(live.synthesize_intrinsic_band_wrappers(), bands.len());
    check(&live, Some(other));

    live.get_function_mut(other).unwrap().name = renamed;
    live.resolve_external_bands();
    assert_eq!(live.synthesize_intrinsic_band_wrappers(), 0);
    check(&live, None);
    assert_eq!(live.functions.len(), 3);
}

#[test]
fn archive_declaration_checks_are_bound_to_the_decoded_module_and_strings() {
    let mut source = fixture("callee", Reg(0));
    let mut ast = Parser::new("type Stamp is ();").parse_module().unwrap();
    let ItemKind::Type(declaration) = ast.items.remove(0).kind else {
        panic!("expected a nominal declaration")
    };
    let name = source.intern_string("Stamp");
    source.types.push(TypeDescriptor {
        id: TypeId(1000),
        name,
        kind: TypeKind::Unit,
        resource_discipline: declaration.resource_discipline(),
        source_declaration: Some(declaration),
        ..Default::default()
    });
    let mut bytes = serialize_module(&source).unwrap();
    let member = deserialize_archive_member_validated(&bytes).unwrap();
    let packed = archive(&bytes);
    let mut linked = packed.load_module_by_index(0).unwrap();
    assert_eq!(linked.resolve_band_id(BAND), Some(FunctionId(1)));
    assert_eq!(
        serialize_module(&linked).unwrap(),
        serialize_module(&member).unwrap()
    );

    let wrong_owner = |error: VbcError| {
        assert!(
            matches!(&error, VbcError::Deserialization(message)
            if message.contains("declaration does not belong to its descriptor")),
            "{error:?}"
        );
    };
    linked.types[0].name = linked.functions[0].name;
    wrong_owner(validate_module(&linked).unwrap_err());
    let mut inspected = packed.inspect_module_by_index(0).unwrap();
    let forged = inspected.functions[0].name;
    inspected.functions[1]
        .declaration_identity
        .as_mut()
        .unwrap()
        .source_name = forged;
    assert_identity_error(validate_module(&inspected).unwrap_err());

    // Replace the descriptor spelling only. The declaration must fail before
    // the inner hash, even after successful validation of the original image.
    let start = member.header.string_table_offset as usize;
    let strings = &mut bytes[start..start + member.header.string_table_size as usize];
    let index = strings.windows(5).position(|s| s == b"Stamp").unwrap();
    strings[index] = b'X';
    wrong_owner(deserialize_archive_member_validated(&bytes).unwrap_err());
    wrong_owner(archive(&bytes).load_module_by_index(0).unwrap_err());
    packed.load_module_by_index(0).unwrap();
}

#[test]
fn inspection_alone_can_read_an_unused_body_with_a_bad_register() {
    // The only call goes to an imported name, not to the damaged local body.
    let mut source = fixture("foreign.callee", Reg(0));
    let body = &mut source.functions[1];
    source.bytecode.truncate(body.bytecode_offset as usize);
    bytecode::encode_instruction(
        &Instruction::LoadT {
            dst: Reg(9),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        &mut source.bytecode,
    );
    bytecode::encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut source.bytecode);
    body.bytecode_length = source.bytecode.len() as u32 - body.bytecode_offset;
    let bytes = serialize_module(&source).unwrap();
    let packed = archive(&bytes);
    packed.inspect_module_by_index(0).unwrap();
    for result in [
        deserialize_archive_member_validated(&bytes),
        packed.load_module_by_index(0),
    ] {
        assert!(matches!(
            result,
            Err(VbcError::RegisterOutOfBounds { reg: 9, max: 2, .. })
        ));
    }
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
        archive(&bytes).load_module_by_index(0),
        Err(VbcError::DependencyHashMismatch { .. })
    ));
    assert!(matches!(
        deserialize_module_validated(&bytes),
        Err(VbcError::DependencyHashMismatch { .. })
    ));
    bytes[0x48] ^= 1;
    assert!(matches!(
        archive(&bytes).load_module_by_index(0),
        Err(VbcError::ContentHashMismatch { .. })
    ));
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
