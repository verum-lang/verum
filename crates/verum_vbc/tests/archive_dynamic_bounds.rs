//! A copied body and a declaration-only import must use the same local protocol IDs.
#![cfg(feature = "codegen")]
use verum_common::Map;
use verum_fast_parser::Parser;
use verum_vbc::{
    FunctionId, VbcModule,
    codegen::{CodegenConfig, VbcCodegen},
    deserialize::deserialize_module,
    serialize::serialize_module,
    types::{TypeId, TypeRef},
    validate::validate_module,
};

fn compile(name: &str, text: &str) -> VbcModule {
    let ast = Parser::new(text).parse_module().unwrap();
    VbcCodegen::with_config(CodegenConfig::new(name))
        .compile_module(&ast)
        .unwrap()
}

fn named(module: &VbcModule, name: &str) -> TypeId {
    module
        .types
        .iter()
        .find(|ty| module.get_string(ty.name) == Some(name))
        .unwrap()
        .id
}

#[test]
fn copied_generic_bodies_use_the_imported_protocol_for_all_declaration_roots() {
    let padding = compile(
        "before",
        "module before; public type Other is { count: Int };",
    );
    let mut origin = compile(
        "provider",
        r#"
        module provider;
        public type Policy is protocol { fn read(&self) -> Int; };
        public fn* read<T>(value: &dyn Policy) -> &dyn Policy { yield value; }
    "#,
    );
    let policy = named(&origin, "Policy");
    let entry = origin
        .functions
        .iter()
        .find(|fun| {
            origin
                .get_string(fun.name)
                .is_some_and(|s| s.rsplit('.').next() == Some("read"))
                && fun.has_source_body
                && fun.parent_type.is_none()
        })
        .unwrap()
        .id;
    let fun = origin.get_function_mut(entry).unwrap();
    let value = fun.semantic_parameter_types().unwrap()[0].clone().unwrap();
    assert!(
        matches!(&value, TypeRef::Reference {inner, ..} if matches!(inner.as_ref(), TypeRef::Dynamic(_)))
    );
    let param = &mut fun.type_params[0];
    param.type_bounds.push(value.clone());
    param.default = Some(value.clone());
    assert!(fun.is_generator);
    assert_eq!(fun.yield_type.as_ref(), Some(&value));
    validate_module(&origin).unwrap();
    let source = deserialize_module(&serialize_module(&origin).unwrap()).unwrap();
    assert_eq!(
        source.get_function(entry).unwrap().yield_type,
        origin.get_function(entry).unwrap().yield_type
    );

    let mut cg = VbcCodegen::new();
    cg.import_archive_module_types(&padding);
    cg.import_archive_module_types(&source);
    let local = FunctionId(4000);
    let ids: Map<_, _> = [(entry.0, local)].into_iter().collect();
    assert_eq!(cg.merge_archive_function_bodies(&source, &ids.into()), 1);
    let mut merged = cg.finalize_module_from_state().unwrap();
    let moved = named(&merged, "Policy");
    assert_ne!(policy, moved, "fixture did not force protocol relocation");
    // Finalization compacts the sparse function IDs assigned during import.
    let local = merged
        .functions
        .iter()
        .find(|f| {
            f.has_source_body
                && merged
                    .get_string(f.name)
                    .is_some_and(|s| s.rsplit('.').next() == Some("read"))
        })
        .unwrap()
        .id;
    let fun = merged.get_function(local).unwrap();
    let expected = fun.semantic_parameter_types().unwrap()[0].as_ref().unwrap();
    assert_eq!(fun.type_params[0].default.as_ref(), Some(expected));
    assert_eq!(&fun.type_params[0].type_bounds[0], expected);
    assert_eq!(fun.yield_type.as_ref(), Some(expected));
    validate_module(&merged).unwrap();

    let foreign = named(&merged, "Other");
    let param = &mut merged.get_function_mut(local).unwrap().type_params[0];
    let TypeRef::Reference { inner, .. } = &mut param.type_bounds[0] else {
        panic!()
    };
    let TypeRef::Dynamic(object) = inner.as_mut() else {
        panic!()
    };
    object.bounds[0].protocol.0 = foreign.0;
    let message = validate_module(&merged).unwrap_err().to_string();
    assert!(
        message.contains("dynamic bound") && message.contains(&format!("#{}", foreign.0)),
        "{message}"
    );
}

#[test]
fn copied_type_tests_distinguish_the_source_record_from_a_colliding_local_id() {
    use verum_vbc::{Instruction, bytecode::decode_instructions, interpreter::Interpreter};
    let padding = compile("before", "module before; public type Other is { limit: Int };");
    let provider = compile("provider", r#"
        module provider;
        public type Quota is { limit: Int };
        public type Audit is { limit: Int };
        public fn probe() -> Int {
            let item = Quota { limit: 900 };
            match item { v is Audit => 0, v is Quota => 42, _ => 1 }
        }
    "#);
    let id = named(&provider, "Quota");
    assert_eq!(id, named(&padding, "Other"));
    let wire = deserialize_module(&serialize_module(&provider).unwrap()).unwrap();
    for source in [provider, wire] {
        let entry = source.functions.iter().find(|f|
            source.get_string(f.name).unwrap().rsplit('.').next() == Some("probe")
        ).unwrap().id;
        let mut cg = VbcCodegen::new();
        cg.import_archive_module_types(&padding);
        cg.import_archive_module_types(&source);
        let ids: Map<_, _> = [(entry.0, FunctionId(4000))].into_iter().collect();
        assert_eq!(cg.merge_archive_function_bodies(&source, &ids.into()), 1);
        let merged = cg.finalize_module_from_state().unwrap();
        let quota = named(&merged, "Quota");
        let audit = named(&merged, "Audit");
        assert_ne!(quota, id);
        let raw = serialize_module(&merged).unwrap();
        for image in [merged, deserialize_module(&raw).unwrap()] {
            validate_module(&image).unwrap();
            let f = image.functions.iter().find(|f|
                image.get_string(f.name).unwrap().rsplit('.').next() == Some("probe")
            ).unwrap();
            let start = f.bytecode_offset as usize;
            let body = decode_instructions(&image.bytecode[start..start + f.bytecode_length as usize]).unwrap();
            let checks: verum_common::List<_> = body.iter().filter_map(|op| match op {
                Instruction::IsType { type_id, .. } => Some(TypeId(*type_id)),
                _ => None,
            }).collect();
            assert_eq!(checks.as_slice(), [audit, quota]);
            let entry = f.id;
            let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
            assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(42));
        }
    }
}

#[test]
fn type_tests_reject_missing_owners_and_out_of_range_registers() {
    use verum_vbc::{Instruction, Reg, bytecode::encode_instructions_with_fixup};
    let source = compile("test_ids", "module test_ids; public fn probe(value: Int) -> Bool { false }");
    let id = source.functions.iter().find(|f|
        source.get_string(f.name).unwrap().rsplit('.').next() == Some("probe")
    ).unwrap().id;
    for (dst, value, type_id, valid) in [
        (1, 0, TypeId::INT.0, true),
        (1, 0, 991_337, false),
        (2, 0, TypeId::INT.0, false),
        (1, 2, TypeId::INT.0, false),
    ] {
        let mut image = source.clone();
        let probe = image.get_function_mut(id).unwrap();
        probe.register_count = 2;
        probe.instructions = Some([
            Instruction::IsType { dst: Reg(dst), value: Reg(value), type_id },
            Instruction::Ret { value: Reg(1) },
        ].into());
        image.bytecode.clear();
        for f in &mut image.functions {
            f.bytecode_offset = image.bytecode.len() as u32;
            f.bytecode_length = encode_instructions_with_fixup(
                f.instructions.as_ref().unwrap(), &mut image.bytecode,
            ) as u32;
        }
        let validation = validate_module(&image);
        assert_eq!(validation.is_ok(), valid, "{validation:?}");
    }
}
