#![cfg(feature = "codegen")]
//! Imported callable roles remain bound to their actual source declarations.
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, ItemFailurePolicy, VbcCodegen},
    deserialize::deserialize_module,
    module::VbcModule,
    serialize::serialize_module,
};

const API: &str = r#"module api;
public type Cell<N: meta Int> is { public value: () };
public fn size<N: meta Int>(cell: Cell<N>) -> Int { N }
implement<N: meta Int> Cell<N> { public fn count(&self) -> Int { N } }
"#;
const CLIENT: &str = r#"module consumer; mount api.{Cell,size};
    fn probe(cell: Cell<7>) -> Int { size(cell) + cell.count() }"#;

type ArchiveResult = Result<VbcModule, Box<dyn std::error::Error>>;

fn imported(mutate: impl FnOnce(&mut VbcModule)) -> ArchiveResult {
    imported_sources(API, CLIENT, mutate)
}

fn imported_sources(api: &str, client: &str, mutate: impl FnOnce(&mut VbcModule)) -> ArchiveResult {
    let api = Parser::new(api).parse_module().expect("API grammar");
    let mut producer = VbcCodegen::with_config(CodegenConfig::new("api"));
    let mut archive = producer.collect_declaration_interface(&[&api])?;
    let functions = producer.export_functions();
    mutate(&mut archive);
    let archive = deserialize_module(&serialize_module(&archive)?)?;
    let consumer = Parser::new(client)
        .parse_module()
        .expect("consumer grammar");
    let mut codegen = VbcCodegen::with_config(CodegenConfig::new("consumer"));
    codegen.import_functions(&functions);
    codegen.import_bootstrap_nominal_dependencies(&[&consumer], &[&archive])?;
    codegen.collect_unit_declarations(&[&consumer])?;
    codegen.resolve_pending_imports();
    codegen.compile_unit_items(&[&consumer], ItemFailurePolicy::Strict)?;
    Ok(codegen.finalize_module_from_state()?)
}
fn assert_witnesses(module: &VbcModule, value: i64, count: usize) {
    use verum_vbc::{instruction::Instruction, types::TypeRef};
    let entry = module.find_function_by_name("consumer.probe").unwrap();
    let source = module.get_function(entry).unwrap();
    let mut cursor = source.bytecode_offset as usize;
    let end = cursor + source.bytecode_length as usize;
    let mut calls = 0;
    while cursor < end {
        let instruction =
            verum_vbc::bytecode::decode_instruction(&module.bytecode, &mut cursor).unwrap();
        if let Instruction::CallG { type_args, .. } | Instruction::SetCallWitness { type_args } =
            instruction
        {
            assert_eq!(type_args.as_slice(), &[TypeRef::ConstValue(value)]);
            calls += 1;
        }
    }
    assert_eq!(calls, count);
}

#[test]
fn imported_source_roles_preserve_inferred_values() {
    let module = imported(|_| ()).expect("actual imported generic source compiles");
    assert_witnesses(&module, 7, 2);
}
#[test]
fn erased_value_parameter_header_is_refused() {
    let error = imported(|module| {
        let id = module.find_function_by_name("size").unwrap();
        let declaration = module.get_function_mut(id).unwrap();
        assert!(declaration.source_signature.take().is_some());
    })
    .expect_err("erasure cannot reinterpret a value slot as a type slot");
    assert!(
        error
            .to_string()
            .contains("callable declaration identity has no source signature"),
        "{error:?}"
    );
}
#[test]
fn erased_owner_receiver_evidence_is_refused() {
    let error = imported(|module| {
        let id = module.find_function_by_name("Cell.count").unwrap();
        let declaration = module.get_function_mut(id).unwrap();
        assert!(declaration.semantic_params.take().is_some());
    })
    .expect_err("the receiver declaration owns its generic value role");
    assert!(
        format!("{error:?}").contains("lacks its declaration-owned semantic receiver"),
        "{error:?}"
    );
}

#[test]
fn imported_unsigned_parameter_keeps_its_width_and_witness() {
    let api = "module api; public fn read<N: meta UInt8>() -> UInt8 { N }";
    let client = |witness: &str| {
        format!("module consumer; mount api.read; fn probe() -> UInt8 {{ read<{witness}>() }}")
    };
    let module = imported_sources(api, &client("7_u8"), |_| ()).expect("import a UInt8 witness");
    assert_witnesses(&module, 7, 1);
    for wrong in ["7_i64", "7_u16", "256", "-1"] {
        assert!(
            imported_sources(api, &client(wrong), |_| ()).is_err(),
            "accepted {wrong} from the imported UInt8 declaration"
        );
    }
}
