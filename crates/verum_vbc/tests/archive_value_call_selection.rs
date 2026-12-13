//! A selected dependency may have no source-visible name in its consumer.
#![cfg(feature = "codegen")]
use verum_common::{Map, Shared};
use verum_fast_parser::Parser;
use verum_vbc::{
    FunctionId, Instruction, TypeRef, VbcModule,
    bytecode::{decode_instructions, encode_instructions},
    codegen::{CodegenConfig, CodegenResult, VbcCodegen, context::FunctionInfo},
    deserialize::deserialize_module,
    interpreter::Interpreter,
    serialize::serialize_module,
    types::TypeId,
};

fn wire(module: &VbcModule) -> VbcModule {
    let image = deserialize_module(&serialize_module(module).unwrap()).unwrap();
    verum_vbc::validate::validate_module(&image).unwrap();
    image
}

fn provider() -> VbcModule {
    let source = Parser::new(
        r#"
        module provider;
        fn hidden<N: meta Int>() -> Int { N }
        fn forward<M: meta Int>() -> Int { hidden<M>() }
        public fn relay() -> Int { forward<37>() }
    "#,
    )
    .parse_module()
    .unwrap();
    let mut producer = VbcCodegen::with_config(CodegenConfig::new("provider").with_validation());
    wire(&producer.compile_module(&source).unwrap())
}

fn local(id: FunctionId) -> FunctionId {
    FunctionId(5000 + id.0)
}

fn consume(source: &VbcModule) -> CodegenResult<VbcModule> {
    let mut consumer = VbcCodegen::with_config(CodegenConfig::new("consumer").with_validation());
    consumer.import_archive_module_types(source);
    // Only the mounted entry is visible to source lookup. Its dependencies
    // are selected by the relocation table, including their declarations.
    let entry = source.find_function_by_name("provider.relay").unwrap();
    consumer.ctx_mut().register_function(
        "provider.relay".into(),
        FunctionInfo {
            id: local(entry),
            ..Default::default()
        },
    );
    let relocation: Map<_, _> = source
        .functions
        .iter()
        .map(|f| (f.id.0, local(f.id)))
        .collect();
    let count = consumer.merge_archive_function_bodies(source, &relocation.into());
    consumer.check_source_declaration_error()?;
    assert_eq!(count, source.functions.len());
    let hidden = source.find_function_by_name("provider.hidden").unwrap();
    assert!(
        consumer
            .ctx_mut()
            .lookup_function_by_id(local(hidden))
            .is_none()
    );
    consumer.finalize_module_from_state()
}

#[test]
fn unmounted_dependencies_preserve_concrete_and_forwarded_witnesses() {
    let source = provider();
    let linked = wire(&consume(&source).unwrap());
    for module in [source, linked] {
        let entry = module.find_function_by_name("provider.relay").unwrap();
        let value = Interpreter::new(Shared::new(module).into_arc())
            .execute_function(entry)
            .unwrap();
        assert_eq!(value.try_as_i64(), Some(37));
    }
}

#[test]
fn unmounted_dependency_rejects_missing_or_type_only_value_evidence() {
    for argument in [None, Some(TypeRef::Concrete(TypeId::INT))] {
        let mut source = provider();
        let caller = source.find_function_by_name("provider.forward").unwrap();
        let callee = source.find_function_by_name("provider.hidden").unwrap();
        let descriptor = source.get_function(caller).unwrap();
        let start = descriptor.bytecode_offset as usize;
        let mut body = decode_instructions(
            &source.bytecode[start..start + descriptor.bytecode_length as usize],
        )
        .unwrap();
        let (position, args) = body
            .iter_mut()
            .enumerate()
            .find_map(|(i, op)| match op {
                Instruction::CallG {
                    func_id, type_args, ..
                } if *func_id == callee.0 => Some((i, type_args)),
                _ => None,
            })
            .unwrap();
        assert!(matches!(args.as_slice(), [TypeRef::Generic(_)]));
        args.clear();
        args.extend(argument);
        let offset = source.bytecode.len() as u32;
        let length = encode_instructions(&body, &mut source.bytecode) as u32;
        let descriptor = source.get_function_mut(caller).unwrap();
        descriptor.bytecode_offset = offset;
        descriptor.bytecode_length = length;
        let error = consume(&source).unwrap_err().to_string();
        assert!(
            error.contains("exact declaration-owned call witness"),
            "{error}"
        );
        assert!(
            error.contains(&format!("provider.forward {:?}", local(caller))),
            "{error}"
        );
        assert!(
            error.contains(&format!("provider.hidden {:?}", local(callee))),
            "{error}"
        );
        assert!(
            error.contains(&format!("instruction {position}")),
            "{error}"
        );
    }
}
