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
