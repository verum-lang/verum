#![cfg(feature = "codegen")]
//! Sharing a lexical environment must not skip a later origin or a later import.
use verum_ast::{ItemKind, source_signature::capture_source_signature};
use verum_common::Text;
use verum_fast_parser::Parser;
use verum_vbc::{
    codegen::{CodegenConfig, VbcCodegen},
    module::{FunctionDescriptor, FunctionId, VbcModule},
    types::StringId,
};

fn fixture() -> VbcModule {
    let ast = Parser::new(
        "module api; mount left.Token as Local; public type Carrier is { value: Type };",
    )
    .parse_module()
    .unwrap();
    let mut module = VbcCodegen::with_config(CodegenConfig::new("api"))
        .collect_declaration_interface(&[&ast])
        .unwrap();
    let owner = module.intern_string("api");
    for name in ["first", "second"] {
        let mut ast = Parser::new(&format!("fn {name}() -> Int {{ 42 }}"))
            .parse_module()
            .unwrap();
        let ItemKind::Function(decl) = ast.items.remove(0).kind else {
            panic!("expected function")
        };
        let mut desc = FunctionDescriptor::new(module.intern_string(name));
        desc.id = FunctionId(module.functions.len() as u32);
        desc.origin_module = Some(owner);
        desc.source_signature = Some(capture_source_signature(&decl, false).unwrap().into());
        module.add_function(desc);
    }
    module
}

#[test]
fn repeated_owner_still_validates_each_origin() {
    let mut module = fixture();
    let invalid = StringId(u32::MAX);
    for last_type in [false, true] {
        let mut bad = module.clone();
        if last_type {
            let mut ty = bad
                .types
                .iter()
                .find(|ty| ty.source_declaration.is_some())
                .unwrap()
                .clone();
            ty.origin_module = Some(invalid);
            bad.types.push(ty);
        } else {
            bad.functions.last_mut().unwrap().origin_module = Some(invalid);
        }
        let mut consumer = VbcCodegen::new();
        consumer.import_archive_module_types(&bad);
        let error = consumer
            .check_source_declaration_error()
            .unwrap_err()
            .to_string();
        assert!(
            error.contains("invalid declaration owner string"),
            "{error}"
        );
    }
    let mut consumer = VbcCodegen::new();
    consumer.import_archive_module_types(&module);
    consumer.check_source_declaration_error().unwrap();
    module
        .declaration_type_bindings
        .get_mut(&Text::from("api"))
        .unwrap()
        .insert("Local".into(), Some("other.Token".into()));
    consumer.import_archive_module_types(&module);
    let error = consumer
        .check_source_declaration_error()
        .unwrap_err()
        .to_string();
    assert!(
        error.contains("conflicting lexical type bindings"),
        "{error}"
    );
}
