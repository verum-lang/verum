//! Open receivers have a protocol owner even without a nominal parent.
#![cfg(feature = "codegen")]
use verum_common::Map;
use verum_fast_parser::Parser;
use verum_vbc::{
    FunctionId, VbcModule,
    codegen::{CodegenConfig, CodegenErrorKind, VbcCodegen},
    types::{TypeId, TypeRef},
};

fn produce() -> VbcModule {
    let source = r#"
        module api;
        public type Build<A> is protocol { fn build(input: A) -> Self; };
        implement<T> Build<T> for T { fn build(input: T) -> T { input } }
    "#;
    VbcCodegen::with_config(CodegenConfig::new("api"))
        .compile_module(&Parser::new(source).parse_module().unwrap())
        .unwrap()
}

fn wire(module: &VbcModule) -> VbcModule {
    let bytes = verum_vbc::serialize::serialize_module(module).unwrap();
    verum_vbc::deserialize::deserialize_module(&bytes).unwrap()
}

fn import(module: &VbcModule) -> Result<VbcModule, verum_vbc::codegen::CodegenError> {
    let mut consumer = VbcCodegen::with_config(CodegenConfig::new("client"));
    consumer.import_archive_module_types(module);
    consumer.check_source_declaration_error()?;
    merge(consumer, module)
}

fn merge(
    mut consumer: VbcCodegen,
    module: &VbcModule,
) -> Result<VbcModule, verum_vbc::codegen::CodegenError> {
    let ids: Map<_, _> = module
        .functions
        .iter()
        .map(|f| (f.id.0, FunctionId(f.id.0 + 1200)))
        .collect();
    consumer.merge_archive_function_bodies(module, &ids.into());
    consumer.finalize_module_from_state()
}

fn method(module: &VbcModule) -> FunctionId {
    let protocol = module
        .types
        .iter()
        .find(|ty| !ty.blanket_implementations.is_empty())
        .unwrap();
    let row = &protocol.blanket_implementations[0];
    let id = FunctionId(row.methods[0]);
    let descriptor = module.get_function(id).expect("implementation method");
    assert!(descriptor.parent_type.is_none());
    assert_eq!(
        descriptor.source_receiver,
        Some(TypeRef::Generic(descriptor.type_params[0].id))
    );
    id
}

#[test]
fn parentless_static_method_imports_through_its_protocol() {
    let source = produce();
    for archive in [&source, &wire(&source)] {
        let id = method(archive);
        let source_definition = archive.get_function(id).unwrap().source_definition.unwrap();
        let image = import(archive).expect("exact open receiver");
        let body = image
            .functions
            .iter()
            .find(|f| f.source_definition == Some(source_definition))
            .unwrap();
        assert_eq!(body.type_params.len(), 1);
        assert!(body.explicit_type_param_ids.is_empty());
        assert_eq!(
            body.source_receiver,
            Some(TypeRef::Generic(body.type_params[0].id))
        );
    }
}

#[test]
fn generic_names_and_abi_are_insufficient_without_the_exact_implementation() {
    let module = wire(&produce());
    let id = method(&module);
    for mutation in [
        "scope", "slot", "receiver", "source", "protocol", "method", "origin",
    ] {
        let mut damaged = module.clone();
        let alien = damaged.intern_string("alien");
        let protocol = damaged
            .types
            .iter_mut()
            .find(|ty| !ty.blanket_implementations.is_empty())
            .unwrap();
        let row = &mut protocol.blanket_implementations[0];
        match mutation {
            "scope" => row.application.as_mut().unwrap().scope[0] ^= 1,
            "slot" => row.methods[0] = u32::MAX,
            "receiver" => {
                damaged.get_function_mut(id).unwrap().source_receiver =
                    Some(TypeRef::Concrete(TypeId::INT))
            }
            "source" => row.source_implementation = None,
            "protocol" => row.protocol.0 = TypeId::INT.0,
            "method" => {
                damaged
                    .get_function_mut(id)
                    .unwrap()
                    .declaration_identity
                    .as_mut()
                    .unwrap()
                    .source_name = alien
            }
            _ => damaged.get_function_mut(id).unwrap().origin_module = Some(alien),
        }
        let error = import(&damaged).expect_err(mutation);
        assert!(
            matches!(error.kind, CodegenErrorKind::InvalidSourceSignature(_)),
            "{mutation}: {error}"
        );
    }
}

#[test]
fn import_diagnostics_qualify_the_owner_once_and_retain_the_rejection_reason() {
    let source = wire(&produce());
    let id = method(&source);
    for (spelling, expected) in [
        ("T.build", "api.T.build"),
        ("api.T.build", "api.T.build"),
        ("apiary.T.build", "api.apiary.T.build"),
    ] {
        let mut damaged = source.clone();
        let name = damaged.intern_string(spelling);
        damaged.get_function_mut(id).unwrap().name = name;
        // Register valid types first. A missing row at that boundary is an
        // error about the protocol, before any callable has been selected.
        let mut consumer = VbcCodegen::with_config(CodegenConfig::new("client"));
        consumer.import_archive_module_types(&damaged);
        consumer.check_source_declaration_error().unwrap();
        let protocol = damaged
            .types
            .iter_mut()
            .find(|ty| !ty.blanket_implementations.is_empty())
            .unwrap();
        protocol.blanket_implementations[0].source_implementation = None;
        let error = merge(consumer, &damaged).expect_err(spelling);
        assert!(matches!(
            error.kind,
            CodegenErrorKind::InvalidSourceSignature(_)
        ));
        let message = error.to_string();
        assert!(
            message.contains("open receiver requires an exact retained protocol implementation"),
            "{message}"
        );
        assert_eq!(
            error.context.as_deref(),
            Some(format!("imported callable {expected}").as_str())
        );
        assert_eq!(message.matches("imported callable").count(), 1, "{message}");
    }
}
