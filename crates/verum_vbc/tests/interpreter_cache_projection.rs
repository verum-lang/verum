//! Execution-only source selection must not become a second admission path.

use verum_ast::{ItemKind, source_implementation::AssociatedImplementationSource as Source};
use verum_common::Text;
use verum_fast_parser::Parser;
use verum_vbc::{
    VbcModule,
    deserialize::{deserialize_archive_member_validated, deserialize_module_validated},
    interpreter::InterpreterImage,
    serialize::{serialize_archive_member, serialize_interpreter_cache, serialize_module},
    types::{TypeDescriptor, TypeId, TypeKind},
};

fn implementation(origin: &str, text: &str) -> Source {
    let ast = Parser::new(text).parse_module().unwrap();
    let ItemKind::Impl(declaration) = &ast.items[0].kind else {
        panic!("expected implementation")
    };
    Source::new(origin.into(), declaration).unwrap()
}

fn packet(source: Source) -> VbcModule {
    let mut module = VbcModule::new("library".into());
    let mut descriptor = TypeDescriptor {
        id: TypeId(TypeId::FIRST_USER),
        name: module.intern_string("Packet"),
        kind: TypeKind::Record,
        alignment: 8,
        ..TypeDescriptor::default()
    };
    descriptor.source_inherent_implementations.push(source);
    module.types.push(descriptor);
    module
}

#[test]
fn only_the_execution_image_omits_unused_inherent_sources() {
    let mut module = packet(implementation(
        "extensions",
        "implement Packet { fn ready(&self) -> Bool { true } }",
    ));
    let full = serialize_module(&module).unwrap();
    let cache = serialize_interpreter_cache(&mut module).unwrap();
    assert!(cache.len() < full.len());
    assert_eq!(full, serialize_module(&module).unwrap());
    let archive =
        deserialize_archive_member_validated(&serialize_archive_member(&module).unwrap()).unwrap();
    assert_eq!(archive.types[0].source_inherent_implementations.len(), 1);
    let image = InterpreterImage::decode(&cache).unwrap();
    assert!(
        image.module().types[0]
            .source_inherent_implementations
            .is_empty()
    );
    module.types[0].source_inherent_implementations.clear();
    assert_eq!(
        cache.as_slice(),
        serialize_module(&module).unwrap().as_slice()
    );
    assert!(InterpreterImage::decode(&cache.as_slice()[..cache.len() - 1]).is_err());
    let mut damaged = cache;
    damaged[verum_vbc::format::HEADER_SIZE] ^= 1;
    assert!(InterpreterImage::decode(&damaged).is_err());
}

#[test]
fn anonymous_binding_retains_its_only_owner() {
    let mut module = packet(implementation("", "implement Packet {}"));
    let mut names = verum_common::OrderedMap::new();
    names.insert("Thing".into(), Some("library.Packet".into()));
    module.declaration_type_bindings.insert(Text::new(), names);
    let cache = serialize_interpreter_cache(&mut module).unwrap();
    let decoded = deserialize_module_validated(&cache).unwrap();
    assert_eq!(decoded.types[0].source_inherent_implementations.len(), 1);
    assert_eq!(
        decoded.declaration_type_bindings,
        module.declaration_type_bindings
    );
    module.types[0].source_inherent_implementations.clear();
    assert!(serialize_interpreter_cache(&mut module).is_err());
}

#[test]
fn wrong_role_or_excessive_count_cannot_disappear_in_projection() {
    let mut module = packet(implementation(
        "extensions",
        "implement Visitor for Packet {}",
    ));
    let error = serialize_interpreter_cache(&mut module).unwrap_err();
    assert!(
        error
            .to_string()
            .contains("inherent carrier contains a protocol"),
        "{error}"
    );
    let row = implementation("extensions", "implement Packet {}");
    module.types[0].source_inherent_implementations = std::iter::repeat_n(row, 4097).collect();
    let error = serialize_interpreter_cache(&mut module).unwrap_err();
    assert!(error.to_string().contains("too many inherent"), "{error}");
}

#[test]
fn omitted_methods_need_the_same_pure_write_evidence_as_live_methods() {
    // Deliberately capture syntax without the checker's body evidence.
    let mut module = packet(implementation(
        "extensions",
        "implement Packet { pure fn ready(&self) -> Bool { true } }",
    ));
    let full = serialize_module(&module).unwrap();
    for error in [
        deserialize_module_validated(&full).unwrap_err(),
        serialize_interpreter_cache(&mut module).unwrap_err(),
    ] {
        assert!(
            error
                .to_string()
                .contains("lacks checked pure write evidence"),
            "{error}"
        );
    }
}

#[test]
fn a_wrong_producer_version_cannot_be_relabelled_as_current() {
    let mut module = packet(implementation("extensions", "implement Packet {}"));
    module.header.version_minor -= 1;
    assert!(serialize_interpreter_cache(&mut module).is_err());
}
