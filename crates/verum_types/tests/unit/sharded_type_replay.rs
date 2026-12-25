//! Only a borrow issued by the exact, installed shard can reuse validation.

use super::TypeChecker;
use crate::TypeError;
use crate::core_metadata::{
    CORE_METADATA_VERSION, CoreMetadata, FieldDescriptor, TypeDescriptor, TypeDescriptorKind,
};
use crate::core_metadata_index::{CoreMetadataIndex, TypeDescriptorRef, encode_metadata_v2};
use std::sync::Arc;
use verum_ast::{ItemKind, Visibility};
use verum_common::{List, ResourceDiscipline};
use verum_fast_parser::Parser;

const KEY: &str = "demo.units.Packet";

fn metadata() -> CoreMetadata {
    let module = Parser::new("public type Packet is { public count: Int };")
        .parse_module()
        .unwrap();
    let ItemKind::Type(declaration) = &module.items[0].kind else {
        panic!("expected record")
    };
    let mut metadata = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    metadata.types.insert(
        KEY.into(),
        TypeDescriptor {
            source_declaration: Some(declaration.clone()),
            name: "Packet".into(),
            module_path: "demo.units".into(),
            origin_module_path: None,
            generic_params: List::new(),
            kind: TypeDescriptorKind::Record {
                fields: List::from_single(FieldDescriptor {
                    name: "count".into(),
                    ty: "Int".into(),
                    is_public: true,
                    declared_visibility: Some(Visibility::Public),
                }),
            },
            size: None,
            alignment: None,
            methods: List::new(),
            implements: List::new(),
            decl_span: None,
            is_public: true,
            is_transparent_wrapper: false,
            resource_discipline: ResourceDiscipline::Unrestricted,
        },
    );
    metadata
}

#[test]
fn replay_provenance_stays_with_one_live_index() {
    let metadata = metadata();
    let bytes: Arc<[u8]> = encode_metadata_v2(&metadata).unwrap().into();
    let installed = Arc::new(CoreMetadataIndex::open_owned(bytes.clone()).unwrap());
    let other = CoreMetadataIndex::open_owned(bytes).unwrap();
    let memory = CoreMetadataIndex::from_metadata(Arc::new(metadata));
    assert_eq!(installed.loaded_shard_count(), 0);
    let source = installed.type_for_replay(KEY).unwrap();
    assert!(source.source_checked_in(Some(&installed)));
    assert!(!source.source_checked_in(None));
    assert!(!source.source_checked_in(Some(&other)));
    assert_eq!(other.loaded_shard_count(), 0);
    assert!(
        !memory
            .type_for_replay(KEY)
            .unwrap()
            .source_checked_in(Some(&memory))
    );
    assert_eq!(installed.loaded_shard_count(), 1);
    let mut checker = TypeChecker::new_with_core_index(installed.clone());
    checker.register_primitives();
    let (_, owner) = checker.load_metadata_source_type(source).unwrap();
    assert_eq!(owner.as_str(), KEY);
    assert_eq!(installed.loaded_shard_count(), 1);
}

#[test]
fn a_detached_mutation_never_inherits_an_admitted_declaration() {
    let bytes = encode_metadata_v2(&metadata()).unwrap();
    let installed = Arc::new(CoreMetadataIndex::open_owned(bytes.into()).unwrap());
    let mut checker = TypeChecker::new_with_core_index(installed.clone());
    checker.register_primitives();
    let source = installed.type_for_replay(KEY).unwrap();
    checker.load_metadata_source_type(source).unwrap();
    let mut copied = source.descriptor().clone();
    assert!(!TypeDescriptorRef::from(&copied).source_checked_in(Some(&installed)));
    copied.source_declaration.as_mut().unwrap().name.name = "foreign.Packet".into();
    let error = checker.load_metadata_source_type(&copied).unwrap_err();
    assert!(
        matches!(&error, TypeError::UniverseBinding { message, .. }
        if message.contains("unqualified source identifier")),
        "{error:?}"
    );
    checker.load_metadata_source_type(source).unwrap();
}
