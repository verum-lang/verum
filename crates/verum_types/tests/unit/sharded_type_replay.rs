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

mod prelude_registrations {
    use super::{
        Arc, CoreMetadataIndex, KEY, TypeChecker, TypeError, encode_metadata_v2, metadata,
    };
    use crate::infer::source_type_registration::SourceTypeRegistration;
    use verum_modules::ModuleRegistry;

    #[test]
    fn forks_share_completed_registrations_but_publish_local_additions_separately() {
        let mut data = metadata();
        let mut second = data.types.get(&KEY.into()).unwrap().clone();
        second.name = "Envelope".into();
        second.source_declaration.as_mut().unwrap().name.name = second.name.clone();
        data.types.insert("demo.units.Envelope".into(), second);
        let bytes = encode_metadata_v2(&data).unwrap();
        let index = Arc::new(CoreMetadataIndex::open_owned(bytes.into()).unwrap());
        let mut checker = TypeChecker::new_with_core_index(index.clone());
        checker.register_primitives();
        let (_, first) = checker
            .load_metadata_source_type(index.type_for_replay(KEY).unwrap())
            .unwrap();
        let seed = checker.source_type_registration.capture_seed(None).unwrap();
        checker.source_type_registration = SourceTypeRegistration::from_seed(&seed);
        let sibling = SourceTypeRegistration::from_seed(&seed);
        let shared = sibling.completed_source(&first).unwrap();
        drop(seed);
        let unchanged = checker.source_type_registration.capture_seed(None).unwrap();
        let again = SourceTypeRegistration::from_seed(&unchanged);
        assert!(std::ptr::eq(
            shared,
            again.completed_source(&first).unwrap()
        ));

        let (_, local) = checker
            .load_metadata_source_type(index.type_for_replay("demo.units.Envelope").unwrap())
            .unwrap();
        // Handle identity also detects a whole-map copy on the first local write.
        assert!(std::ptr::eq(
            shared,
            checker
                .source_type_registration
                .completed_source(&first)
                .unwrap()
        ));
        assert!(checker.source_type_registration.is_completed(&local));
        assert!(!sibling.is_completed(&local));
        let next = checker.source_type_registration.capture_seed(None).unwrap();
        let fork = SourceTypeRegistration::from_seed(&next);
        assert!(fork.is_completed(&first));
        assert!(fork.is_completed(&local));
        assert_eq!(index.loaded_shard_count(), 1);
        assert!(checker.take_deferred_errors().is_empty());
    }

    #[test]
    fn capture_requires_an_unobserved_frozen_target_on_the_checker_backing() {
        let mut registry = ModuleRegistry::new();
        let (mut observed, _) = registry.observe_snapshot();
        observed.freeze();
        let mut checker = TypeChecker::with_minimal_context();
        checker.set_module_registry_direct(observed.clone());
        let mut other = ModuleRegistry::new();
        other.freeze();
        for invalid in [&registry, &observed, &other] {
            assert!(
                checker
                    .capture_prelude_seed(invalid, Default::default())
                    .is_none()
            );
        }
        // An active recorder on the checker is expected during source admission.
        registry.freeze();
        assert!(
            checker
                .capture_prelude_seed(&registry, Default::default())
                .is_some()
        );
    }

    #[test]
    fn repeated_registration_preserves_the_inherited_frozen_receipt() {
        let data = metadata();
        let descriptor = data.types.get(&KEY.into()).unwrap();
        let declaration = descriptor.source_declaration.as_ref().unwrap();
        let live = ModuleRegistry::new();
        let mut frozen = live.clone();
        frozen.freeze();
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_primitives();
        checker.set_module_registry_direct(frozen.clone());
        checker.load_metadata_source_type(descriptor).unwrap();
        let seed = checker
            .capture_prelude_seed(&frozen, Default::default())
            .unwrap();
        let mut fork = TypeChecker::fork_from_prelude_seed(&seed);
        // The live clone is the original backing. Eager registration, unlike
        // a metadata cache hit, commits a second transaction for the same key.
        fork.set_current_module_path("demo.units");
        fork.set_module_registry_direct(live);
        fork.register_type_declaration(declaration).unwrap();
        fork.load_metadata_source_type(descriptor).unwrap();
        assert!(
            fork.capture_prelude_seed(&frozen, Default::default())
                .is_some()
        );
        // A third transaction imports the second's tracked receipt.
        fork.register_type_declaration(declaration).unwrap();

        // Even an identical empty catalog cannot replace an exact receipt.
        let mut other = ModuleRegistry::new();
        other.freeze();
        fork.set_module_registry_direct(other.clone());
        assert!(
            fork.capture_prelude_seed(&other, Default::default())
                .is_none()
        );
        assert!(matches!(
            fork.load_metadata_source_type(descriptor),
            Err(TypeError::SourceRegistration { message, .. })
                if message.contains("frozen module registry snapshot was replaced")
        ));
    }

    #[test]
    fn repeated_registration_carries_forward_reads_of_the_inherited_key() {
        let data = metadata();
        let descriptor = data.types.get(&KEY.into()).unwrap();
        let declaration = descriptor.source_declaration.as_ref().unwrap();
        let mut registry = ModuleRegistry::new();
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_primitives();
        checker.set_module_registry_direct(registry.clone());
        checker.set_current_module_path("demo.units");
        let key = verum_common::Text::from(KEY);
        checker
            .with_source_type_registration(declaration, key.clone(), |checker| {
                assert!(checker.module_registry().read().path_aliases().is_empty());
                checker.register_type_declaration(declaration)
            })
            .unwrap();
        let seed = checker.source_type_registration.capture_seed(None).unwrap();
        checker.source_type_registration = SourceTypeRegistration::from_seed(&seed);
        checker.register_type_declaration(declaration).unwrap();
        // A change outside the live read set must still permit reuse.
        registry.set_cog_name("unrelated");
        checker.set_module_registry_direct(registry.clone());
        checker
            .require_source_dependencies(&key, declaration.span)
            .unwrap();
        registry.register_path_alias("selected", "demo.other");
        checker.set_module_registry_direct(registry);
        assert!(matches!(
            checker.require_source_dependencies(&key, declaration.span),
            Err(TypeError::SourceRegistration { message, .. })
                if message.contains("module alias table changed")
        ));
    }

    #[test]
    fn refreezing_inherited_registrations_replaces_and_rechecks_the_receipt() {
        let data = metadata();
        let descriptor = data.types.get(&KEY.into()).unwrap();
        let mut registry = ModuleRegistry::new();
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_primitives();
        checker.set_module_registry_direct(registry.clone());
        let (_, key) = checker.load_metadata_source_type(descriptor).unwrap();
        let initial = checker.source_type_registration.capture_seed(None).unwrap();
        checker.source_type_registration = SourceTypeRegistration::from_seed(&initial);

        // Freeze the very same backing. Subsequent reuse now requires that identity.
        registry.freeze();
        checker.set_module_registry_direct(registry.clone());
        let seed = checker
            .capture_prelude_seed(&registry, Default::default())
            .unwrap();
        let mut fork = TypeChecker::fork_from_prelude_seed(&seed);
        assert!(fork.source_type_registration.is_completed(&key));
        fork.set_module_registry_direct(registry.clone());
        fork.load_metadata_source_type(descriptor).unwrap();
        assert!(
            fork.capture_prelude_seed(&registry, Default::default())
                .is_some()
        );

        let mut other = ModuleRegistry::new();
        other.freeze();
        fork.set_module_registry_direct(other.clone());
        // Current backing matches the target now. The inherited receipt
        // still belongs to the previous frozen snapshot and must reject it.
        assert!(
            fork.capture_prelude_seed(&other, Default::default())
                .is_none()
        );
        assert!(matches!(
            fork.load_metadata_source_type(descriptor),
            Err(TypeError::SourceRegistration { message, .. })
                if message.contains("frozen module registry snapshot was replaced")
        ));
    }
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
