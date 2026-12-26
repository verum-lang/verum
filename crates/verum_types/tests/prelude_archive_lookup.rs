//! A type import must not unpack a whole unrelated archive shard just
//! because its name also spells one of that shard's variant constructors.
use std::sync::Arc;
use verum_ast::{FileId, ItemKind};
use verum_common::{List, ResourceDiscipline, Text};
use verum_fast_parser::FastParser;
use verum_modules::ModuleRegistry;
use verum_types::{
    TypeChecker,
    core_metadata::{
        CORE_METADATA_VERSION, CoreMetadata, FieldDescriptor, TypeDescriptor, TypeDescriptorKind,
        VariantCase,
    },
    core_metadata_index::{CoreMetadataIndex, encode_metadata_v2},
    module_projection::project_modules_from_index,
};

fn descriptor(name: &str, module: &str, kind: TypeDescriptorKind) -> TypeDescriptor {
    TypeDescriptor {
        name: name.into(),
        module_path: module.into(),
        origin_module_path: None,
        source_declaration: None,
        generic_params: List::new(),
        kind,
        size: None,
        alignment: None,
        methods: List::new(),
        implements: List::new(),
        decl_span: None,
        is_public: true,
        is_transparent_wrapper: false,
        resource_discipline: ResourceDiscipline::Unrestricted,
    }
}

fn fixture(parent_key: &str, namespace: &str, origin: &str) -> CoreMetadata {
    let mut metadata = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    let mut timer = descriptor(
        "Timer",
        namespace,
        TypeDescriptorKind::Variant {
            cases: List::from_iter([VariantCase {
                name: "Clock".into(),
                payload: None,
            }]),
        },
    );
    timer.origin_module_path = Some(origin.into());
    metadata.types.insert(parent_key.into(), timer);

    let ast = FastParser::new()
        .parse_module_str(
            "public type Clock is { public ticks: Int };",
            FileId::new(32),
        )
        .unwrap();
    let ItemKind::Type(decl) = &ast.items[0].kind else {
        panic!("expected a record")
    };
    let mut clock = descriptor(
        "Clock",
        "core.provider",
        TypeDescriptorKind::Record {
            fields: List::from_iter([FieldDescriptor {
                name: "ticks".into(),
                ty: "Int".into(),
                is_public: true,
                declared_visibility: Some(verum_ast::Visibility::Public),
            }]),
        },
    );
    clock.source_declaration = verum_ast::source_signature::source_type_declaration(decl).unwrap();
    let key = Text::from("core.provider.Clock");
    metadata.types.insert(key.clone(), clock);
    metadata
        .declaration_type_bindings
        .entry("core.provider".into())
        .or_default()
        .insert("Clock".into(), Some(key));
    metadata.module_reexports.insert(
        "core.prelude".into(),
        List::from_iter([("Clock".into(), "Clock".into(), "core.provider".into())]),
    );
    metadata
}

fn prepare(
    metadata: &CoreMetadata,
    source: &str,
) -> (
    Arc<CoreMetadataIndex>,
    TypeChecker,
    List<verum_types::TypeError>,
) {
    let index = Arc::new(
        CoreMetadataIndex::open_owned(encode_metadata_v2(metadata).unwrap().into()).unwrap(),
    );
    let mut registry = ModuleRegistry::new();
    for info in project_modules_from_index(&index, None, |_| registry.allocate_id()).unwrap() {
        registry.register(info);
    }
    let mut checker = TypeChecker::new_with_core_index(index.clone());
    checker.register_primitives();
    checker.set_current_module_path("demo.main");
    checker.set_module_registry_direct(registry);
    let mut module = FastParser::new()
        .parse_module_str(source, FileId::new(55))
        .unwrap();
    verum_ast::prelude::inject_implicit_prelude_mount(&mut module);
    checker.register_stdlib_types_for_module(&module);
    let mut errors = checker.prepare_module_imports(&module, "demo");
    errors.extend(checker.take_deferred_errors());
    (index, checker, errors)
}

#[test]
fn implicit_and_explicit_prelude_skip_foreign_constructor_shards() {
    for key in ["Timer", "core.other.detail.Timer"] {
        let metadata = fixture(key, "core.other", "core.other.detail");
        for source in [
            "fn main() {}",
            "mount core.prelude.*;",
            "mount core.prelude.Clock;",
        ] {
            let (index, checker, errors) = prepare(&metadata, source);
            assert!(errors.is_empty(), "{key} {source}: {errors:?}");
            assert!(checker.resolved_type("Clock").is_some(), "{key} {source}");
            assert!(index.get_type("core.provider.Clock").is_some());
            assert_eq!(index.loaded_shard_count(), 1, "{key} {source}");
            // The second shard is present and readable. It must still load
            // if the user subsequently asks for that exact parent.
            assert!(index.get_type(key).is_some());
            assert_eq!(index.loaded_shard_count(), 2);
        }
    }
}

#[test]
fn a_possible_match_still_checks_the_owner_descriptor() {
    for owner in ["core.provider", "cog.core.provider"] {
        let metadata = fixture("Timer", owner, "core.provider.detail");
        let (index, checker, errors) = prepare(&metadata, "mount core.prelude.Clock;");
        assert!(errors.is_empty(), "{owner}: {errors:?}");
        assert!(checker.resolved_type("Clock").is_some());
        assert_eq!(index.loaded_shard_count(), 2, "{owner}");
    }
}

#[test]
fn unknown_explicit_import_is_still_diagnosed() {
    let metadata = fixture("Timer", "core.other", "core.other.detail");
    let (_, checker, errors) = prepare(&metadata, "mount core.prelude.Absent;");
    assert!(checker.resolved_type("Absent").is_none());
    assert!(
        errors
            .iter()
            .any(|error| format!("{error:?}").contains("Absent")),
        "{errors:?}"
    );
}
