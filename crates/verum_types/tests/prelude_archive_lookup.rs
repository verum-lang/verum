//! A type import must not unpack a whole unrelated archive shard just
//! because its name also spells one of that shard's variant constructors.
use std::sync::Arc;
use verum_ast::{FileId, ItemKind};
use verum_common::{List, ResourceDiscipline, Text};
use verum_fast_parser::FastParser;
use verum_modules::ModuleRegistry;
use verum_types::{
    TypeChecker, TypeError,
    core_metadata::{
        CORE_METADATA_VERSION, CoreMetadata, FieldDescriptor, FunctionDescriptor, TypeDescriptor,
        TypeDescriptorKind, VariantCase,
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

fn surface_metadata(owners: &[&str]) -> CoreMetadata {
    let mut metadata = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    for (owner, name, public) in [
        ("provider", "ShortName", true),
        ("core.other", "Outside", true),
        ("core.provider", "Hidden", false),
        ("core.provider", "Zebra", true),
        ("core.provider", "Anchor", true),
    ] {
        if !owners.contains(&owner) {
            continue;
        }
        let mut record = descriptor(
            name,
            owner,
            TypeDescriptorKind::Record {
                fields: List::new(),
            },
        );
        record.is_public = public;
        metadata
            .types
            .insert(format!("{owner}.{name}").into(), record);
    }
    metadata
}

fn surface_index(sharded: bool, metadata: CoreMetadata) -> Arc<CoreMetadataIndex> {
    Arc::new(if sharded {
        CoreMetadataIndex::open_owned(encode_metadata_v2(&metadata).unwrap().into()).unwrap()
    } else {
        CoreMetadataIndex::from_metadata(Arc::new(metadata))
    })
}

// An empty registry forces the directory to supply the names, without
// projected exports or a pre-registration pass populating the checker.
fn mount(checker: &mut TypeChecker, source: &str) -> Result<(), TypeError> {
    let module = FastParser::new()
        .parse_module_str(source, FileId::new(56))
        .unwrap();
    let ItemKind::Mount(import) = &module.items[0].kind else {
        panic!("expected a mount")
    };
    checker.process_import(import, "demo.main", &ModuleRegistry::new())
}

#[test]
fn glob_uses_only_the_exact_public_bucket_and_keeps_unrelated_shards_cold() {
    for sharded in [false, true] {
        let index = surface_index(sharded, surface_metadata(&["core.provider", "core.other"]));
        let mut checker = TypeChecker::new_with_core_index(index.clone());
        checker.set_current_module_path("demo.main");
        checker.register_primitives();
        mount(&mut checker, "mount core.provider.*;").unwrap();
        for visible in ["Anchor", "Zebra"] {
            assert!(checker.resolved_type(visible).is_some(), "{visible}");
        }
        for hidden in ["Hidden", "Outside"] {
            assert!(checker.resolved_type(hidden).is_none(), "{hidden}");
        }
        assert!(matches!(
            mount(&mut checker, "mount core.missing.*;"),
            Err(TypeError::ImportModuleNotFound { .. })
        ));
        assert!(checker.take_deferred_errors().is_empty());
        if sharded {
            assert_eq!(index.loaded_shard_count(), 1);
            assert!(index.get_type("core.other.Outside").is_some());
            assert_eq!(index.loaded_shard_count(), 2);
        }
    }
}

#[test]
fn exact_type_bucket_does_not_hide_functions_under_the_stripped_owner() {
    for with_function in [false, true] {
        let mut metadata = surface_metadata(&["core.provider", "provider", "core.other"]);
        if with_function {
            // A function key can itself be a prefix of a longer key.
            for name in ["ping", "ping.detail"] {
                metadata.functions.insert(
                    format!("provider.{name}").into(),
                    FunctionDescriptor {
                        source_signature: None,
                        name: name.into(),
                        module_path: "provider".into(),
                        origin_module_path: None,
                        generic_params: List::new(),
                        params: List::new(),
                        return_type: "Int".into(),
                        contexts: List::new(),
                        is_async: false,
                        is_unsafe: false,
                        intrinsic_id: None,
                        parent_type: None,
                        impl_generic_names: List::new(),
                        is_const: false,
                        decl_span: None,
                        is_public: true,
                        explicit_type_param_ids: None,
                    },
                );
            }
        }
        let index = surface_index(true, metadata);
        let mut checker = TypeChecker::new_with_core_index(index.clone());
        checker.set_current_module_path("demo.main");
        checker.register_primitives();
        mount(&mut checker, "mount core.provider.*;").unwrap();
        assert!(checker.resolved_type("Anchor").is_some());
        for hidden in ["Hidden", "ShortName", "Outside"] {
            assert!(checker.resolved_type(hidden).is_none(), "{hidden}");
        }
        let bindings = checker.take_resolved_mount_bindings();
        assert_eq!(
            bindings.get(&Text::from("ping")).map(Text::as_str),
            with_function.then_some("provider.ping"),
        );
        assert!(!bindings.contains_key(&Text::from("detail")));
        assert!(checker.take_deferred_errors().is_empty());
        // Value lookup probes both owner spellings, even on a type import.
        // The independent owner must remain cold until explicitly queried.
        assert_eq!(index.loaded_shard_count(), 2);
        assert!(index.get_type("core.other.Outside").is_some());
        assert_eq!(index.loaded_shard_count(), 3);
    }
}

#[test]
fn missing_item_suggestions_retry_stripped_owner_only_until_an_exact_bucket_exists() {
    for sharded in [false, true] {
        let mut checker = TypeChecker::new_with_core_index(surface_index(
            sharded,
            surface_metadata(&["provider"]),
        ));
        checker.set_current_module_path("demo.main");
        checker.register_primitives();
        for exact in [false, true] {
            if exact {
                checker.set_core_index(surface_index(
                    sharded,
                    surface_metadata(&["provider", "core.provider"]),
                ));
            }
            let error = mount(&mut checker, "mount core.provider.Absent;").unwrap_err();
            let TypeError::ImportItemNotFound {
                available_items, ..
            } = error
            else {
                panic!("unexpected diagnostic: {error:?}")
            };
            let expected: &[&str] = if exact {
                &["Anchor", "Zebra"]
            } else {
                &["ShortName"]
            };
            assert!(
                available_items
                    .iter()
                    .map(Text::as_str)
                    .eq(expected.iter().copied()),
                "sharded={sharded}, exact={exact}: {available_items:?}"
            );
            assert!(checker.take_deferred_errors().is_empty());
        }
    }
}
