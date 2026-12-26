//! Context aliases must keep their declaration's signatures and value state.
use verum_ast::{FileId, ItemKind, Module};
use verum_common::{List, Shared, Text};
use verum_fast_parser::{FastParser, Parser};
use verum_modules::{ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module};
use verum_types::{
    Type, TypeChecker, core_metadata::CoreMetadata, module_projection::project_modules,
};

fn register(registry: &mut ModuleRegistry, owner: &str, source: &str) {
    let id = registry.allocate_id();
    let file = FileId::new(id.as_u32());
    let path = ModulePath::from_str(owner);
    let ast = FastParser::new().parse_module_str(source, file).unwrap();
    let exports = extract_exports_from_module(&ast, id, &path).unwrap();
    let mut info = ModuleInfo::new(id, path, ast, file, source.into());
    info.exports = exports;
    registry.register(info);
}

fn prepare(checker: &mut TypeChecker, mut registry: ModuleRegistry, client: &str) -> Module {
    register(&mut registry, "demo.client", client);
    let module = registry.get_by_path("demo.client").unwrap().ast.clone();
    checker.set_current_cog("demo");
    checker.set_current_module_path("demo.client");
    checker.set_module_registry_direct(registry);
    let errors = checker.prepare_module_declarations(&module);
    assert!(errors.is_empty(), "{errors:?}");
    module
}

fn check_bodies(checker: &mut TypeChecker, module: &Module) -> List<Text> {
    let mut errors = List::new();
    checker.with_module_declarations(module, |checker| {
        for item in &module.items {
            if matches!(&item.kind, ItemKind::Function(_))
                && let Err(error) = checker.check_item(item)
            {
                errors.push(error);
            }
        }
    });
    errors.extend(checker.take_deferred_errors());
    errors
        .iter()
        .chain(checker.diagnostic_sources())
        .map(|error| format!("{error:?}").into())
        .collect()
}

#[test]
fn projected_reexport_is_lazy_under_the_selected_alias_only() {
    let source =
        Parser::new("public context Device { fn size() -> Int; unsafe fn take(slot:Int)->Int; }")
            .parse_module()
            .unwrap();
    let ItemKind::Context(decl) = &source.items[0].kind else {
        panic!("missing context")
    };
    let mut metadata = CoreMetadata::default();
    metadata.context_declarations.push("Device".into());
    metadata
        .context_declaring_modules
        .insert("Device".into(), "core.provider".into());
    metadata
        .context_decl_nodes
        .insert("Device".into(), decl.clone());
    metadata.module_reexports.insert(
        "core.api".into(),
        List::from_iter([("Peripheral".into(), "Device".into(), "core.provider".into())]),
    );
    let metadata = Shared::new(metadata).into_arc();
    for (call, accepted) in [("Sensor.size()", true), ("Sensor.take(1)", false)] {
        let mut registry = ModuleRegistry::new();
        for info in project_modules(&metadata, None, |_| registry.allocate_id()).unwrap() {
            registry.register(info);
        }
        let mut checker = TypeChecker::with_minimal_context();
        checker.register_primitives();
        checker.set_core_metadata(metadata.clone());
        checker.register_archived_context("Device".into(), decl.clone());
        let client = format!(
            "mount core.api.{{Peripheral as Sensor}};
             fn read() -> Int using [Sensor] {{ {call} }}"
        );
        let module = prepare(&mut checker, registry, &client);
        for name in ["Device", "Sensor"] {
            assert!(checker.context_resolver().is_context_defined(&name.into()));
            assert!(
                checker
                    .context_resolver()
                    .get_context_type(&name.into())
                    .is_none()
            );
        }
        let errors = check_bodies(&mut checker, &module);
        if accepted {
            assert!(errors.is_empty(), "{errors:?}");
        } else {
            assert!(
                errors
                    .iter()
                    .any(|e| e.contains("requires an unsafe block")),
                "{errors:?}"
            );
        }
        assert!(matches!(
            checker
                .context_resolver()
                .get_context_type(&"Sensor".into()),
            Some(Type::Record(_))
        ));
        assert!(
            checker
                .context_resolver()
                .get_context_type(&"Device".into())
                .is_none()
        );
    }
}

#[test]
fn importing_a_homonym_as_an_alias_preserves_both_signature_owners() {
    for (left, right, accepted) in [("x", "y", true), ("y", "x", false)] {
        let mut registry = ModuleRegistry::new();
        for (owner, field) in [("demo.left", "left:Int"), ("demo.right", "right:Bool")] {
            let source = format!(
                "public type Token is {{ {field} }};
                 public context Jobs {{ fn run(token:Token)->Bool; }}"
            );
            register(&mut registry, owner, &source);
        }
        let mut checker = TypeChecker::new();
        checker.register_primitives();
        let client = format!(
            "mount demo.left.Jobs;
             mount demo.right.{{Jobs as Worker}};
             fn test_jobs(x:demo.left.Token,y:demo.right.Token)->Bool using [Jobs,Worker] {{
                 Jobs.run({left}) && Worker.run({right})
             }}"
        );
        let module = prepare(&mut checker, registry, &client);
        let errors = check_bodies(&mut checker, &module);
        if accepted {
            assert!(errors.is_empty(), "{client}: {errors:?}");
        } else {
            assert!(
                errors.iter().any(|e| e.to_lowercase().contains("mismatch")),
                "{client}: {errors:?}"
            );
        }
    }
}

// The producer also publishes a nominal protocol descriptor for each archived
// service. Loading that descriptor must not implicitly mount the service or
// make its own qualified name look like a competing user type.
fn projected_service_errors(source: &str) -> List<Text> {
    projected_service_snapshot(source, source)
}

fn projected_service_snapshot(source: &str, registered: &str) -> List<Text> {
    use verum_common::ResourceDiscipline;
    use verum_types::{
        core_metadata::{CORE_METADATA_VERSION, TypeDescriptor, TypeDescriptorKind},
        core_metadata_index::{CoreMetadataIndex, encode_metadata_v2},
        module_projection::project_modules_from_index,
    };
    let provider =
        Parser::new("public context Device { fn read(n:Int)->Bool; fn echo<T>(n:T)->T; }")
            .parse_module()
            .unwrap();
    let ItemKind::Context(decl) = &provider.items[0].kind else {
        panic!("missing context")
    };
    let mut metadata = CoreMetadata {
        version: CORE_METADATA_VERSION,
        ..Default::default()
    };
    metadata.context_declarations.push("Device".into());
    metadata
        .context_declaring_modules
        .insert("Device".into(), "core.provider".into());
    metadata
        .context_decl_nodes
        .insert("Device".into(), decl.clone());
    metadata
        .declared_context_owners
        .insert("core.provider.Device".into());
    metadata.module_reexports.insert(
        "core.api".into(),
        List::from_iter([("Peripheral".into(), "Device".into(), "core.provider".into())]),
    );
    let descriptor = TypeDescriptor {
        name: "Device".into(),
        module_path: "core.provider".into(),
        origin_module_path: None,
        source_declaration: None,
        generic_params: List::new(),
        kind: TypeDescriptorKind::Protocol {
            super_protocols: List::new(),
            associated_types: List::new(),
            required_methods: List::new(),
            default_methods: List::new(),
        },
        size: None,
        alignment: None,
        methods: List::new(),
        implements: List::new(),
        decl_span: None,
        is_public: true,
        is_transparent_wrapper: false,
        resource_discipline: ResourceDiscipline::Unrestricted,
    };
    for key in ["Device", "core.provider.Device"] {
        metadata.types.insert(key.into(), descriptor.clone());
    }
    let index = std::sync::Arc::new(
        CoreMetadataIndex::open_owned(encode_metadata_v2(&metadata).unwrap().into()).unwrap(),
    );
    let mut registry = ModuleRegistry::new();
    for info in project_modules_from_index(&index, None, |_| registry.allocate_id()).unwrap() {
        registry.register(info);
    }
    let mut checker = TypeChecker::new_with_core_index(index);
    checker.register_primitives();
    register(&mut registry, "demo.client", registered);
    let client = registry.get_by_path("demo.client").unwrap();
    let module = FastParser::new()
        .parse_module_str(source, client.file_id)
        .unwrap();
    checker.set_module_registry_direct(registry);
    checker.register_stdlib_types_for_module(&module);
    checker.register_archived_context("Device".into(), decl.clone());
    checker.set_current_cog("demo");
    checker.set_current_module_path("demo.client");
    let declarations = checker.prepare_module_declarations(&module);
    let mut errors = List::new();
    checker.with_module_declarations(&module, |checker| {
        for item in &module.items {
            if let Some(error) = checker.body_diagnostic(item, &declarations) {
                errors.push(error);
            }
        }
    });
    errors.extend(checker.take_deferred_errors());
    declarations
        .iter()
        .chain(&errors)
        .chain(checker.diagnostic_sources())
        .map(|error| format!("{error:?}").into())
        .collect()
}

#[test]
fn archived_names_do_not_authorize_source_requirements_or_calls() {
    for source in [
        "fn read() using [Device] {}",
        "fn read() using [!Device] {}",
        "fn read()->Bool using [Device] { Device.read(1) }",
        "fn read()->Bool { Device.read(1) }",
        "fn read()->fn(Int)->Bool { Device.read }",
        "mount core.api.{Peripheral as Sensor}; fn read() using [Device] {}",
    ] {
        let errors = projected_service_errors(source);
        assert_eq!(errors.len(), 1, "{source}: {errors:?}");
        assert!(
            errors[0].contains("UndefinedContext"),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn an_import_is_not_a_runtime_provider() {
    for source in [
        "mount core.provider.Device; fn read()->Bool { Device.read(1) }",
        "mount core.provider.Device; fn read()->Bool using [!Device] { Device.read(1) }",
        "mount core.provider.*; fn read()->Bool { Device.read(1) }",
        "mount core.api.{Peripheral as Sensor}; fn read()->Bool { Sensor.read(1) }",
        "mount core.provider.Device; fn read()->fn(Int)->Bool { Device.read }",
    ] {
        let errors = projected_service_errors(source);
        assert!(
            errors.iter().any(|e| e.contains("MissingContext")),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn lexical_contexts_and_real_shadows_keep_their_signatures() {
    for source in [
        "mount core.provider.Device; fn read()->Bool using [Device] { Device.read(1) }",
        "mount core.provider.*; fn read()->Bool using [Device] { Device.echo(true) }",
        "mount core.provider.Device; fn read()->Bool using [sensor:Device] { sensor.read(1) }",
        "mount core.api.{Peripheral as Sensor}; fn read()->Bool using [Sensor] { Sensor.read(1) }",
        "mount core.provider.Device; fn read()->Bool using [Device as sensor] { sensor.read(1) }",
        "context Device { fn local()->Bool; } fn read()->Bool using [Device] { Device.local() }",
        "type Device is { value:Int }; implement Device { fn read()->Int { 7 } } fn local()->Int { Device.read() }",
        "type Sensor is { value:Int }; implement Sensor { fn read(&self)->Int { self.value } } fn local(Device:Sensor)->Int { Device.read() }",
    ] {
        let errors = projected_service_errors(source);
        assert!(errors.is_empty(), "{source}: {errors:?}");
    }
}

#[test]
fn a_local_provider_requires_a_visible_contract() {
    let body = "
        type Reader is { flag:Bool };
        implement Reader {
            fn read(&self, n:Int)->Bool { self.flag }
            fn echo<T>(&self, n:T)->T { n }
        }
        fn read(provider:Reader) { provide Device = provider in { Device.read(1); } }";
    let errors = projected_service_errors(body);
    assert!(
        errors.iter().any(|e| e.contains("UndefinedContext")),
        "{errors:?}"
    );
    let errors = projected_service_errors(&format!("mount core.provider.Device; {body}"));
    assert!(errors.is_empty(), "{errors:?}");
}

#[test]
fn a_visible_method_is_still_checked_against_its_contract() {
    for (call, diagnostic) in [
        ("Device.read(true)", "Mismatch"),
        ("Device.missing(1)", "UndefinedContextMethod"),
    ] {
        let source =
            format!("mount core.provider.Device; fn read()->Bool using [Device] {{ {call} }}");
        let errors = projected_service_errors(&source);
        assert!(
            errors.iter().any(|e| e.contains(diagnostic)),
            "{source}: {errors:?}"
        );
    }
}

#[test]
fn unsaved_removal_cannot_authorize_an_archived_context() {
    let source = "fn read()->Bool using [Device] { Device.read(1) }";
    let errors =
        projected_service_snapshot(source, &format!("mount core.provider.Device; {source}"));
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].contains("UndefinedContext"), "{errors:?}");
}
