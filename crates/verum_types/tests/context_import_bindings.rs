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
