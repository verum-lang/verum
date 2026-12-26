//! The reusable prefix is tied to the actual declaration inputs of one pass.
use std::sync::Arc;
use verum_ast::{FileId, ItemKind, Module, prelude::inject_implicit_prelude_mount};
use verum_common::{Map, Set, Shared, Text};
use verum_fast_parser::FastParser;
use verum_modules::{
    ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
};
use verum_types::{
    AnalysisControl, CoreMetadataIndex, CoreMetadataSnapshot, SiblingPrelude, TypeChecker,
    core_metadata::CoreMetadata,
    module_projection::project_modules_from_index,
    protocol::{CoherenceMode, ProtocolBound},
    ty::{Type, TypeVar},
};

fn sibling(id: u32, source: &str) -> Module {
    let mut module = FastParser::new()
        .parse_module_str(source, FileId::new(id))
        .unwrap();
    inject_implicit_prelude_mount(&mut module);
    module
}

fn archive() -> CoreMetadataSnapshot {
    CoreMetadataSnapshot::prepare(
        Arc::new(CoreMetadata::default()),
        &AnalysisControl::default(),
    )
    .unwrap()
}

#[test]
fn only_the_injected_mount_is_a_candidate() {
    for source in [
        "mount core.prelude.*; fn one() -> Int { 1 }",
        "mount other.answer; fn one() -> Int { answer() }",
        "@repr(C) public fn one() -> Int { 1 }",
        "@inline fn one() -> Int { 1 }",
        "type Local is { value: Int };",
    ] {
        assert!(!SiblingPrelude::eligible("app.one", &sibling(1, source)));
    }
    let module = sibling(1, "fn one() -> Int { 1 }");
    assert!(!SiblingPrelude::eligible("core.one", &module));
    assert!(!SiblingPrelude::eligible("std.one", &module));
    assert!(SiblingPrelude::eligible("app.one", &module));
}

#[test]
fn registry_archive_signature_and_method_changes_are_misses() {
    let source = "public fn answer() -> Int { 42 }";
    let file = FileId::new(1);
    let ast = FastParser::new().parse_module_str(source, file).unwrap();
    let id = ModuleId::new(0);
    let path = ModulePath::from_str("core.prelude");
    let mut info = ModuleInfo::new(id, path.clone(), ast.clone(), file, source.into());
    info.exports = extract_exports_from_module(&ast, id, &path).unwrap();
    let mut registry = ModuleRegistry::new();
    registry.register(info);
    check_prefix(registry, archive(), "fn second() -> Int { answer() }");

    // An explicit path exercises the release's projected exports and shared
    // descriptor index in addition to the small source-backed unit fixture.
    if let Some(path) = std::env::var_os("VERUM_TEST_CORE_METADATA") {
        let metadata =
            Arc::new(CoreMetadataIndex::open_owned(std::fs::read(path).unwrap().into()).unwrap());
        assert!(metadata.is_sharded());
        assert!(
            metadata
                .context_decl_nodes()
                .keys()
                .all(|name| { metadata.context_declaring_modules().contains_key(name) })
        );
        let snapshot =
            CoreMetadataSnapshot::prepare_from_index(metadata.clone(), &AnalysisControl::default())
                .unwrap();
        let mut registry = ModuleRegistry::new();
        let scope = Set::from_iter([Text::from("core.prelude")]);
        let modules =
            project_modules_from_index(&metadata, Some(&scope), |_| registry.allocate_id())
                .unwrap();
        for module in modules {
            registry.register(module);
        }
        assert!(registry.get_by_path("core.prelude").is_some());
        check_prefix(registry, snapshot, "fn second() -> Int { 2 }");
        eprintln!("VRMETA2 prelude capture, fork and invalidation verified");
    }
}

fn check_prefix(registry: ModuleRegistry, snapshot: CoreMetadataSnapshot, source: &str) {
    let registry = Shared::new(parking_lot::RwLock::new(registry));
    let methods = Shared::new(parking_lot::RwLock::new(Map::new()));
    let configure = |path: &str, archive: &CoreMetadataSnapshot| {
        let mut checker = TypeChecker::with_shared_methods(methods.clone());
        checker.set_module_registry(registry.clone());
        let index = archive.index();
        for name in index
            .context_decl_nodes()
            .keys()
            .chain(index.context_declarations())
        {
            checker.register_protocol_as_context(name.clone());
        }
        checker.register_builtins();
        checker.set_current_module_path(path);
        checker.set_core_snapshot(archive);
        checker
    };
    let a = sibling(2, "fn first() -> Int { 1 }");
    let b = sibling(3, source);
    let mut first = configure("app.first", &snapshot);
    let registered = registry.read().clone();
    first.register_stdlib_types_for_module(&a);
    for (name, declaration) in snapshot.index().context_decl_nodes() {
        first.register_archived_context(name.clone(), declaration.clone());
    }
    let ItemKind::Mount(import) = &a.items[0].kind else {
        panic!("implicit prelude")
    };
    first
        .process_import(import, "app.first", &registered)
        .unwrap();
    let variable = TypeVar::fresh();
    let bounds = verum_common::List::from_iter([ProtocolBound::object("owner.Evidence")]);
    first.register_type_var_bounds(variable, bounds.clone());
    first.register_type_var_type_bound(variable, Type::Unit);
    let seed = SiblingPrelude::capture(&first, &a, &registered).expect("clean declaration prefix");
    let ItemKind::Function(local) = &a.items[1].kind else {
        panic!("local function")
    };
    first.register_function_signature(local).unwrap();

    let next = configure("app.second", &snapshot);
    let mut fork = seed.fork(&next, &b).expect("same declaration inputs");
    assert_eq!(fork.current_module_path().as_str(), "app.second");
    assert!(!fork.is_function_preregistered("first"));
    assert!(!fork.prelude_seed_applied());
    assert_eq!(fork.get_type_var_bounds(&variable), bounds);
    assert_eq!(
        fork.get_type_var_type_bounds(&variable).as_slice(),
        &[Type::Unit]
    );
    fork.check_item(&b.items[1]).unwrap();
    assert!(fork.diagnostic_sources().is_empty());
    let invalid = sibling(5, "fn second() -> Int { missing_sibling_value() }");
    let mut checked = seed
        .fork(&next, &invalid)
        .expect("same signature still hits");
    let fault = checked.body_diagnostic(&invalid.items[1], &[]);
    assert!(
        fault
            .iter()
            .chain(checked.diagnostic_sources().iter())
            .any(|error| {
                error.span().file_id == invalid.file_id
                    && matches!(error, verum_types::TypeError::UnboundVariable { name, .. }
                if name.as_str() == "missing_sibling_value")
            })
    );
    assert!(
        seed.fork(&configure("other.second", &snapshot), &b)
            .is_none()
    );
    assert!(
        seed.fork(&configure("app.second", &archive()), &b)
            .is_none()
    );
    assert!(
        seed.fork(&next, &sibling(4, "fn changed(x: Other) -> Other { x }"))
            .is_none()
    );
    methods.write().insert("Other".into(), Map::new());
    assert!(seed.fork(&next, &b).is_none());
    methods.write().remove(&Text::from("Other"));
    assert!(seed.fork(&next, &b).is_some());
    let mut changed = configure("app.second", &snapshot);
    changed.set_higher_kinded_protocols_enabled(!next.higher_kinded_protocols_enabled());
    assert!(seed.fork(&changed, &b).is_none());
    changed.set_higher_kinded_protocols_enabled(next.higher_kinded_protocols_enabled());
    changed.set_generic_associated_types_enabled(!next.generic_associated_types_enabled());
    assert!(seed.fork(&changed, &b).is_none());
    changed.set_generic_associated_types_enabled(next.generic_associated_types_enabled());
    changed.set_protocol_coherence_mode(CoherenceMode::Lenient);
    assert!(seed.fork(&changed, &b).is_none());
    first.set_protocol_coherence_mode(CoherenceMode::Lenient);
    assert!(SiblingPrelude::capture(&first, &a, &registered).is_none());
    registry.write().register_path_alias("prefix", "other");
    first.set_protocol_coherence_mode(CoherenceMode::Strict);
    assert!(SiblingPrelude::capture(&first, &a, &registered).is_none());
    assert!(seed.fork(&next, &b).is_none());
}
