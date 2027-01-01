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
        "mount other.answer; public theorem law(x: Int): x == x { proof by reflexivity }",
        "@inline public theorem law(x: Int): x == x { proof by reflexivity }",
        "public type Local is (); mount core.prelude.*;",
    ] {
        assert!(!SiblingPrelude::eligible("app.one", &sibling(1, source)));
    }
    let module = sibling(1, "fn one() -> Int { 1 }");
    assert!(!SiblingPrelude::eligible("core.one", &module));
    assert!(!SiblingPrelude::eligible("std.one", &module));
    assert!(SiblingPrelude::eligible("app.one", &module));
    let proofs = sibling(
        2,
        "public type Mark is ();
         public const N: Int = 2;
         @verify(certified) public pure fn twice(x: Int) -> Int { x * N }
         @verify(certified) public theorem mark_refl(): Mark == Mark { proof by reflexivity }
         public lemma int_refl(x: Int): x == x { proof by reflexivity }",
    );
    assert!(SiblingPrelude::eligible("app.proofs", &proofs));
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
    let a = sibling(
        2,
        "fn first() -> Int { 1 }
         public type Marker is ();
         public const LOCAL: Int = 1;
         @verify(certified) public theorem marker_refl(): Marker == Marker { proof by reflexivity }",
    );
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
    // The same prefix also works between proof-bearing siblings. A private
    // function in the first file must remain unbound in the second one.
    let other = sibling(
        7,
        "public type Token is ();
         @verify(certified) public theorem token_refl(): Token == Token { proof by reflexivity }
         @verify(certified) public pure fn second() -> Int { first() }",
    );
    let mut other_checker = seed.fork(&next, &other).expect("same archive roots");
    assert_eq!(other_checker.current_module_path().as_str(), "app.second");
    let failure = other_checker.body_diagnostic(other.items.last().unwrap(), &[]);
    assert!(
        failure
            .iter()
            .chain(other_checker.diagnostic_sources().iter())
            .any(|error| {
                error.span().file_id == other.file_id
                    && matches!(error, verum_types::TypeError::UnboundVariable { name, .. }
                        if name.as_str() == "first")
            })
    );
    let different_roots = sibling(
        8,
        "public const N: Another = 2;
         public theorem law(x: Int): x == x { proof by reflexivity }",
    );
    assert!(SiblingPrelude::eligible("app.second", &different_roots));
    assert!(seed.fork(&next, &different_roots).is_none());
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

#[test]
fn fork_direct_matches_guards_and_preserves_cow_isolation() {
    let source = "public fn answer() -> Int { 42 }";
    let file = FileId::new(1);
    let ast = FastParser::new().parse_module_str(source, file).unwrap();
    let id = ModuleId::new(0);
    let path = ModulePath::from_str("core.prelude");
    let mut info = ModuleInfo::new(id, path.clone(), ast.clone(), file, source.into());
    info.exports = extract_exports_from_module(&ast, id, &path).unwrap();
    let mut base_registry = ModuleRegistry::new();
    base_registry.register(info);

    let snapshot = archive();
    let registry = Shared::new(parking_lot::RwLock::new(base_registry));
    let methods = Shared::new(parking_lot::RwLock::new(Map::new()));
    let target_cfg = verum_ast::cfg::TargetConfig::default();

    let a = sibling(2, "fn first() -> Int { answer() }");
    let b = sibling(3, "fn second() -> Int { answer() }");
    let c = sibling(4, "fn third() -> Int { answer() }");

    let mut first = TypeChecker::with_shared_methods(methods.clone());
    first.set_cfg_target(target_cfg.clone());
    first.set_module_registry(registry.clone());
    first.register_builtins();
    first.set_current_module_path("app.first");
    first.set_core_snapshot(&snapshot);
    let registered = registry.read().clone();
    first.register_stdlib_types_for_module(&a);
    let ItemKind::Mount(import) = &a.items[0].kind else {
        panic!("implicit prelude")
    };
    first
        .process_import(import, "app.first", &registered)
        .unwrap();
    let seed = SiblingPrelude::capture(&first, &a, &registered).expect("clean prelude capture");

    // Direct fork succeeds without building a throwaway TypeChecker.
    let mut fork_b = seed
        .fork_direct(
            "app.second",
            &b,
            &registry,
            None,
            &methods,
            &snapshot,
            &target_cfg,
            false,
            false,
            CoherenceMode::Strict,
        )
        .expect("fork_direct should hit on matching sibling");
    assert_eq!(fork_b.current_module_path().as_str(), "app.second");
    fork_b.check_item(&b.items[1]).unwrap();
    // Mutating COW type_defs / env inside fork_b must never leak into fork_c.
    fork_b
        .context_mut()
        .define_type(Text::from("PrivateToB"), Type::Int);
    assert!(fork_b.context_mut().lookup_type("PrivateToB").is_some());

    let mut fork_c = seed
        .fork_direct(
            "app.third",
            &c,
            &registry,
            None,
            &methods,
            &snapshot,
            &target_cfg,
            false,
            false,
            CoherenceMode::Strict,
        )
        .expect("fork_direct should hit on second sibling");
    assert!(
        fork_c.context_mut().lookup_type("PrivateToB").is_none(),
        "COW mutation in fork_b must not leak into fork_c"
    );
    fork_c.check_item(&c.items[1]).unwrap();

    // Negative controls: every guard rejects mismatches cleanly.
    assert!(
        seed.fork_direct(
            "other.second",
            &b,
            &registry,
            None,
            &methods,
            &snapshot,
            &target_cfg,
            false,
            false,
            CoherenceMode::Strict,
        )
        .is_none()
    );
    assert!(
        seed.fork_direct(
            "app.second",
            &b,
            &registry,
            None,
            &methods,
            &archive(),
            &target_cfg,
            false,
            false,
            CoherenceMode::Strict,
        )
        .is_none()
    );
    assert!(
        seed.fork_direct(
            "app.second",
            &b,
            &registry,
            None,
            &methods,
            &snapshot,
            &target_cfg,
            true,
            false,
            CoherenceMode::Strict,
        )
        .is_none()
    );
    assert!(
        seed.fork_direct(
            "app.second",
            &b,
            &registry,
            None,
            &methods,
            &snapshot,
            &target_cfg,
            false,
            false,
            CoherenceMode::Lenient,
        )
        .is_none()
    );
    methods.write().insert("Injected".into(), Map::new());
    assert!(
        seed.fork_direct(
            "app.second",
            &b,
            &registry,
            None,
            &methods,
            &snapshot,
            &target_cfg,
            false,
            false,
            CoherenceMode::Strict,
        )
        .is_none()
    );
    methods.write().remove(&Text::from("Injected"));
    registry.write().register_path_alias("prefix", "other");
    assert!(
        seed.fork_direct(
            "app.second",
            &b,
            &registry,
            None,
            &methods,
            &snapshot,
            &target_cfg,
            false,
            false,
            CoherenceMode::Strict,
        )
        .is_none()
    );
}
