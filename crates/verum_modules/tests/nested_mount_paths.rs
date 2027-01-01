//! Grouped mounts retain complete paths in both imports and re-export tables.
use verum_ast::{FileId, ItemKind};
use verum_common::{Map, Text};
use verum_fast_parser::VerumParser;
use verum_modules::{
    ExportKind, ImportResolver, ModuleId, ModuleInfo, ModulePath, ModuleRegistry,
    extract_exports_from_module, resolve_glob_reexports, resolve_specific_reexport_kinds,
};

fn register(registry: &mut ModuleRegistry, owner: &str, source: &str) -> ModuleId {
    let id = registry.allocate_id();
    let file = FileId::new(id.as_u32());
    let ast = VerumParser::new().parse_module_str(source, file).unwrap();
    let path = ModulePath::from_str(owner);
    let exports = extract_exports_from_module(&ast, id, &path).unwrap();
    let mut info = ModuleInfo::new(id, path, ast, file, source.into());
    info.exports = exports;
    registry.register(info)
}

fn import(
    registry: &ModuleRegistry,
    owner: ModuleId,
) -> verum_modules::ModuleResult<verum_modules::ResolvedImport> {
    let info = registry.get(owner).unwrap();
    let ItemKind::Mount(mount) = &info.ast.items[0].kind else {
        panic!("mount fixture")
    };
    let exports: Map<_, _> = registry
        .all_modules()
        .map(|(id, m)| (*id, m.exports.clone()))
        .collect();
    let paths: Map<_, _> = registry
        .all_modules()
        .map(|(id, m)| (*id, m.path.clone()))
        .collect();
    ImportResolver::new().resolve_import(mount, owner, &exports, &paths)
}

#[test]
fn glob_shadow_reaches_a_three_hop_consumer_and_stabilizes_on_a_cycle() {
    let mut registry = ModuleRegistry::new();
    let provider = register(
        &mut registry,
        "provider",
        "public fn answer() -> Int { 42 }",
    );
    let portal = register(
        &mut registry,
        "portal",
        "public module answer {} public mount provider.*; public mount facade.*;",
    );
    let bridge = register(
        &mut registry,
        "bridge",
        "public module answer {} public mount portal.*;",
    );
    let facade = register(
        &mut registry,
        "facade",
        "public module answer {} public mount bridge.*;",
    );
    let consumer = register(&mut registry, "consumer", "mount facade.{answer};");
    let before = registry.clone();

    // All three keys are present before the first pass. Only a change of
    // binding can carry the function through the entire cycle.
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 0);
    let name = Text::from("answer");
    for target in [portal, bridge, facade] {
        let old = before.get(target).unwrap();
        assert_eq!(old.exports.get(&name).unwrap().kind, ExportKind::Module);
        let current = registry.get(target).unwrap();
        let item = current.exports.get(&name).unwrap();
        assert_eq!(
            (item.kind, item.source_module),
            (ExportKind::Function, provider)
        );
    }
    let imported = import(&registry, consumer).unwrap();
    assert_eq!(imported.items.len(), 1);
    assert_eq!(imported.items[0].kind, ExportKind::Function);
    assert_eq!(imported.items[0].source_module, facade);

    // Four nonempty glob edges, each attempted once. A duplicate must
    // never schedule another wave around the cycle.
    let generation = registry.generation().1;
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 0);
    assert_eq!(registry.generation().1, generation + 4);
}

#[test]
fn inline_shadow_alone_triggers_another_glob_pass() {
    let mut registry = ModuleRegistry::new();
    let provider = register(
        &mut registry,
        "provider",
        "public fn answer() -> Int { 42 }",
    );
    register(&mut registry, "facade.surface", "public mount provider.*;");
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 1);
    register(
        &mut registry,
        "facade",
        "public module answer {} public module surface { public mount provider.*; }",
    );
    let consumer = register(
        &mut registry,
        "consumer",
        "public module answer {} public module surface {} public mount facade.*;",
    );
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 0);
    let info = registry.get(consumer).unwrap();
    let item = info.exports.get(&Text::from("answer")).unwrap();
    assert_eq!(
        (item.kind, item.source_module),
        (ExportKind::Function, provider)
    );
}

#[test]
fn long_glob_cycle_wakes_only_consumers_of_changed_sources() {
    let mut registry = ModuleRegistry::new();
    let provider = register(
        &mut registry,
        "provider",
        "public fn answer() -> Int { 42 }",
    );
    register(
        &mut registry,
        "step0",
        "public mount provider.*; public mount step39.*;",
    );
    for i in 1..40 {
        register(
            &mut registry,
            &format!("step{i}"),
            &format!("public mount step{}.*;", i - 1),
        );
    }
    register(&mut registry, "independent", "public mount provider.*;");
    let consumer = register(&mut registry, "consumer", "mount step39.{answer};");

    // 40 links, one independent edge and one duplicate closing the cycle.
    // The independent source does not change during the entire traversal.
    let generation = registry.generation().1;
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 41);
    assert_eq!(registry.generation().1, generation + 42);
    let end = registry.get_by_path("step39").unwrap();
    let answer = end.exports.get(&Text::from("answer")).unwrap();
    assert_eq!(
        (answer.kind, answer.source_module),
        (ExportKind::Function, provider)
    );
    let imported = import(&registry, consumer).unwrap();
    assert_eq!(imported.items.len(), 1);
    assert_eq!(imported.items[0].kind, ExportKind::Function);
    assert_eq!(imported.items[0].source_module, end.id);

    let generation = registry.generation().1;
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 0);
    assert_eq!(registry.generation().1, generation + 42);
}

#[test]
fn competing_globs_preserve_wave_then_declaration_priority() {
    let mut registry = ModuleRegistry::new();
    let alpha = register(&mut registry, "alpha", "public fn answer() -> Int { 1 }");
    let beta = register(&mut registry, "beta", "public fn answer() -> Int { 2 }");
    register(&mut registry, "alpha_path", "public mount alpha.*;");
    register(&mut registry, "beta_path", "public mount beta.*;");
    let prefers_alpha = register(
        &mut registry,
        "prefers_alpha",
        "public mount alpha_path.*; public mount beta_path.*;",
    );
    let prefers_beta = register(
        &mut registry,
        "prefers_beta",
        "public mount beta_path.*; public mount alpha_path.*;",
    );
    let ready_first = register(
        &mut registry,
        "ready_first",
        "public mount alpha_path.*; public mount beta.*;",
    );

    // Both paths become nonempty in one wave. Their wake order must not
    // dictate the winner, nor can a later path displace a direct import.
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 5);
    for (target, expected) in [
        (prefers_alpha, alpha),
        (prefers_beta, beta),
        (ready_first, beta),
    ] {
        let scope = registry.get(target).unwrap();
        let item = scope.exports.get(&Text::from("answer")).unwrap();
        assert_eq!(item.source_module, expected);
    }
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 0);
}

#[test]
fn inline_promotion_enables_the_inherited_parents_own_globs() {
    let mut base = ModuleRegistry::new();
    let provider = register(&mut base, "provider", "public fn answer() -> Int { 1 }");
    let extras = register(&mut base, "extras", "public fn other() -> Int { 2 }");
    let facade = register(
        &mut base,
        "facade",
        "public module surface { public mount provider.*; } public mount extras.*;",
    );
    base.freeze();
    let mut registry = ModuleRegistry::with_immutable_parent(&base);
    register(&mut registry, "facade.surface", "public mount provider.*;");

    // The child gains answer, then lifts it to facade. Only now is
    // facade a local target for extras, with no change to the frozen base.
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 3);
    let original = base.get(facade).unwrap();
    let current = registry.get(facade).unwrap();
    for (name, expected) in [("answer", provider), ("other", extras)] {
        assert!(!original.exports.contains(name));
        let item = current.exports.get(&Text::from(name)).unwrap();
        assert_eq!(item.source_module, expected);
    }
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 0);
}

#[test]
fn complete_nested_paths_agree_for_imports_and_exports() {
    for (prefix, root) in [
        ("packages", "packages"),
        (".packages", "workspace.consumer.packages"),
        ("super.packages", "workspace.packages"),
        ("cog.packages", "cog.packages"),
    ] {
        for body in [
            "{one.answer as First, two.other}",
            "{one.{answer as First}, two.other}",
            "{one.answer as First, two.*}",
            "{one.{answer as First}, two.{nested.*}}",
        ] {
            let mut registry = ModuleRegistry::new();
            let first = register(
                &mut registry,
                &format!("{root}.one"),
                "public fn answer() -> Int { 1 }",
            );
            let second_owner = if body.contains("nested") {
                format!("{root}.two.nested")
            } else {
                format!("{root}.two")
            };
            let second = register(
                &mut registry,
                &second_owner,
                "public fn other() -> Int { 2 }",
            );
            // A plausible parent homonym must never replace a complete leaf.
            register(
                &mut registry,
                root,
                "public fn answer() -> Bool { false } public fn other() -> Bool { false }",
            );
            let source = format!("public mount {prefix}.{body};");
            let consumer = register(&mut registry, "workspace.consumer", &source);
            let imported =
                import(&registry, consumer).unwrap_or_else(|error| panic!("{source}: {error}"));
            assert_eq!(imported.items.len(), 2, "{source}");
            assert_eq!(imported.items[0].name.as_str(), "First", "{source}");
            assert_eq!(imported.items[0].source_module, first, "{source}");
            assert_eq!(imported.items[1].name.as_str(), "other", "{source}");
            assert_eq!(imported.items[1].source_module, second, "{source}");
            resolve_glob_reexports(&mut registry).unwrap();
            resolve_specific_reexport_kinds(&mut registry).unwrap();
            let info = registry.get(consumer).unwrap();
            for (name, expected) in [("First", first), ("other", second)] {
                let item = info
                    .exports
                    .get(&Text::from(name))
                    .unwrap_or_else(|| panic!("{source}: {name}"));
                assert_eq!(item.kind, ExportKind::Function, "{source}: {name}");
                assert_eq!(item.source_module, expected, "{source}: {name}");
            }
            assert_eq!(
                info.exports
                    .get(&Text::from("First"))
                    .unwrap()
                    .original_name
                    .as_deref(),
                Some("answer")
            );
            assert!(!info.exports.contains("one"), "{source}");
            assert!(!info.exports.contains("two"), "{source}");
        }
    }
}

#[test]
fn missing_and_private_nested_leaves_cannot_borrow_parent_or_child_homonyms() {
    for provider in [None, Some("fn answer() -> Int { 0 }")] {
        let mut registry = ModuleRegistry::new();
        register(&mut registry, "packages", "public fn answer() -> Int { 1 }");
        register(
            &mut registry,
            "workspace.consumer.packages.owned",
            "public fn answer() -> Int { 2 }",
        );
        if let Some(source) = provider {
            register(&mut registry, "packages.owned", source);
        }
        let consumer = register(
            &mut registry,
            "workspace.consumer",
            "public mount packages.{owned.answer as Alias};",
        );
        assert!(import(&registry, consumer).is_err());
        resolve_specific_reexport_kinds(&mut registry).unwrap();
        let info = registry.get(consumer).unwrap();
        let item = info.exports.get(&Text::from("Alias")).unwrap();
        assert_eq!(item.source_module, consumer);
        assert_ne!(item.kind, ExportKind::Function);
        assert_eq!(item.original_name.as_deref(), Some("answer"));
    }
}

#[test]
fn choosing_named_or_glob_leaves_preserves_complete_paths_aliases_and_spans() {
    use verum_ast::mount_paths::{MountPathKind, mount_paths};
    for prefix in ["packages", ".packages", "super.packages", "cog.packages"] {
        let source = format!(
            "mount {prefix}.{{p.{{thing as Chosen, other, self as space}}, q.{{r.{{other, thing}}, surface.*}}}};"
        );
        let ast = VerumParser::new()
            .parse_module_str(&source, FileId::new(1))
            .unwrap();
        let ItemKind::Mount(mount) = &ast.items[0].kind else {
            panic!("expected grouped mount")
        };
        for (spelling, count) in [
            ("Chosen", 2),
            ("thing", 2),
            ("other", 3),
            ("space", 2),
            ("absent", 1),
        ] {
            let include =
                |path: &verum_ast::Path, kind: MountPathKind, alias: Option<&verum_ast::Ident>| {
                    kind == MountPathKind::Glob
                        || alias
                            .or_else(|| match path.segments.last() {
                                Some(verum_ast::ty::PathSegment::Name(id)) => Some(id),
                                _ => None,
                            })
                            .is_some_and(|id| id.name == spelling)
                };
            let expected: verum_common::List<_> = mount_paths(&mount.tree)
                .filter(|leaf| include(&leaf.path, leaf.kind, leaf.alias))
                .map(|leaf| (leaf.path, leaf.kind, leaf.alias, leaf.span))
                .collect();
            let chosen: verum_common::List<_> = mount_paths(&mount.tree)
                .filter_leaves(include)
                .map(|leaf| (leaf.path, leaf.kind, leaf.alias, leaf.span))
                .collect();
            assert_eq!(expected.len(), count, "{source}: {spelling}");
            assert_eq!(chosen, expected, "{source}: {spelling}");
        }
    }
}
