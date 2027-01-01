//! Lazy writes must never alter another analysis's module generation or receipt.
use std::sync::Arc;
use verum_ast::FileId;
use verum_common::Text;
use verum_fast_parser::VerumParser;
use verum_modules::{
    ExportKind, ModuleId, ModuleInfo, ModulePath, ModuleRegistry, extract_exports_from_module,
    resolve_glob_reexports, resolve_specific_reexport_kinds,
};

fn module(id: u32, owner: &str, source: &str) -> ModuleInfo {
    let file = FileId::new(id);
    let id = ModuleId::new(id);
    let ast = VerumParser::new().parse_module_str(source, file).unwrap();
    let path = ModulePath::from_str(owner);
    let exports = extract_exports_from_module(&ast, id, &path).unwrap();
    let mut info = ModuleInfo::new(id, path, ast, file, source.into());
    info.exports = exports;
    info
}

#[test]
fn prepared_reads_require_the_same_generation_and_recorder() {
    let mut source = ModuleRegistry::new();
    let snapshot = source.clone();
    let (tracked, _) = source.observe_snapshot();
    let (other_reader, _) = source.observe_snapshot();
    assert!(source.shares_read_context(&snapshot));
    assert!(tracked.shares_read_context(&tracked.clone()));
    assert!(!source.shares_read_context(&tracked));
    assert!(!tracked.shares_read_context(&other_reader));
    source.register(module(1, "app.input", "public fn value() -> Int {1}"));
    assert!(!source.shares_read_context(&snapshot));
}

#[test]
fn aliases_namespaces_exports_and_clear_stay_in_the_mutating_branch() {
    let mut base = ModuleRegistry::new();
    base.set_cog_name("app");
    let id = base.register(module(7, "app.unit", "public fn first() -> Int { 1 }"));
    let old = base.get(id).unwrap();
    let sibling = base.clone();
    let mut branch = sibling.clone();
    let additions = module(8, "other.extra", "public fn second() -> Int { 2 }");
    branch.register(additions.clone());
    assert_eq!(branch.add_exports_to_module(id, &additions.exports), 1);
    branch.register_path_alias("short", "app.unit");
    branch.set_cog_name("other");
    branch.register_external_cog("app");
    assert_eq!(
        branch.get_by_path_aliased("short").unwrap().exports.len(),
        2
    );
    for unchanged in [&base, &sibling] {
        assert_eq!(unchanged.cog_name(), Some("app"));
        assert_eq!(unchanged.get_by_path("unit").unwrap().exports.len(), 1);
        assert!(unchanged.get_by_path_aliased("short").is_none());
        assert!(unchanged.get_by_path("other.extra").is_none());
    }
    assert_eq!(old.exports.len(), 1);
    branch.clear();
    assert!(branch.is_empty());
    assert_eq!(
        branch.path_aliases().get(&Text::from("short")).unwrap(),
        "app.unit"
    );
    assert_eq!(base.len(), 1);
    base.register(module(9, "app.later", ""));
    assert!(sibling.get_by_path("later").is_none());
}

#[test]
fn completing_a_placeholder_preserves_the_other_snapshot_and_shared_allocator() {
    let mut base = ModuleRegistry::new();
    let id = base.register(module(3, "pending", ""));
    let mut branch = base.clone();
    assert_eq!(
        branch.register(module(40, "pending", "public fn answer() -> Int { 42 }")),
        id
    );
    assert!(base.get(id).unwrap().exports.is_empty());
    assert_eq!(branch.get(id).unwrap().exports.len(), 1);
    assert_eq!(base.allocate_id(), ModuleId::new(41));
    let detached = branch.deep_clone();
    assert_eq!(detached.allocate_id(), ModuleId::new(4));
    assert_eq!(branch.allocate_id(), ModuleId::new(42));
}

#[test]
fn reexport_resolution_invalidates_speculative_receipts_without_changing_the_base() {
    let mut base = ModuleRegistry::new();
    let provider = base.register(module(1, "provider", "public fn answer() -> Int { 42 }"));
    let facade = base.register(module(2, "facade", "public mount provider.{answer};"));
    let base = Arc::new(base);
    let name = Text::from("answer");
    let before = base.get(facade).unwrap();
    assert_eq!(before.exports.get(&name).unwrap().kind, ExportKind::Type);
    let (mut observed, receipt) = base.observe_reads();
    assert_eq!(resolve_specific_reexport_kinds(&mut observed).unwrap(), 1);
    let after = observed.get(facade).unwrap();
    assert_eq!(after.exports.get(&name).unwrap().kind, ExportKind::Function);
    assert_eq!(after.exports.get(&name).unwrap().source_module, provider);
    assert_eq!(base.get(facade).unwrap().exports, before.exports);
    assert!(
        !receipt.unchanged(&base),
        "a speculative export write cannot certify an unmodified analysis"
    );
}

#[test]
fn repeated_named_resolution_keeps_the_resolved_module_and_invalidates_observations() {
    let mut registry = ModuleRegistry::new();
    let provider = registry.register(module(
        1,
        "provider",
        "public fn answer() -> Int { 42 } public type Token is ();",
    ));
    let facade = registry.register(module(
        2,
        "facade",
        "public mount provider.{answer, Token};",
    ));
    let old = registry.clone();
    let before = old.get(facade).unwrap();
    assert_eq!(resolve_specific_reexport_kinds(&mut registry).unwrap(), 2);
    let resolved = registry.get(facade).unwrap();
    for (name, kind) in [
        ("answer", ExportKind::Function),
        ("Token", ExportKind::Type),
    ] {
        let key = Text::from(name);
        let unresolved = before.exports.get(&key).unwrap();
        assert_eq!(unresolved.kind, ExportKind::Type);
        assert_eq!(unresolved.source_module, facade);
        let item = resolved.exports.get(&key).unwrap();
        assert_eq!((item.kind, item.source_module), (kind, provider));
    }

    let (mut repeated, receipt) = registry.observe_snapshot();
    let generation = repeated.generation().1;
    assert_eq!(resolve_specific_reexport_kinds(&mut repeated).unwrap(), 0);
    let retained = repeated.get(facade).unwrap();
    assert!(std::ptr::eq(&*retained, &*resolved));
    assert_eq!(repeated.generation().1, generation + 2);
    assert!(!receipt.unchanged(&registry));
}

#[test]
fn reexports_read_the_local_shadow_without_replaying_parent_mounts() {
    let mut base = ModuleRegistry::new();
    let provider = base.register(module(1, "provider", "public fn answer() -> Int { 42 }"));
    let pending = base.register(module(2, "facade", ""));
    // This unresolved parent glob would leak into the overlay if the pass
    // started treating parent modules as local targets.
    let untouched = base.register(module(3, "sibling", "public mount provider.*;"));
    base.freeze();
    let generation = base.generation();

    let mut local = ModuleRegistry::with_immutable_parent(&base);
    let facade = local.register(module(2, "facade", "public mount provider.{answer};"));
    assert_eq!(facade, pending);
    let consumer = local.register(module(4, "consumer", "public mount facade.*;"));
    assert_eq!(resolve_specific_reexport_kinds(&mut local).unwrap(), 1);
    assert_eq!(resolve_glob_reexports(&mut local).unwrap(), 1);
    let imported = local.get(consumer).unwrap();
    let answer = imported.exports.get(&Text::from("answer")).unwrap();
    assert_eq!(answer.kind, ExportKind::Function);
    assert_eq!(answer.source_module, provider);
    assert!(local.get(untouched).unwrap().exports.is_empty());
    assert_eq!(local.all_local_modules().count(), 2);
    assert!(base.get(pending).unwrap().exports.is_empty());
    assert_eq!(base.generation(), generation);
}

#[test]
fn empty_alias_supplier_tracks_the_lookup_without_adding_a_direct_owner() {
    let mut registry = ModuleRegistry::new();
    registry.register(module(1, "provider", ""));
    registry.register(module(2, "consumer", "public mount short.*;"));
    registry.register_path_alias("short", "provider");

    let (mut observed, receipt) = registry.observe_snapshot();
    assert_eq!(resolve_glob_reexports(&mut observed).unwrap(), 0);
    let dependencies = receipt.finish();
    assert_eq!(observed.generation(), registry.generation());
    assert!(dependencies.unchanged(&registry));
    assert!(dependencies.observed_module_paths(&registry).is_empty());

    let mut redirected = registry.clone();
    redirected.register_path_alias("short", "consumer");
    assert!(!dependencies.unchanged(&redirected));
    let mut expanded = registry.clone();
    expanded.register(module(3, "unrelated", ""));
    assert!(!dependencies.unchanged(&expanded));

    // The named pass only scans the local catalog here. Without a parent
    // its read dependency must match that of a whole-catalog traversal.
    let (mut named, receipt) = registry.observe_snapshot();
    assert_eq!(resolve_specific_reexport_kinds(&mut named).unwrap(), 0);
    assert!(receipt.unchanged(&registry));
    assert!(!receipt.unchanged(&expanded));
}

#[test]
fn glob_aliases_follow_the_local_supplier_and_repeated_writes_invalidate_receipts() {
    let mut base = ModuleRegistry::new();
    let provider = base.register(module(1, "provider", "public fn answer() -> Int { 1 }"));
    base.register(module(2, "other", "public fn answer() -> Int { 2 }"));
    let relay = base.register(module(3, "relay", ""));
    base.register_path_alias("relay", "other");
    base.register_path_alias("short", "other");
    base.freeze();

    let mut registry = ModuleRegistry::with_immutable_parent(&base);
    assert_eq!(
        registry.register(module(9, "relay", "public mount provider.*;")),
        relay
    );
    registry.register_path_alias("short", "relay");
    let direct = registry.register(module(10, "direct", "public mount relay.*;"));
    let aliased = registry.register(module(11, "aliased", "public mount short.*;"));
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 3);
    for id in [relay, direct, aliased] {
        let scope = registry.get(id).unwrap();
        let answer = scope.exports.get(&Text::from("answer")).unwrap();
        assert_eq!(answer.source_module, provider);
    }
    assert!(base.get(relay).unwrap().exports.is_empty());

    // Each nonempty edge attempts a write, even at the fixed point.
    let (mut observed, receipt) = registry.observe_snapshot();
    assert_eq!(resolve_glob_reexports(&mut observed).unwrap(), 0);
    assert_eq!(observed.generation().1, registry.generation().1 + 3);
    let dependencies = receipt.finish();
    let (caller, outer) = registry.observe_snapshot();
    assert!(dependencies.reuse_in(&caller).is_err());
    assert!(!outer.unchanged(&registry));
}

#[test]
fn conflicting_inline_lift_still_enables_globs_on_a_promoted_parent() {
    let mut base = ModuleRegistry::new();
    let provider = base.register(module(1, "provider", "public fn answer() -> Int { 1 }"));
    let extras = base.register(module(2, "extras", "public fn other() -> Int { 2 }"));
    let facade = base.register(module(3, "facade",
        "public fn answer() -> Int { 3 } public module surface { public mount provider.*; } public mount extras.*;"));
    base.freeze();
    let mut registry = ModuleRegistry::with_immutable_parent(&base);
    let child = registry.register(module(4, "facade.surface", "public mount provider.*;"));
    let source = base.get(provider).unwrap();
    assert_eq!(registry.add_exports_to_module(child, &source.exports), 1);

    // No name changes during the first wave. The attempt to lift answer
    // still promotes facade, making its previously dormant glob eligible.
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 1);
    let scope = registry.get(facade).unwrap();
    for (name, expected) in [("answer", facade), ("other", extras)] {
        let item = scope.exports.get(&Text::from(name)).unwrap();
        assert_eq!(item.source_module, expected);
    }
    assert!(!base.get(facade).unwrap().exports.contains("other"));
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 0);
}

#[test]
fn stable_globs_share_the_full_module_until_a_binding_changes() {
    let mut registry = ModuleRegistry::new();
    let provider = registry.register(module(1, "provider", "public fn answer() -> Int { 1 }"));
    let other = registry.register(module(2, "other", "public fn answer() -> Int { 2 }"));
    let target = registry.register(module(
        3,
        "facade",
        "public mount provider.*; public mount other.*; public fn local_item() -> Int { 3 }",
    ));
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 1);
    let old = registry.get(target).unwrap();
    let names = old.exports.public_export_names();
    let name = Text::from("answer");
    assert_eq!(old.exports.get(&name).unwrap().source_module, provider);

    // Explicit declarations must still diagnose the conflict ignored by a glob.
    let mut explicit = old.exports.clone();
    let competing = registry.get(other).unwrap();
    let candidate = competing.exports.get(&name).unwrap();
    let error = explicit.add_export(candidate.clone()).unwrap_err();
    assert!(error.to_string().contains("conflicting export"));
    assert_eq!(explicit, old.exports);

    let (mut branch, receipt) = registry.observe_snapshot();
    assert_eq!(resolve_glob_reexports(&mut branch).unwrap(), 0);
    let stable = branch.get(target).unwrap();
    assert!(std::ptr::eq(&*old, &*stable));
    assert_eq!(branch.generation().1, registry.generation().1 + 2);
    assert!(!receipt.unchanged(&registry));

    let addition = module(4, "extra", "public fn more() -> Int { 4 }");
    assert_eq!(branch.add_exports_to_module(target, &addition.exports), 1);
    let changed = branch.get(target).unwrap();
    assert!(!std::ptr::eq(&*old, &*changed));
    assert!(!old.exports.contains("more"));
    assert!(changed.exports.contains("more"));
    assert_eq!(changed.exports.public_export_names().len(), names.len() + 1);
}

#[test]
fn inherited_duplicate_promotes_the_same_handle_but_shadowing_detaches_it() {
    let mut base = ModuleRegistry::new();
    let target = base.register(module(1, "facade", "public module answer {}"));
    base.freeze();
    let original = base.get(target).unwrap();
    let mut branch = ModuleRegistry::with_immutable_parent(&base);
    assert_eq!(branch.add_exports_to_module(target, &original.exports), 0);
    assert_eq!(branch.all_local_modules().count(), 1);
    let promoted = branch.get_by_path("facade").unwrap();
    assert!(std::ptr::eq(&*original, &*promoted));

    // The insertion count stays zero for a replacement, but its owner changes.
    let provider = module(2, "provider", "public fn answer() -> Int { 2 }");
    assert_eq!(branch.add_exports_to_module(target, &provider.exports), 0);
    let changed = branch.get(target).unwrap();
    assert!(!std::ptr::eq(&*original, &*changed));
    let name = Text::from("answer");
    assert_eq!(
        original.exports.get(&name).unwrap().kind,
        ExportKind::Module
    );
    let answer = changed.exports.get(&name).unwrap();
    assert_eq!(
        (answer.kind, answer.source_module),
        (ExportKind::Function, provider.id)
    );
}

#[test]
fn empty_inline_surface_is_read_only_and_a_real_duplicate_is_a_write() {
    let mut base = ModuleRegistry::new();
    let facade = base.register(module(
        1,
        "facade",
        "public module surface { public fn own() -> Int { 1 } }",
    ));
    base.freeze();
    let mut registry = ModuleRegistry::with_immutable_parent(&base);
    let child = registry.register(module(2, "facade.surface", "public fn own() -> Int { 1 }"));
    let (mut observed, receipt) = registry.observe_snapshot();
    assert_eq!(resolve_glob_reexports(&mut observed).unwrap(), 0);
    assert_eq!(observed.generation(), registry.generation());
    assert_eq!(observed.all_local_modules().count(), 1);
    assert!(receipt.unchanged(&registry));

    let source = module(
        3,
        "provider",
        "public(cog) type Local is (); public module nested {}",
    );
    assert_eq!(registry.add_exports_to_module(child, &source.exports), 2);
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 1);
    let parent = registry.get(facade).unwrap();
    let name = Text::from("Local");
    assert_eq!(parent.exports.get(&name), source.exports.get(&name));
    assert!(
        !parent
            .exports
            .public_exports()
            .any(|item| item.name == "Local")
    );
    assert!(!parent.exports.contains("nested"));
    assert!(!parent.exports.contains("own"));

    let (mut repeated, receipt) = registry.observe_snapshot();
    assert_eq!(resolve_glob_reexports(&mut repeated).unwrap(), 0);
    assert_eq!(repeated.generation().1, registry.generation().1 + 1);
    assert!(!receipt.unchanged(&registry));
    assert!(std::ptr::eq(&*parent, &*repeated.get(facade).unwrap()));
}

#[test]
fn glob_and_inline_notifications_visit_each_consumer_once_per_wave() {
    let mut registry = ModuleRegistry::new();
    registry.register(module(1, "first", "public fn one() -> Int { 1 }"));
    registry.register(module(2, "second", "public fn two() -> Int { 2 }"));
    registry.register(module(
        3,
        "facade",
        "public mount first.*; public module surface { public mount second.*; }",
    ));
    registry.register(module(4, "facade.surface", "public mount second.*;"));
    let a = registry.register(module(5, "consumer_a", "public mount facade.*;"));
    let b = registry.register(module(6, "consumer_b", "public mount facade.*;"));
    let generation = registry.generation().1;
    // Four initial globs, one lift, then both consumers once despite
    // receiving two notifications about the same facade.
    assert_eq!(resolve_glob_reexports(&mut registry).unwrap(), 9);
    assert_eq!(registry.generation().1, generation + 7);
    for target in [a, b] {
        let scope = registry.get(target).unwrap();
        for name in ["surface", "one", "two"] {
            assert!(scope.exports.contains(name));
        }
    }
}

#[test]
fn conflicting_speculative_exports_preserve_snapshots_and_invalidate_the_receipt() {
    let mut base = ModuleRegistry::new();
    let id = base.register(module(1, "provider", "public fn answer() -> Int { 42 }"));
    let base = Arc::new(base);
    let (mut observed, receipt) = base.observe_reads();
    let conflicting = module(2, "other", "public fn answer() -> Int { 0 }");
    let before = base.get(id).unwrap();
    assert_eq!(observed.add_exports_to_module(id, &conflicting.exports), 0);
    assert_eq!(observed.get(id).unwrap().exports, before.exports);
    assert_eq!(base.get(id).unwrap().exports, before.exports);
    assert!(!receipt.unchanged(&base));
}

#[test]
fn simultaneous_forks_keep_independent_catalogues() {
    let mut base = ModuleRegistry::new();
    base.register(module(1, "shared", "public fn answer() -> Int { 42 }"));
    std::thread::scope(|scope| {
        for index in 0..4 {
            let mut branch = base.clone();
            scope.spawn(move || {
                let owner = format!("worker{index}");
                branch.register(module(10 + index, &owner, ""));
                branch.register_path_alias("local", owner);
                assert_eq!(branch.len(), 2);
                assert_eq!(
                    branch.get_by_path_aliased("local").unwrap().id,
                    ModuleId::new(10 + index)
                );
            });
        }
    });
    assert_eq!(base.len(), 1);
    assert!(base.get_by_path_aliased("local").is_none());
    for index in 0..4 {
        assert!(base.get_by_path(&format!("worker{index}")).is_none());
    }
}
