use std::sync::Arc;
use verum_ast::FileId;
use verum_fast_parser::VerumParser;
use verum_modules::{ModuleId, ModuleInfo, ModulePath, ModuleRegistry};

fn module(id: u32, name: &str, source: &str) -> ModuleInfo {
    let file = FileId::new(id);
    ModuleInfo::new(
        ModuleId::new(id),
        ModulePath::from_str(name),
        VerumParser::new().parse_module_str(source, file).unwrap(),
        file,
        source.into(),
    )
}
fn registry() -> Arc<ModuleRegistry> {
    let mut registry = ModuleRegistry::new();
    registry.register(module(7, "dependency", "public fn value() -> Int { 1 }"));
    Arc::new(registry)
}

#[test]
fn observations_follow_exact_reads_and_failed_queries_across_clones() {
    let base = registry();
    let (observed, reads) = base.observe_reads();
    let clone = observed.clone();
    assert!(clone.get_by_path("dependency").is_some());
    assert!(clone.get_by_path("missing").is_none());
    let mut changed = base.deep_clone();
    changed.register(module(8, "unrelated", ""));
    assert!(reads.unchanged(&changed));
    changed.register(module(9, "missing", ""));
    assert!(!reads.unchanged(&changed));
    let mut body = ModuleRegistry::new();
    body.register(module(7, "dependency", "public fn value() -> Int { 2 }"));
    assert!(!reads.unchanged(&body));
    assert!(
        reads.unchanged(&observed),
        "comparing a tracked registry must not deadlock"
    );
}

#[test]
fn aliases_id_reads_and_catalog_queries_are_dependencies() {
    let mut base = registry().deep_clone();
    base.register_path_alias("public", "dependency");
    let base = Arc::new(base);
    let (observed, reads) = base.observe_reads();
    assert!(observed.get_by_path_aliased("public").is_some());
    assert!(observed.contains(ModuleId::new(7)));
    assert!(!observed.is_empty());
    assert!(reads.unchanged(&base));
    let mut changed = base.deep_clone();
    changed.register_path_alias("public", "absent");
    assert!(!reads.unchanged(&changed));
    let (catalog, catalog_reads) = base.observe_reads();
    assert_eq!(catalog.all_modules().count(), 1);
    let mut added = base.deep_clone();
    added.register(module(8, "new", ""));
    assert!(reads.unchanged(&added), "nonempty remains nonempty");
    assert!(!catalog_reads.unchanged(&added));
}

#[test]
fn speculative_registry_writes_cannot_produce_reusable_receipts() {
    let base = registry();
    let (observed, reads) = base.observe_reads();
    let mut clone = observed.deep_clone();
    clone.register(module(8, "local", ""));
    assert!(!reads.unchanged(&base));
    assert!(base.get_by_path("local").is_none());
}

#[test]
fn preserved_module_ids_cannot_collide_with_new_allocations() {
    let mut registry = ModuleRegistry::new();
    registry.reserve_id(ModuleId::new(80));
    assert_eq!(registry.allocate_id(), ModuleId::new(81));
    registry.register(module(100, "loaded", ""));
    assert_eq!(registry.allocate_id(), ModuleId::new(101));
}

#[test]
fn successful_rebase_releases_old_generation_but_failure_preserves_evidence() {
    let base = registry();
    let weak = Arc::downgrade(&base);
    let (observed, mut reads) = base.observe_reads();
    observed.get_by_path("dependency");
    let current = Arc::new(base.deep_clone());
    drop(observed);
    drop(base);
    assert!(weak.upgrade().is_some());
    assert!(!reads.rebase_if_unchanged(Arc::new(ModuleRegistry::new())));
    assert!(weak.upgrade().is_some());
    assert!(reads.rebase_if_unchanged(current));
    assert!(weak.upgrade().is_none());
}

#[test]
fn nested_snapshot_reads_belong_to_parent_and_freeze_at_completion() {
    let base = registry();
    let (outer, outer_reads) = base.observe_reads();
    let (inner, inner_reads) = outer.observe_snapshot();
    assert!(inner.get_by_path("dependency").is_some());
    assert!(inner.get_by_path_aliased("missing").is_none());
    let dependencies = inner_reads.finish();
    let mut added = base.deep_clone();
    added.register(module(8, "later", ""));
    assert!(inner.get_by_path("later").is_none());
    assert!(
        dependencies.unchanged(&added),
        "a read after completion extended the receipt"
    );
    assert!(
        !outer_reads.unchanged(&added),
        "the live outer analysis missed the late read"
    );
    added.register_path_alias("missing", "dependency");
    assert!(
        !dependencies.unchanged(&added),
        "a failed alias lookup belongs to the computation"
    );
}

#[test]
fn cached_reads_reach_independent_consumers_even_when_they_refuse_reuse() {
    let base = registry();
    let (checked, checked_reads) = base.observe_reads();
    assert!(checked.get_by_path("dependency").is_some());
    let dependencies = checked_reads.finish();
    let (cached, cached_reads) = base.observe_reads();
    dependencies.reuse_in(&cached).unwrap();
    let empty = Arc::new(ModuleRegistry::new());
    assert!(!cached_reads.unchanged(&empty));
    let (unavailable, unavailable_reads) = empty.observe_reads();
    let reason = dependencies.reuse_in(&unavailable).unwrap_err();
    assert!(reason.contains("`dependency`"), "{reason}");
    assert!(!unavailable_reads.unchanged(&base));
}

#[test]
fn whole_namespace_reads_have_broader_dependencies_than_one_alias_lookup() {
    let mut initial = registry().deep_clone();
    initial.set_cog_name("application");
    initial.register_path_alias("selected", "dependency");
    let initial = Arc::new(initial);
    let (narrow, narrow_reads) = initial.observe_reads();
    narrow.get_by_path_aliased("selected").unwrap();
    let (whole, whole_reads) = initial.observe_reads();
    assert_eq!(whole.path_aliases().len(), 1);
    let (identity, identity_reads) = initial.observe_reads();
    assert_eq!(identity.cog_name(), Some("application"));
    let mut next = initial.deep_clone();
    next.register_path_alias("unrelated", "missing");
    next.set_cog_name("other");
    assert!(narrow_reads.unchanged(&next));
    assert!(!whole_reads.unchanged(&next));
    assert!(!identity_reads.unchanged(&next));
}

#[test]
fn sealing_a_mutated_snapshot_never_upgrades_its_evidence() {
    let base = registry();
    let (mut snapshot, reads) = base.observe_snapshot();
    snapshot.register(module(8, "local", ""));
    let dependencies = reads.finish();
    assert!(!dependencies.unchanged(&base));
    assert!(!dependencies.unchanged(&snapshot));
    let (outer, receipt) = base.observe_reads();
    let reason = dependencies.reuse_in(&outer).unwrap_err();
    assert!(reason.contains("modified during registration"), "{reason}");
    assert!(!receipt.unchanged(&base));
}

#[test]
fn t5591_frozen_snapshot_elides_recorder_and_refuses_replaced_generation() {
    let mut frozen = registry().deep_clone();
    frozen.freeze();
    assert!(frozen.is_frozen());
    let (snapshot, reads) = frozen.observe_snapshot();
    assert!(
        !snapshot.has_observations(),
        "frozen snapshot observation must keep DeclaringTypeCache enabled"
    );
    let dependencies = reads.finish();
    assert!(dependencies.unchanged(&frozen));
    assert!(dependencies.reuse_in(&frozen).is_ok());

    // Mutating a clone unfreezes it and replaces the underlying generation,
    // which the frozen dependency check MUST reject.
    let mut mutated = frozen.clone();
    mutated.register(module(9, "added", ""));
    assert!(!mutated.is_frozen());
    assert!(!dependencies.unchanged(&mutated));
    let err = dependencies.check(&mutated).unwrap_err();
    assert!(err.contains("frozen"), "{err}");

    // Zero-clone registry import resolution matches map-based resolution on
    // direct, aliased, and glob mounts.
    let mut with_exports = ModuleRegistry::new();
    let mut dep = module(7, "dependency", "public fn value() -> Int { 1 }");
    dep.exports = verum_modules::exports::extract_exports_with_policy(
        &dep.ast,
        dep.id,
        &dep.path,
        verum_modules::exports::ExportVisibilityPolicy::WholeSurface,
    )
    .unwrap();
    with_exports.register(dep);
    let caller = with_exports.register(module(8, "consumer", ""));
    with_exports.freeze();
    let exports = with_exports
        .all_modules()
        .map(|(id, m)| (*id, m.exports.clone()))
        .collect();
    let paths = with_exports
        .all_modules()
        .map(|(id, m)| (*id, m.path.clone()))
        .collect();
    for src in [
        "mount dependency.value;\n",
        "mount dependency.value as v;\n",
        "mount dependency.*;\n",
    ] {
        let mut reg_resolver = verum_modules::ImportResolver::new();
        let mut map_resolver = verum_modules::ImportResolver::new();
        let parsed = VerumParser::new()
            .parse_module_str(src, FileId::new(99))
            .expect("parse mount");
        let verum_ast::ItemKind::Mount(mount) = &parsed.items[0].kind else {
            panic!("expected mount");
        };
        let via_maps = map_resolver.resolve_import(mount, caller, &exports, &paths).unwrap();
        let via_reg = reg_resolver
            .resolve_import_in_registry(mount, caller, &with_exports)
            .unwrap();
        assert_eq!(via_reg.items.len(), via_maps.items.len(), "source={src}");
        assert_eq!(via_reg.items[0].name, via_maps.items[0].name, "source={src}");
        assert_eq!(
            via_reg.items[0].original_name, via_maps.items[0].original_name,
            "source={src}"
        );
    }
}

#[test]
fn t5584_immutable_parent_overlay_isolates_writes_and_preserves_observations() {
    let mut base = ModuleRegistry::new();
    base.register(module(10, "core.base", "public fn base_fn() -> Int { 1 }"));
    base.register_path_alias("std.base", "core.base");

    let mut overlay = ModuleRegistry::with_immutable_parent(&base);
    assert!(overlay.has_immutable_parent());
    assert_eq!(overlay.len(), 1);
    assert_eq!(overlay.all_local_modules().count(), 0);
    assert!(overlay.get_by_path("core.base").is_some());
    assert!(overlay.get_by_path_aliased("std.base").is_some());

    // Local writes land only in the overlay without cloning or mutating parent.
    let local_id = overlay.allocate_id();
    assert!(local_id.as_u32() > 10);
    overlay.register(module(local_id.as_u32(), "app.main", "public fn main() {}"));
    assert_eq!(base.len(), 1);
    assert_eq!(overlay.len(), 2);
    assert_eq!(overlay.all_local_modules().count(), 1);
    assert_eq!(overlay.all_modules().count(), 2);

    // Observations against an overlay track both parent and local reads cleanly.
    let overlay_arc = Arc::new(overlay);
    let (observed, reads) = overlay_arc.observe_reads();
    assert!(observed.get_by_path("core.base").is_some());
    assert!(observed.get_by_path("app.main").is_some());
    assert!(observed.get_by_path("missing").is_none());

    let mut unrelated = overlay_arc.deep_clone();
    unrelated.register(module(local_id.as_u32() + 1, "app.other", ""));
    assert!(reads.unchanged(&unrelated));

    let mut changed_missing = unrelated.deep_clone();
    changed_missing.register(module(local_id.as_u32() + 2, "missing", ""));
    assert!(!reads.unchanged(&changed_missing));

    // Frozen snapshot on an overlay rejects dropping the parent layer.
    let mut frozen_overlay = overlay_arc.deep_clone();
    frozen_overlay.freeze();
    let (_, frozen_reads) = frozen_overlay.observe_snapshot();
    let deps = frozen_reads.finish();
    assert!(deps.unchanged(&frozen_overlay));
    let mut cleared = frozen_overlay.clone();
    cleared.clear();
    assert!(!deps.unchanged(&cleared));
}
