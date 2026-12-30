//! T2114: indexed suffix lookup must preserve the old key filter under mutation.
#![cfg(feature = "codegen")]

use std::panic::{AssertUnwindSafe, catch_unwind};
use verum_common::List;
use verum_vbc::codegen::context::{CodegenContext, FunctionInfo, FunctionRegistry};
use verum_vbc::module::FunctionId;

fn info(id: u32, arity: usize) -> FunctionInfo {
    FunctionInfo {
        id: FunctionId(id),
        param_count: arity,
        ..Default::default()
    }
}

#[test]
fn indexed_constructor_search_tracks_owner_arity_and_ambiguous_aliases() {
    let mut ctx = CodegenContext::new();
    let variant = |id, arity, tag, parent: &str| FunctionInfo {
        variant_tag: Some(tag),
        parent_type_name: Some(parent.into()),
        ..info(id, arity)
    };
    ctx.functions.insert("first.Done".into(), variant(10, 1, 2, "First"));
    ctx.functions.insert("first.alias.Done".into(), variant(10, 1, 2, "First"));
    ctx.functions.insert("second.Done".into(), variant(11, 0, 3, "Second"));
    ctx.functions.insert("ns::Done".into(), variant(12, 0, 4, "Foreign"));
    ctx.functions.insert("ordinary.Done".into(), info(13, 1));
    assert_eq!(ctx.find_variant_parent_type("Done"), None);
    assert_eq!(ctx.find_variant_parent_type("First").as_deref(), Some("First"));
    assert_eq!(ctx.find_variant_parent_type_by_args("First", 1), None);
    assert_eq!(ctx.find_variant_parent_type_by_args("Done", 1).as_deref(), Some("First"));
    assert_eq!(ctx.find_variant_by_suffix_and_args("Done", 0), Some(3));
    ctx.functions.get_mut("second.Done").unwrap().param_count = 1;
    assert_eq!(ctx.find_variant_parent_type_by_args("Done", 1), None);
    assert_eq!(ctx.find_variant_by_suffix_and_args("Done", 1), None);
    assert!(ctx.find_variant_with_suffix(".Done", 1).is_none());
    for key in ["second.Done", "first.Done"] {
        ctx.functions.get_mut(key).unwrap().variant_payload_types = Some(vec!["Int".into()]);
    }
    assert_eq!(ctx.find_variant_with_suffix(".Done", 1).unwrap().id, FunctionId(10));
    ctx.functions.get_mut("first.Done").unwrap().variant_payload_types = None;
    assert_eq!(ctx.find_variant_with_suffix(".Done", 1).unwrap().id, FunctionId(11));
    ctx.functions.remove("second.Done");
    assert_eq!(ctx.find_variant_parent_type("Done").as_deref(), Some("First"));
}

fn assert_identity_updates(registry: &mut FunctionRegistry, ids: &[u32]) {
    for &id in ids {
        let before: List<_> = registry
            .iter()
            .map(|(name, info)| (name.clone(), info.id, info.param_count))
            .collect();
        let mut changed = 0;
        registry.update_by_id(FunctionId(id), |info| {
            assert_eq!(info.id, FunctionId(id));
            info.param_count += 1;
            changed += 1;
        });
        assert_eq!(
            changed,
            before
                .iter()
                .filter(|(_, actual, _)| actual.0 == id)
                .count()
        );
        for (name, actual, arity) in before {
            assert_eq!(
                registry[&name].param_count,
                arity + usize::from(actual.0 == id),
                "{name}"
            );
        }
        assert_index(registry);
    }
}

#[test]
fn identity_index_tracks_replacements_removals_and_point_mutations() {
    let mut registry: FunctionRegistry = [
        ("alpha.call".into(), info(7, 0)),
        ("alias".into(), info(7, 1)),
        ("beta.call".into(), info(9, 2)),
    ]
    .into_iter()
    .collect();
    let ids = [0, 7, 9, 11, 13];
    assert_identity_updates(&mut registry, &ids);
    registry.get_mut("alias").unwrap().id = FunctionId(11);
    registry.get_mut("alias").unwrap().id = FunctionId(13);
    assert_identity_updates(&mut registry, &ids);
    registry.get_mut("alpha.call").unwrap().id = FunctionId(11);
    registry.insert("alpha.call".into(), info(13, 8));
    registry.get_mut("beta.call").unwrap().id = FunctionId(11);
    registry.remove("beta.call");
    assert_identity_updates(&mut registry, &ids);
    registry
        .entry("alias".into())
        .and_modify(|info| info.id = FunctionId(9))
        .or_default();
    registry.entry("new".into()).or_insert(info(7, 3)).id = FunctionId(11);
    drop(registry.entry("never_inserted".into()));
    assert_identity_updates(&mut registry, &ids);
    let mut cloned = registry.clone();
    cloned.clear();
    cloned.insert("fresh".into(), info(7, 0));
    assert_identity_updates(&mut cloned, &ids);
    assert_identity_updates(&mut registry, &ids);
}

#[test]
fn identity_index_rebuilds_after_bulk_changes_and_updates_changed_ids() {
    let mut registry: FunctionRegistry = (0..64)
        .map(|index| (format!("module{index}.call"), info(index % 4, 0)))
        .collect();
    assert_identity_updates(&mut registry, &[0, 1, 2, 3, 4]);
    for info in registry.values_mut() {
        info.id = FunctionId(info.id.0 + 10);
    }
    assert_identity_updates(&mut registry, &[0, 1, 2, 3, 10, 11, 12, 13]);
    registry.retain(|name, info| {
        info.id = FunctionId(info.id.0 + 10);
        name.len() % 2 == 0
    });
    assert_identity_updates(&mut registry, &[10, 11, 12, 13, 20, 21, 22, 23]);
    registry.update_by_id(FunctionId(20), |info| info.id = FunctionId(23));
    assert_identity_updates(&mut registry, &[20, 21, 22, 23]);
}

#[test]
fn identity_index_repairs_partial_mutations_after_a_callback_panics() {
    let mut registry: FunctionRegistry = [("one".into(), info(1, 0)), ("two".into(), info(1, 0))]
        .into_iter()
        .collect();
    assert_identity_updates(&mut registry, &[1, 2]);
    assert!(
        catch_unwind(AssertUnwindSafe(|| {
            registry.update_by_id(FunctionId(1), |info| {
                info.id = FunctionId(2);
                panic!("test mutation");
            });
        }))
        .is_err()
    );
    assert_identity_updates(&mut registry, &[1, 2]);
    assert!(
        catch_unwind(AssertUnwindSafe(|| {
            registry
                .entry("broken".into())
                .or_insert_with(|| panic!("test factory"));
        }))
        .is_err()
    );
    assert_identity_updates(&mut registry, &[1, 2]);
}

fn assert_forms(registry: &FunctionRegistry, dotted: &str, colon: &str) {
    // This is the exact pre-index predicate, deliberately independent of the
    // index's data structure and tokenization of qualified names.
    let dotted_suffix = format!(".{dotted}");
    let colon_suffix = format!("::{colon}");
    let mut expected: List<_> = registry
        .keys()
        .filter(|key| key.ends_with(&dotted_suffix) || key.ends_with(&colon_suffix))
        .cloned()
        .collect();
    expected.sort();
    expected.dedup();
    let actual = registry.qualified_suffix_candidates_with_forms(dotted, colon);
    assert_eq!(
        actual.as_slice(),
        expected.as_slice(),
        "forms {dotted:?}, {colon:?}"
    );
}

fn assert_max(registry: &FunctionRegistry) {
    let expected = registry
        .values()
        .map(|value| value.id.0)
        .filter(|&id| id < u32::MAX / 4)
        .max();
    assert_eq!(registry.max_non_sentinel_id(), expected);
}

fn assert_prepared_max(registry: &mut FunctionRegistry, expected: Option<u32>) {
    assert_max(registry);
    registry.prepare_shared_base();
    assert!(registry.is_prepared_shared_base());
    assert_eq!(registry.max_non_sentinel_id(), expected);
    assert_max(registry);
}

#[test]
fn registry_max_tracks_the_last_alias_and_sentinel_transitions() {
    let cutoff = u32::MAX / 4;
    let mut registry = FunctionRegistry::new();
    registry.insert("first".into(), info(1, 0));
    assert_prepared_max(&mut registry, Some(1));
    registry.get_mut("first").unwrap().id = FunctionId(42);
    assert_prepared_max(&mut registry, Some(42));

    registry.insert("alias".into(), info(42, 0));
    registry.insert("first".into(), info(0, 0));
    assert_max(&registry);
    registry.remove("alias");
    assert_eq!(registry.max_non_sentinel_id(), Some(0));
    registry.insert("first".into(), info(cutoff, 0));
    registry.insert("sentinel".into(), info(u32::MAX, 0));
    assert_prepared_max(&mut registry, None);

    registry.entry("added".into()).or_insert(info(3, 0)).id = FunctionId(cutoff - 1);
    assert_prepared_max(&mut registry, Some(cutoff - 1));
    registry.update_by_id(FunctionId(cutoff - 1), |v| v.id = FunctionId(cutoff));
    assert_max(&registry);
    registry.update_by_id(FunctionId(cutoff), |v| v.id = FunctionId(99));
    assert_prepared_max(&mut registry, Some(99));
    registry.clear();
    assert_prepared_max(&mut registry, None);
}

#[test]
fn registry_max_uses_only_visible_aliases_before_and_after_flattening() {
    let mut base: FunctionRegistry = [
        ("high".into(), info(99, 0)),
        ("alias".into(), info(99, 0)),
        ("middle".into(), info(40, 0)),
        ("low".into(), info(7, 0)),
    ]
    .into_iter()
    .collect();
    base.prepare_shared_base();
    let shared = std::sync::Arc::new(base);
    let mut local = FunctionRegistry::with_base(shared.clone());
    assert_max(&local);
    local.insert("new".into(), info(3, 0));
    assert_max(&local);
    local.remove("alias");
    assert_max(&local);
    local.get_mut("high").unwrap().id = FunctionId(5);
    assert_eq!(local.max_non_sentinel_id(), Some(40));
    local
        .entry("middle".into())
        .and_modify(|v| v.id = FunctionId(u32::MAX));
    assert_max(&local);
    local.entry("alias".into()).or_insert(info(120, 0));
    assert_max(&local);
    local.remove("alias");
    assert_prepared_max(&mut local, Some(7));
    assert_eq!(shared.max_non_sentinel_id(), Some(99));
}

#[test]
fn registry_max_recovers_from_partial_point_and_bulk_mutations() {
    let mut registry = FunctionRegistry::new();
    registry.insert("f".into(), info(2, 0));
    assert_prepared_max(&mut registry, Some(2));
    assert!(
        catch_unwind(AssertUnwindSafe(|| {
            registry.update_by_id(FunctionId(2), |v| {
                v.id = FunctionId(51);
                panic!("after updating id");
            });
        }))
        .is_err()
    );
    assert_prepared_max(&mut registry, Some(51));

    assert!(
        catch_unwind(AssertUnwindSafe(|| {
            registry.entry("f".into()).and_modify(|v| {
                v.id = FunctionId(1);
                panic!("after updating entry");
            });
        }))
        .is_err()
    );
    assert_prepared_max(&mut registry, Some(1));

    registry.values_mut().next().unwrap().id = FunctionId(88);
    assert_max(&registry);
    registry.insert("temporary".into(), info(3, 0));
    assert_prepared_max(&mut registry, Some(88));
    registry.retain(|name, _| name == "temporary");
    assert_prepared_max(&mut registry, Some(3));

    assert!(
        catch_unwind(AssertUnwindSafe(|| {
            registry.retain(|_, v| {
                v.id = FunctionId(u32::MAX);
                panic!("after updating retained entry");
            });
        }))
        .is_err()
    );
    assert_prepared_max(&mut registry, None);
}

fn assert_index(registry: &FunctionRegistry) {
    assert_max(registry);
    // Include absent and removed-key suffixes so phantom index entries cannot
    // hide merely because the corresponding map key has disappeared.
    for suffix in [
        "",
        "f",
        "f#2",
        "f#3",
        "beta.f",
        "beta::f",
        "δ",
        "β.δ",
        ".",
        "::",
        ".f",
        ":f",
        "missing",
        "only_bare",
        "entry.f",
    ] {
        assert_forms(registry, suffix, suffix);
        let candidates = registry.qualified_suffix_candidates(suffix);
        assert_eq!(
            candidates,
            registry.qualified_suffix_candidates_with_forms(suffix, suffix)
        );
    }
    // Every separator position contributes a query, including overlapping
    // colon separators and UTF-8 prefixes.
    for key in registry.keys() {
        for (index, character) in key.char_indices() {
            if character == '.' {
                let suffix = &key[index + 1..];
                assert_forms(registry, suffix, suffix);
            }
            if key[index..].starts_with("::") {
                let suffix = &key[index + 2..];
                assert_forms(registry, suffix, suffix);
            }
        }
    }
}

#[test]
fn suffix_candidates_preserve_literal_separator_and_overload_semantics() {
    let mut registry = FunctionRegistry::new();
    assert_index(&registry);
    for (index, name) in [
        "only_bare",
        "f",
        "alpha.f",
        "alpha::f",
        "alpha.beta.f",
        "alpha::beta::f",
        "alpha.beta::f",
        "alpha::beta.f",
        ".f",
        "::f",
        "alpha..f",
        "alpha:::f",
        "alpha.f#2",
        "alpha::f#2",
        "alpha.beta.f#3",
        "модуль.δ",
        "東京::β.δ",
        "::δ",
        ".",
        "::",
        "alpha.",
        "alpha::",
        "alpha..",
        "alpha::::",
        "notaf",
        "",
    ]
    .into_iter()
    .enumerate()
    {
        registry.insert(name.into(), info(index as u32, index % 4));
        assert_index(&registry);
    }
    assert!(registry.qualified_suffix_candidates("only_bare").is_empty());
    assert!(
        !registry
            .qualified_suffix_candidates("f")
            .iter()
            .any(|key| key.contains('#'))
    );
    let names: List<_> = registry.keys().cloned().collect();
    for name in names {
        registry.remove(name.as_str()).unwrap();
        assert_index(&registry);
    }
}

#[test]
fn distinct_separator_forms_do_not_admit_extra_mixed_spellings() {
    let registry: FunctionRegistry = [
        "module.part.call",
        "module::part::call",
        "module.part::call",
        "module::part.call",
        "root.module.part.call",
        "root::module::part::call",
        "root.module::part::call",
        "root::module.part.call",
        "root.module.part::call",
        "root::module::part.call",
    ]
    .into_iter()
    .enumerate()
    .map(|(id, name)| (name.into(), info(id as u32, 0)))
    .collect();
    assert_index(&registry);
    for (dotted, colon) in [
        ("module.part.call", "module::part::call"),
        ("part.call", "part::call"),
        ("part::call", "part.call"),
        ("", "part::call"),
    ] {
        assert_forms(&registry, dotted, colon);
    }
    let candidates =
        registry.qualified_suffix_candidates_with_forms("module.part.call", "module::part::call");
    assert_eq!(
        candidates,
        ["root.module.part.call", "root::module::part::call"]
    );
}

#[test]
fn entry_mutations_and_equal_size_replacements_keep_names_current() {
    let mut registry = FunctionRegistry::default();
    registry.insert("primary.f".into(), info(1, 1));
    assert_index(&registry);
    registry.insert("primary.f".into(), info(2, 2));
    assert_index(&registry);
    assert_eq!(registry.get("primary.f").unwrap().id, FunctionId(2));
    assert!(registry.remove("missing.f").is_none());
    assert_index(&registry);

    assert_eq!(registry.entry("unused.f".into()).key(), "unused.f");
    assert_index(&registry);
    assert!(!registry.contains_key("unused.f"));
    drop(registry.entry("primary.f".into()));
    assert_index(&registry);
    registry
        .entry("primary.f".into())
        .or_insert_with(|| panic!("occupied entry factory ran"));
    assert_index(&registry);
    registry.entry("inserted.f".into()).or_insert(info(3, 3));
    assert_index(&registry);
    registry
        .entry("factory.f".into())
        .or_insert_with(|| info(4, 4));
    assert_index(&registry);
    registry
        .entry("keyed.entry.f".into())
        .or_insert_with_key(|key| {
            assert_eq!(key, "keyed.entry.f");
            info(5, 5)
        });
    assert_index(&registry);
    registry.entry("default.f".into()).or_default().param_count = 6;
    assert_index(&registry);
    registry
        .entry("primary.f".into())
        .and_modify(|value| value.param_count = 9)
        .or_insert(info(99, 99));
    assert_eq!(registry.get("primary.f").unwrap().param_count, 9);
    assert_index(&registry);
    registry
        .entry("vacant.entry.f".into())
        .and_modify(|_| panic!("vacant modify ran"))
        .or_insert(info(6, 6));
    assert_index(&registry);

    registry.clear();
    assert_index(&registry);
    for name in ["left.f", "center.f", "right.f"] {
        registry.insert(name.into(), info(1, 1));
        assert_index(&registry);
    }
    for (old, new) in [
        ("left.f", "north.f"),
        ("center.f", "middle.f"),
        ("right.f", "south.f"),
    ] {
        let size = registry.len();
        let value = registry.remove(old).unwrap();
        assert_index(&registry);
        registry.insert(new.into(), value);
        assert_eq!(registry.len(), size);
        assert_index(&registry);
    }
    registry.clear();
    assert_index(&registry);
    registry.clear();
    assert_index(&registry);
}

#[test]
fn collection_construction_clone_retain_and_extend_preserve_index() {
    let map: std::collections::HashMap<_, _> = [
        ("keep.f".to_owned(), info(1, 1)),
        ("drop.f".to_owned(), info(2, 2)),
    ]
    .into_iter()
    .collect();
    let mut registry = FunctionRegistry::from(map);
    assert_index(&registry);
    let clone = registry.clone();
    assert_index(&clone);
    registry.retain(|key, value| {
        value.param_count += 1;
        !key.starts_with("drop")
    });
    assert_index(&registry);
    assert_index(&clone);
    assert!(clone.contains_key("drop.f"));
    assert_eq!(registry.get("keep.f").unwrap().param_count, 2);
    assert_eq!(clone.get("keep.f").unwrap().param_count, 1);
    registry.extend([
        ("keep.f".into(), info(3, 3)),
        ("added::f".into(), info(4, 4)),
    ]);
    assert_index(&registry);
    let from_iter: FunctionRegistry = [
        ("same.f".into(), info(5, 5)),
        ("same.f".into(), info(6, 6)),
        ("other::f".into(), info(7, 7)),
    ]
    .into_iter()
    .collect();
    assert_index(&from_iter);
    assert_eq!(from_iter.get("same.f").unwrap().id, FunctionId(6));
    assert_eq!(from_iter.len(), 2);
    assert_eq!(from_iter.to_map()["same.f"].id, FunctionId(6));
    let mut count = 0;
    for (name, value) in &from_iter {
        assert_eq!(from_iter.get(name).unwrap().id, value.id);
        count += 1;
    }
    assert_eq!(count, from_iter.len());
}

#[test]
fn arity_lookup_reads_live_values_after_every_mutable_access_path() {
    let mut context = CodegenContext::new();
    for (name, value) in [
        ("scope.f", info(10, 1)),
        ("scope.f#2", info(20, 2)),
        ("scope.f#3", info(30, 3)),
    ] {
        context.functions.insert(name.into(), value);
        assert_index(&context.functions);
    }
    assert_eq!(
        context.lookup_function_with_arity("scope.f", 2).unwrap().id,
        FunctionId(20)
    );
    let original_candidates = context.functions.qualified_suffix_candidates("f");
    {
        let value = context.functions.get_mut("scope.f").unwrap();
        value.id = FunctionId(11);
        value.param_count = 2;
        value.return_type_name = Some("Changed".into());
    }
    assert_index(&context.functions);
    let selected = context.lookup_function_with_arity("scope.f", 2).unwrap();
    assert_eq!(selected.id, FunctionId(11));
    assert_eq!(selected.return_type_name.as_deref(), Some("Changed"));
    for value in context.functions.values_mut() {
        if value.id == FunctionId(11) {
            value.id = FunctionId(12);
            value.param_count = 3;
        }
    }
    assert_index(&context.functions);
    assert_eq!(
        context.lookup_function_with_arity("scope.f", 2).unwrap().id,
        FunctionId(20)
    );
    assert_eq!(
        context.lookup_function_with_arity("scope.f", 3).unwrap().id,
        FunctionId(12)
    );
    {
        let value = context.functions.entry("scope.f".into()).or_default();
        value.id = FunctionId(13);
        value.param_count = 2;
    }
    assert_index(&context.functions);
    assert_eq!(
        context.lookup_function_with_arity("scope.f", 2).unwrap().id,
        FunctionId(13)
    );
    context
        .functions
        .entry("scope.f".into())
        .and_modify(|value| value.param_count = 1)
        .or_default();
    assert_index(&context.functions);
    assert_eq!(
        context.lookup_function_with_arity("scope.f", 2).unwrap().id,
        FunctionId(20)
    );
    assert_eq!(
        context.functions.qualified_suffix_candidates("f"),
        original_candidates
    );
}

#[test]
fn panicking_entry_factories_do_not_leave_phantom_names() {
    let mut registry = FunctionRegistry::new();
    registry.insert("present.f".into(), info(1, 1));
    assert_index(&registry);
    assert!(
        catch_unwind(AssertUnwindSafe(|| {
            registry
                .entry("panic.f".into())
                .or_insert_with(|| panic!("factory failed"));
        }))
        .is_err()
    );
    assert!(!registry.contains_key("panic.f"));
    assert_index(&registry);
    assert!(
        catch_unwind(AssertUnwindSafe(|| {
            registry
                .entry("panic.keyed.f".into())
                .or_insert_with_key(|_| panic!("keyed factory failed"));
        }))
        .is_err()
    );
    assert!(!registry.contains_key("panic.keyed.f"));
    assert_index(&registry);
    assert!(
        catch_unwind(AssertUnwindSafe(|| {
            registry
                .entry("present.f".into())
                .and_modify(|value| {
                    value.param_count = 8;
                    panic!("value mutation failed");
                })
                .or_default();
        }))
        .is_err()
    );
    assert_eq!(registry.get("present.f").unwrap().param_count, 8);
    assert_index(&registry);
    registry.entry("panic.f".into()).or_insert(info(2, 2));
    assert_index(&registry);
}

#[test]
fn lookup_by_id_uses_the_resolved_name_only_while_it_matches() {
    let mut ctx = CodegenContext::new();
    let original = FunctionId(71);
    ctx.functions.insert("first".into(), info(original.0, 1));
    assert_eq!(ctx.lookup_function_by_id(original).unwrap().param_count, 1);
    ctx.lookup_function("first").unwrap();
    ctx.functions.insert("alias".into(), info(original.0, 1));
    ctx.functions.insert("first".into(), info(72, 3));
    assert_eq!(ctx.lookup_function_by_id(original).unwrap().id, original);
    ctx.functions.remove("alias");
    assert!(ctx.lookup_function_by_id(original).is_none());
    assert_eq!(
        ctx.lookup_function_by_id(FunctionId(72))
            .unwrap()
            .param_count,
        3
    );
}

#[test]
fn imported_aliases_remain_independent_after_reset_and_local_overrides() {
    let mut source = CodegenContext::new();
    for (path, id) in [("a.read", 10), ("a::read", 10), ("b.read", 20), ("b.write", 21)] {
        source.functions.insert(path.into(), info(id, 1));
    }
    let snapshot = source.export_functions();
    assert!(snapshot.capacity() <= 2 * snapshot.len());
    let mut local = CodegenContext::new();
    local.import_functions(&snapshot);
    assert_eq!(local.functions.qualified_suffix_candidates("read"), ["a.read", "a::read", "b.read"]);
    assert_identity_updates(&mut local.functions, &[10, 20, 21]);
    local.functions.get_mut("a.read").unwrap().id = FunctionId(33);
    local.functions.remove("b.read");
    assert_eq!(local.functions.qualified_suffix_candidates("read"), ["a.read", "a::read"]);
    local.import_functions(&snapshot);
    assert_eq!(local.functions["a.read"].id, FunctionId(33));
    assert_eq!(local.functions["b.read"].id, FunctionId(20));
    assert_identity_updates(&mut local.functions, &[10, 20, 21, 33]);
    local.reset();
    local.import_functions(&snapshot);
    assert_eq!(local.functions["a.read"].id, FunctionId(10));
    assert_eq!(local.functions["a::read"].param_count, 1);
    assert_identity_updates(&mut local.functions, &[10, 20, 21, 33]);
    assert!(snapshot.values().all(|info| info.param_count == 1));
}

#[test]
fn a_sparse_import_does_not_retain_unused_capacity() {
    let mut snapshot = CodegenContext::new().export_functions();
    snapshot.reserve(2048);
    snapshot.insert("a.δ".into(), info(13, 1));
    let mut local = CodegenContext::new();
    local.import_functions(&snapshot);
    // A fresh context has no shared base. Its export clones the local
    // table, so it must not carry the oversized allocation from the input.
    assert_eq!(local.functions.local_iter().len(), 1);
    assert!(local.export_functions().capacity() < snapshot.capacity());
    assert_eq!(local.functions.qualified_suffix_candidates("δ"), ["a.δ"]);
    assert_identity_updates(&mut local.functions, &[13]);
}
