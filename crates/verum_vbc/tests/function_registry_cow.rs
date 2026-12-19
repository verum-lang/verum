//! Tests for copy-on-write `FunctionRegistry` base sharing, prefix/suffix
//! queries, identity/const/variant indexes, and exact equivalence with flat maps.
#![cfg(feature = "codegen")]

use std::sync::Arc;
use verum_vbc::codegen::{FunctionInfo, FunctionRegistry};
use verum_vbc::module::FunctionId;

fn make_info(id: u32) -> FunctionInfo {
    FunctionInfo {
        id: FunctionId(id),
        param_count: 1,
        param_names: vec!["x".to_string()],
        ..FunctionInfo::default()
    }
}

fn make_const(id: u32) -> FunctionInfo {
    FunctionInfo {
        id: FunctionId(id),
        is_const: true,
        ..FunctionInfo::default()
    }
}

fn make_variant(id: u32, parent: &str, tag: u32) -> FunctionInfo {
    FunctionInfo {
        id: FunctionId(id),
        variant_tag: Some(tag),
        parent_type_name: Some(parent.to_string()),
        ..FunctionInfo::default()
    }
}

#[test]
fn cow_overlay_matches_flat_registry_across_mutations_and_queries() {
    let mut base = FunctionRegistry::new();
    base.insert("core.base.alpha".into(), make_info(10));
    base.insert("alpha".into(), make_info(10));
    base.insert("core.base.beta".into(), make_info(20));
    base.insert("core.net.connect".into(), make_info(30));
    base.insert("core.math.PI".into(), make_const(40));
    base.insert("Color.Red".into(), make_variant(50, "Color", 0));
    base.insert("Color.Blue".into(), make_variant(51, "Color", 1));
    base.insert("core.stub.pending".into(), make_info(u32::MAX - 5));
    base.prepare_shared_base();

    assert_eq!(base.max_non_sentinel_id(), Some(51));
    assert_eq!(base.len(), 8);

    let shared = Arc::new(base);
    let mut overlay = FunctionRegistry::with_base(Arc::clone(&shared));
    assert_eq!(overlay.len(), 8);
    assert!(!overlay.is_empty());

    // Prefix queries merge local + base in sorted order without duplicates.
    overlay.insert("core.base.aaa".into(), make_info(60));
    overlay.insert("core.base.beta".into(), make_info(21)); // shadow base
    overlay.insert("core.base.zzz".into(), make_info(61));
    assert_eq!(overlay.len(), 10);

    let prefixed: Vec<&str> = overlay
        .names_starting_with("core.base.")
        .map(String::as_str)
        .collect();
    assert_eq!(
        prefixed,
        vec![
            "core.base.aaa",
            "core.base.alpha",
            "core.base.beta",
            "core.base.zzz",
        ]
    );
    assert!(overlay.has_prefix("core.net."));
    assert!(!overlay.has_prefix("core.missing."));

    // Remove a base key and ensure prefix/get/len/identity queries hide it.
    let removed = overlay.remove("core.net.connect").expect("base key removed");
    assert_eq!(removed.id, FunctionId(30));
    assert_eq!(overlay.len(), 9);
    assert!(!overlay.contains_key("core.net.connect"));
    assert!(!overlay.has_prefix("core.net."));
    assert!(overlay.lookup_by_id(FunctionId(30)).is_none());

    // Re-insert a previously removed base key.
    assert!(overlay.insert("core.net.connect".into(), make_info(31)).is_none());
    assert_eq!(overlay.len(), 10);
    assert_eq!(overlay.get("core.net.connect").unwrap().id, FunctionId(31));
    assert!(overlay.has_prefix("core.net."));

    // Suffix query sees both base and local shadowed entries.
    assert_eq!(
        overlay.qualified_suffix_candidates("beta"),
        vec!["core.base.beta".to_string()]
    );
    assert_eq!(overlay.get("core.base.beta").unwrap().id, FunctionId(21));

    // update_by_id touches base aliases via COW without disturbing `shared`.
    overlay.update_by_id(FunctionId(10), |info| {
        info.param_count = 3;
    });
    assert_eq!(overlay.get("core.base.alpha").unwrap().param_count, 3);
    assert_eq!(overlay.get("alpha").unwrap().param_count, 3);
    assert_eq!(shared.get("core.base.alpha").unwrap().param_count, 1);

    // entries_for_id returns both aliases without duplicates.
    let mut alias_names: Vec<&str> = overlay
        .entries_for_id(FunctionId(10))
        .into_iter()
        .map(|(k, _)| k.as_str())
        .collect();
    alias_names.sort();
    assert_eq!(alias_names, vec!["alpha", "core.base.alpha"]);

    // Const index combines local and base consts.
    overlay.insert("core.math.E".into(), make_const(41));
    let mut const_names: Vec<&str> = overlay
        .const_entries()
        .into_iter()
        .map(|(k, _)| k.as_str())
        .collect();
    const_names.sort();
    assert_eq!(const_names, vec!["core.math.E", "core.math.PI"]);

    // Variant parent index supports O(1) presence and removal across base + local.
    assert!(overlay.has_variants_for_parent("Color"));
    assert!(!overlay.has_variants_for_parent("Shape"));
    assert_eq!(overlay.remove_variants_for_parent("Color"), 2);
    assert!(!overlay.has_variants_for_parent("Color"));
    assert_eq!(overlay.len(), 9);
    assert!(shared.has_variants_for_parent("Color"));

    // insert_if_absent does NOT COW-clone an unmodified base key.
    assert!(!overlay.insert_if_absent("core.math.PI".into(), || make_const(999)));
    assert!(overlay.local_iter().all(|(k, _)| k != "core.math.PI"));

    // Base remains completely untouched and valid.
    assert_eq!(shared.len(), 8);
    assert_eq!(shared.get("core.base.beta").unwrap().id, FunctionId(20));
}
