//! Exercise mutations of list-backed SQLite state through its public APIs.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn replacing_a_collation_replaces_its_comparator_in_the_same_entry() {
    let client = r#"
        fn lower(a: &Text, b: &Text) -> Ordering { Ordering.Less }
        fn higher(a: &Text, b: &Text) -> Ordering { Ordering.Greater }
        fn check_registry() -> Int {
            let mut registry = collation_registry_new();
            assert(registry.len() == 3 && registry.find(&"BINARY"));
            assert(registry.user_fn_for(&"NOCASE").is_none());
            assert(registry.user_fn_for(&"UNREGISTERED").is_none());
            registry.register_user("LOCAL", lower);
            let first = registry.user_fn_for(&"LOCAL").unwrap();
            assert(first(&"a", &"b") is Ordering.Less);
            registry.register_user("LOCAL", higher);
            let second = registry.user_fn_for(&"LOCAL").unwrap();
            assert(second(&"a", &"b") is Ordering.Greater);
            registry.register(Collation { name: "LOCAL", kind: Binary });
            assert(registry.len() == 4 && registry.find(&"LOCAL"));
            assert(registry.user_fn_for(&"LOCAL").is_none());
            73
        }
    "#;
    let unit = "database/sqlite/native/l2_record/collation.vr";
    let module = source::module_with_rosters(unit, client, &["sqlite_collation_registry.symbols"]);
    source::check_both_images(module, "core.database.sqlite.native.l2_record.collation.check_registry", 73);
}

#[test]
fn pager_bitmap_preserves_adjacent_bits_and_counts_changes() {
    let client = include_str!(
        "../../../vcs/specs/L2-standard/database/sqlite/bitvec_test_api/bitvec_smoke.vr"
    );
    let client = format!("{client}\nfn check_bitmap() -> Int {{ main(); 73 }}");
    let dependencies = [
        ("collections/mod.vr", "mount:List"),
        ("collections/list.vr", "List<T>.from_elem List<T>.fill"),
        ("base/primitives.vr", "Clone@Byte.clone"),
        ("database/sqlite/native/bitvec_test_api/bitvec.vr", "*"),
        ("database/sqlite/native/bitvec_test_api/harness.vr", "*"),
    ];
    let module = source::module_with_units("mod.vr", &client, &dependencies);
    source::check_both_images(module, "core.check_bitmap", 73);
}

#[test]
fn zero_blob_rebind_clear_and_connection_limits_reach_the_parameter_storage() {
    let client = include_str!(
        "../../../vcs/specs/L2-standard/database/sqlite/bind_zeroblob/zeroblob_smoke.vr"
    );
    let client = format!("{client}\nfn check_bindings() -> Int {{ main(); 73 }}");
    let dependencies = [
        ("collections/mod.vr", "mount:List"),
        ("database/sqlite/native/bind_zeroblob/engine.vr", "*"),
        ("database/sqlite/native/bind_zeroblob/spec.vr", "*"),
        ("database/sqlite/native/limits_api/budget.vr", "*"),
        ("database/sqlite/native/limits_api/category.vr", "*"),
    ];
    let module = source::module_with_units("mod.vr", &client, &dependencies);
    source::check_both_images(module, "core.check_bindings", 73);
}

#[test]
fn drivers_update_the_original_parameter_connection_and_transaction_slots() {
    let dependencies = [
        ("collections/mod.vr", "mount:List"),
        ("database/sqlite/native/bind_clear_api/engine.vr", "*"),
        ("database/sqlite/native/context_api/auxdata.vr", "*"),
        ("database/sqlite/native/mutex_assertions/engine.vr", "*"),
        (
            "database/sqlite/native/mutex_assertions/mode.vr",
            "BuildMode always_true_in_release",
        ),
        ("database/sqlite/native/txn/engine.vr", "*"),
        (
            "database/sqlite/native/txn/state.vr",
            "TxnState state_numeric SQLITE_TXN_NONE SQLITE_TXN_READ SQLITE_TXN_WRITE",
        ),
        ("database/sqlite/native/txn/autocommit.vr", "*"),
        ("database/sqlite/native/vtab_in/registry.vr", "*"),
        ("database/sqlite/native/vtab_in/mode.vr", "RequestMode"),
        (
            "text/text.vr",
            "Text Text.from Clone@Text.clone Text.eq PartialEq@Text.eq Text.as_bytes Text.len",
        ),
        (
            "intrinsics/runtime/text.vr",
            "text_copy text_eq text_as_bytes text_byte_len",
        ),
    ];
    let client =
        include_str!("../../../vcs/specs/L2-standard/database/sqlite/collection_slot_updates.vr");
    let module = source::module_with_units("mod.vr", client, &dependencies);
    source::check_both_images(module, "core.verify_slot_updates", 73);
}
