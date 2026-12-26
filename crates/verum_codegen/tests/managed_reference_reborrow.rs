//! A managed reborrow preserves the selected storage across native call frames.
#![cfg(target_os = "macos")]
#[path = "support/source_image.rs"]
mod source_image;
#[path = "../../verum_vbc/tests/support/wire_version.rs"]
mod wire_version;

#[test]
fn exchanging_projected_values_preserves_the_field_cells_and_their_neighbors() {
    source_image::run(r#"
        type Parcel is { marker: Int };
        type Slots is { guard: Int, left: Parcel, right: Parcel };
        fn main() -> Int {
            let mut slots = Slots { guard: 43, left: Parcel { marker: 19 }, right: Parcel { marker: 31 } };
            let old: Parcel = @intrinsic("replace", &mut slots.left, Parcel { marker: 23 });
            if old.marker != 19 || slots.left.marker != 23 || slots.right.marker != 31 { return 1; }
            @intrinsic("swap", &mut slots.left, &mut slots.right);
            if slots.guard != 43 || slots.left.marker != 31 || slots.right.marker != 23 { return 2; }
            let previous: Int = @intrinsic("replace", &mut slots.guard, 73);
            if previous != 43 { return 3; }
            slots.guard
        }
    "#);
}

#[test]
fn a_borrowed_literal_reaches_native_code_with_its_declared_elements() {
    source_image::run(r#"
        fn last(arcs: &[UInt32]) -> UInt32 { arcs[arcs.len() - 1] }
        fn update(bytes: &mut [Byte]) -> Int {
            bytes[1] = 73_u8;
            if bytes[0] != 201_u8 { return 0; }
            bytes[1] as Int
        }
        fn main() -> Int {
            if last(&[1, 3, 101, 4294967295]) != 4294967295_u32 { return 0; }
            update(&mut [201, 42])
        }
    "#);
}

#[test]
fn scalar_reborrow_updates_the_original_field_after_return() {
    source_image::run(r#"
        type Pair is { padding: Int, value: Int };
        fn reborrow(value: &mut Int) -> &mut Int { &mut *value }
        fn main() -> Int {
            let mut pair = Pair { padding: 11, value: 7 };
            let target = reborrow(&mut pair.value);
            *target = 73;
            if pair.padding != 11 { return 0; }
            pair.value
        }
    "#);
}

#[test]
fn record_reborrow_preserves_nested_storage_across_calls() {
    source_image::run(r#"
        type Inner is { value: Int }; type Outer is { inner: Inner };
        fn reborrow(value: &mut Inner) -> &mut Inner { &mut *value }
        fn field(value: &mut Inner) -> &mut Int { &mut value.value }
        fn main() -> Int {
            let mut outer = Outer { inner: Inner { value: 7 } };
            let target = field(reborrow(&mut outer.inner));
            *target = 73;
            outer.inner.value
        }
    "#);
}

#[test]
fn shared_reborrow_keeps_the_original_value() {
    source_image::run(r#"
        fn reborrow(value: &Int) -> &Int { &*value }
        fn main() -> Int { let value = 73; *reborrow(&value) }
    "#);
}

#[test]
fn shared_indexed_records_survive_a_sibling_borrow_at_a_call() {
    source_image::run(r#"
        type Item is { amount: Int };
        fn sum(left: &Item, right: &Item) -> Int { left.amount + right.amount }
        fn main() -> Int {
            let items: List<Item> = [Item { amount: 8 }, Item { amount: 11 }];
            if sum(&items[0], &items[1]) == 19 { 73 } else { 0 }
        }
    "#);
}

#[test]
fn raw_reference_to_a_mutable_local_supports_field_access_and_whole_value_replacement() {
    let wire = source_image::module(r#"
        type Pair is { first: Int, second: Int };
        fn main() -> Int {
            let mut pair = Pair { first: 3, second: 5 };
            let pointer = &mut pair as &unsafe mut Pair;
            unsafe {
                if (*pointer).first != 3 || (*pointer).second != 5 { return 0; }
                (*pointer).first = 42;
            }
            if pair.first != 42 || pair.second != 5 { return 0; }
            unsafe { *pointer = Pair { first: 42, second: 31 }; }
            let shared = &pair as &unsafe Pair;
            unsafe { (*shared).first + (*shared).second }
        }
    "#);
    let entry = wire.find_function_by_name("main").unwrap();
    let mut vm = verum_vbc::interpreter::Interpreter::new(wire.clone().into());
    assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    source_image::run_module(wire, |_| {});
}

#[test]
fn fixed_width_stores_check_the_address_grant_after_the_result_register() {
    for operation in ["store_byte", "store_i32", "store_i64"] {
        for (borrow, allowed) in [("&checked", false), ("&checked mut", true)] {
            let source = format!(r#"
                fn main() -> Int {{
                    let mut original = 11;
                    let reader = {borrow} original;
                    let address = reader as &unsafe mut Int;
                    unsafe {{ @intrinsic("{operation}", address, 73); }}
                    original
                }}
            "#);
            let module = source_image::module(&source);
            let child = source_image::execute_module(module, |_| {});
            let diagnostic = verum_common::Text::from_utf8_lossy(&child.stderr);
            if allowed {
                assert_eq!(child.status.code(), Some(73), "{operation}: {diagnostic}");
            } else {
                assert!(!child.status.success());
                assert!(diagnostic.contains("CBGR: write through a read-only reference"),
                    "{operation}: {:?} {diagnostic}", child.status);
            }
        }
    }
}

#[test]
fn mutable_checked_and_unsafe_borrows_keep_their_wire_permissions() {
    for tier in ["checked", "unsafe"] {
        let source = format!(r#"
            type Pair is {{ value: Int, neighbor: Int }};
            fn main() -> Int {{
                let mut pair = Pair {{ value: 2, neighbor: 7 }};
                let writer = &{tier} mut pair;
                unsafe {{
                    *writer = Pair {{ value: 9, neighbor: 7 }};
                    if (*writer).value != 9 {{ return 0; }}
                    (*writer).value = 66;
                }}
                let reader = &{tier} pair;
                unsafe {{ (*reader).value + (*reader).neighbor }}
            }}
        "#);
        let module = source_image::module(&source);
        let entry = module.find_function_by_name("main").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::new(module.clone().into());
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let old = verum_vbc::format::MUTABLE_REFERENCE_TIER_VERSION - 1;
        let error = wire_version::probe_floor(&bytes, old)
            .expect_err("an earlier instruction set cannot attest a mutable checked or unsafe borrow");
        assert!(error.to_string().contains("mutable checked or unsafe borrow"), "{error}");
        source_image::run_module(module, |_| {});

        let shared = format!(r#"
            fn main() -> Int {{
                let original = 73;
                let reader = &{tier} original;
                let address = reader as &unsafe mut Int;
                unsafe {{ *address = 11; }}
                original
            }}
        "#);
        let module = source_image::module(&shared);
        let entry = module.find_function_by_name("main").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::new(module.clone().into());
        assert!(matches!(vm.execute_function(entry),
            Err(verum_vbc::interpreter::InterpreterError::CapabilityDenied { .. })));
        let child = source_image::execute_module(module, |_| {});
        assert!(!child.status.success());
        let diagnostic = String::from_utf8_lossy(&child.stderr);
        assert!(diagnostic.contains("CBGR: write through a read-only reference"), "{diagnostic}");
    }
}

#[test]
fn atomic_writes_check_readonly_local_borrow_grants_and_preserve_mutable_register_storage() {
    // Positive: local & record-field atomic load/CAS/store across call boundaries on both tiers.
    let positive = r#"
        @intrinsic("atomic_load_u32")
        fn atomic_load_u32(ptr: *const UInt32, order: UInt8) -> UInt32;
        @intrinsic("atomic_store_u32")
        fn atomic_store_u32(ptr: *mut UInt32, val: UInt32, order: UInt8);
        @intrinsic("atomic_cas_u32")
        fn atomic_cas_u32(ptr: *mut UInt32, expected: UInt32, desired: UInt32,
                          success_order: UInt8, failure_order: UInt8) -> (UInt32, Bool);

        type Counter is { guard: UInt32, count: UInt32 };

        fn bump_u32(ptr: *mut UInt32, delta: UInt32) -> UInt32 {
            let cur = atomic_load_u32(ptr as *const UInt32, 1_u8);
            let (old, ok) = atomic_cas_u32(ptr, cur, cur + delta, 3_u8, 0_u8);
            if !ok || old != cur { return 0_u32; }
            atomic_store_u32(ptr, cur + delta + 1_u32, 2_u8);
            atomic_load_u32(ptr as *const UInt32, 1_u8)
        }

        fn main() -> Int {
            let mut local: UInt32 = 10_u32;
            let a = bump_u32(&mut local as *mut UInt32, 20_u32);
            if a != 31_u32 || local != 31_u32 { return 1; }

            let mut counter = Counter { guard: 99_u32, count: 11_u32 };
            let b = bump_u32(&mut counter.count as *mut UInt32, 30_u32);
            if b != 42_u32 || counter.count != 42_u32 || counter.guard != 99_u32 { return 2; }
            (a + b) as Int
        }
    "#;
    let pos_mod = source_image::module(positive);
    let pos_entry = pos_mod.find_function_by_name("main").unwrap();
    let mut vm = verum_vbc::interpreter::Interpreter::new(pos_mod.clone().into());
    assert_eq!(vm.execute_function(pos_entry).unwrap().try_as_i64(), Some(73));
    source_image::run_module(pos_mod, |_| {});

    // Negative: atomic store, CAS, and RMW through a shared borrow cast to *mut must abort on Tier 1
    // and return CapabilityDenied on Tier 0.
    for (name, call_body) in [
        (
            "atomic_store_u32",
            "atomic_store_u32(address, 73_u32, 2_u8);",
        ),
        (
            "atomic_cas_u32",
            "let _ = atomic_cas_u32(address, 11_u32, 73_u32, 3_u8, 0_u8);",
        ),
        (
            "atomic_fetch_add_u32",
            "let _ = atomic_fetch_add_u32(address, 1_u32, 3_u8);",
        ),
    ] {
        let source = format!(
            r#"
            @intrinsic("atomic_store_u32")
            fn atomic_store_u32(ptr: *mut UInt32, val: UInt32, order: UInt8);
            @intrinsic("atomic_cas_u32")
            fn atomic_cas_u32(ptr: *mut UInt32, expected: UInt32, desired: UInt32,
                              success_order: UInt8, failure_order: UInt8) -> (UInt32, Bool);
            @intrinsic("atomic_fetch_add_u32")
            fn atomic_fetch_add_u32(ptr: *mut UInt32, val: UInt32, order: UInt8) -> UInt32;

            fn main() -> Int {{
                let original: UInt32 = 11_u32;
                let reader = &original;
                let address = reader as *mut UInt32;
                unsafe {{ {call_body} }}
                original as Int
            }}
        "#
        );
        let module = source_image::module(&source);
        let entry = module.find_function_by_name("main").unwrap();
        let mut vm = verum_vbc::interpreter::Interpreter::new(module.clone().into());
        assert!(
            matches!(
                vm.execute_function(entry),
                Err(verum_vbc::interpreter::InterpreterError::CapabilityDenied { .. })
            ),
            "{name}: Tier-0 must deny atomic write through shared borrow"
        );
        let child = source_image::execute_module(module, |_| {});
        assert!(!child.status.success(), "{name}: Tier-1 must abort");
        let diagnostic = String::from_utf8_lossy(&child.stderr);
        assert!(
            diagnostic.contains("CBGR: write through a read-only reference"),
            "{name}: {:?} {diagnostic}",
            child.status
        );
    }
}
