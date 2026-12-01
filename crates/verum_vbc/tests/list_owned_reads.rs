#![cfg(feature = "codegen")]

#[path = "fixtures/list_storage.rs"]
mod list_storage;

use std::sync::Arc;
use verum_vbc::interpreter::Interpreter;

const SOURCE: &str = r#"
type OwnedRow is { bytes: List<Int> };

fn saved_row() -> Maybe<OwnedRow> {
    let mut rows: List<OwnedRow> = List.new();
    let bytes: List<Int> = [42, 43];
    rows.PUSH(OwnedRow { bytes: bytes });
    let mut saved = rows.GET(0);
    match &mut saved {
        Maybe.Some(row) => { row.bytes[0] = 77; },
        Maybe.None => assert(false),
    }
    match rows.GET(0) {
        Maybe.Some(row) => assert_eq(row.bytes[0], 42),
        Maybe.None => assert(false),
    }
    assert(rows.GET(-1) is Maybe.None);
    assert(rows.GET(1) is Maybe.None);
    saved
}

fn read_probe() -> Int {
    match saved_row() {
        Maybe.Some(row) => row.bytes[0],
        Maybe.None => -1,
    }
}
"#;

#[test]
fn owned_reads_survive_mutation_and_destruction_in_either_order() {
    for (get, push, force_source) in [
        ("get", "push", false),
        ("checked_get", "checked_push", true),
    ] {
        let source = SOURCE.replace("GET", get).replace("PUSH", push);
        let module = list_storage::compile(&source, force_source);
        let entry = module.find_function_by_name("read_probe").unwrap();
        let result = Interpreter::new(Arc::new(module))
            .execute_function(entry)
            .unwrap_or_else(|error| panic!("{get}: {error}"));
        assert!(result.is_int(), "{get}: {result:?}");
        assert_eq!(result.as_i64(), 77, "{get}");
    }
}

#[test]
fn endpoint_reads_keep_separate_owners_after_both_drop_orders() {
    let source = r#"
        type Row is { bytes: List<Int> };
        fn endpoints<T>(rows: &List<T>) -> (Maybe<T>, Maybe<T>) {
            (rows.first(), rows.last())
        }
        fn return_last() -> Maybe<Row> {
            let mut rows: List<Row> = List.new();
            assert(rows.first() is Maybe.None && rows.last() is Maybe.None);
            rows.push(Row { bytes: [31] });
            rows.push(Row { bytes: [73] });
            let (mut front, back) = endpoints(&rows);
            match &mut front {
                Maybe.Some(row) => { row.bytes[0] = 19; },
                Maybe.None => assert(false),
            };
            drop(front);
            match rows.get(0) {
                Maybe.Some(row) => assert_eq(row.bytes[0], 31),
                Maybe.None => assert(false),
            };
            back
        }
        fn probe() -> Int {
            match return_last() {
                Maybe.Some(row) => row.bytes[0],
                Maybe.None => -1,
            }
        }
    "#;
    assert_source_and_wire(source, "probe");
}

#[test]
fn front_removal_moves_the_owner_out_of_its_slot() {
    assert_source_and_wire(list_storage::FRONT_TRANSFER, "probe");
}

#[test]
fn ranges_preserve_owners_destructors_and_packed_storage() {
    assert_source_and_wire(list_storage::RANGE_TRANSFER, "core.collections.tests.list_range_transfer.main");
}

#[test]
fn invalid_ranges_fail_at_the_list_boundary() {
    let module = list_storage::compile(r#"
        fn negative_split() { let mut xs: List<Int> = [7]; xs.split_off(-1); }
        fn reversed_range() { let mut xs: List<Int> = [7]; xs.drain(1, 0); }
        fn past_end() { let mut xs: List<Int> = [7]; xs.drain(0, 2); }
    "#, false);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [module, decoded] {
        let image = Arc::new(image);
        for name in ["negative_split", "reversed_range", "past_end"] {
            let entry = image.find_function_by_name(name).unwrap();
            let error = Interpreter::new(image.clone()).execute_function(entry).unwrap_err();
            assert!(error.to_string().contains("list range out of bounds"), "{name}: {error}");
        }
    }
}

fn assert_source_and_wire(source: &str, entry_name: &str) {
    let module = list_storage::compile(source, false);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for image in [module, decoded] {
        let entry = image.find_function_by_name(entry_name).unwrap();
        let mut vm = Interpreter::try_new_validated(image.into()).unwrap();
        vm.run_global_ctors().unwrap();
        assert_eq!(vm.execute_function(entry).unwrap().try_as_i64(), Some(73));
    }
}

#[test]
fn reading_a_slot_cannot_duplicate_an_affine_resource() {
    let source = r#"
        type affine Ticket is { serial: Int };
        fn affine_probe() -> Int {
            let mut tickets: List<Ticket> = List.new();
            tickets.PUSH(Ticket { serial: 4 });
            match tickets.READ() {
                Maybe.Some(ticket) => ticket.serial,
                Maybe.None => -1,
            }
        }
    "#;
    for (read, push, force_source) in [
        ("get(0)", "push", false),
        ("checked_get(0)", "checked_push", true),
        ("first()", "push", false),
        ("last()", "push", false),
        ("checked_first()", "checked_push", true),
        ("checked_last()", "checked_push", true),
    ] {
        let source = source.replace("READ()", read).replace("PUSH", push);
        let module = list_storage::compile(&source, force_source);
        let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
        let decoded = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
        for (route, image) in [("source", module), ("wire", decoded)] {
            let entry = image.find_function_by_name("affine_probe").unwrap();
            let error = Interpreter::try_new_validated(image.into()).unwrap()
                .execute_function(entry).unwrap_err();
            let message = error.to_string();
            assert!(
                message.contains("effective ownership is Affine") && message.contains("Ticket"),
                "{read} {route}: {error}"
            );
        }
    }
}
