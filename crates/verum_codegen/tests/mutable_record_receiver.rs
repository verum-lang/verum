#![cfg(target_os = "macos")]

use verum_common::Text;

#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;

fn execute_record_client(entry: &str) {
    let source = format!(
        "{}\nfn main() -> Int {{ {entry}() }}",
        include_str!("fixtures/mutable_record_receiver.vr")
    );
    let module =
        joined_task::module_from_units("base/protocols.vr Drop", "base/protocols.vr", &source, &[]);
    joined_task::check_both_images(module.clone(), "core.base.protocols.main", 73);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn a_borrowed_record_updates_fields_and_can_replace_its_original_cell() {
    execute_record_client("update_and_replace");
}

#[test]
fn a_conditional_replacement_observes_the_live_contents_of_the_same_cell() {
    execute_record_client("conditional_replacement");
}

#[test]
fn unpacking_result_fields_keeps_an_independent_generic_record_mutable() {
    execute_record_client("update_and_unpack");
}

fn execute_erased_client(source: &str) {
    let child = source_image::execute_module(source_image::module(source), |_| {});
    assert_eq!(
        child.status.code(),
        Some(0),
        "{}",
        Text::from_utf8_lossy(&child.stderr)
    );
}

#[test]
fn erased_methods_can_mutate_fields_or_replace_the_original_place() {
    execute_erased_client(include_str!(
        "../../../vcs/specs/core/base/dynamic_mutable_receiver.vr"
    ));
}

#[test]
fn erased_methods_read_a_fresh_shared_argument_while_updating_the_receiver() {
    execute_erased_client(include_str!(
        "../../../vcs/specs/core/base/dynamic_borrowed_argument.vr"
    ));
}

#[test]
fn projected_field_and_local_share_a_callee_that_replaces_and_rereads() {
    source_image::run(
        r#"
        type Cell is { value: Int };
        type Pair is { left: Cell, right: Cell };

        fn replace_and_read(cell: &mut Cell, delta: Int) -> Int {
            let previous = cell.value;
            *cell = Cell { value: previous + delta };
            cell.value
        }
        fn relay(cell: &mut Cell, delta: Int) -> Int {
            replace_and_read(cell, delta)
        }
        fn increment(cell: &mut Cell) { cell.value = cell.value + 1; }
        fn main() -> Int {
            let mut local = Cell { value: 7 };
            let mut pair = Pair { left: Cell { value: 11 }, right: Cell { value: 17 } };
            if relay(&mut local, 13) != 20 || local.value != 20 { return 1; }
            if relay(&mut pair.right, 5) != 22 || pair.right.value != 22 { return 2; }
            increment(&mut pair.left);
            if pair.left.value != 12 || pair.right.value != 22 { return 3; }
            73
        }
        "#,
    );
}

#[test]
fn environment_iterators_advance_the_original_snapshot() {
    const CHILD: &str = "VERUM_VARS_ITERATOR_FIXTURE";
    const TEST: &str = "environment_iterators_advance_the_original_snapshot";
    let module = joined_task::module_from_units(
        &joined_task::probe_source("public_environment_iterator.symbols"),
        "base/env.vr",
        include_str!("fixtures/public_environment_iterator.vr"),
        &[],
    );
    if std::env::var_os(CHILD).is_some() {
        joined_task::check_both_images(module, "core.base.env.main", 73);
        eprintln!("verified environment VM and wire images");
        return;
    }
    // Under a combined test harness the test name includes the module
    // prefix. An unmatched --exact filter also exits successfully.
    let selected = match module_path!().split_once("::") {
        Some((_, path)) => format!("{path}::{TEST}"),
        None => TEST.to_owned(),
    };
    let vm = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", &selected, "--nocapture"])
        .env_clear()
        .env(CHILD, "1")
        .env("A", "")
        .env("B", "x=y")
        .output()
        .unwrap();
    assert!(
        vm.status.success() && Text::from_utf8_lossy(&vm.stderr).contains("verified environment VM and wire images"),
        "{}\n{}",
        Text::from_utf8_lossy(&vm.stdout),
        Text::from_utf8_lossy(&vm.stderr)
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let native = source_image::execute_with_command(
        wire,
        |_| {},
        |command| {
            command.env_clear().env("A", "").env("B", "x=y");
        },
    );
    assert_eq!(
        native.status.code(),
        Some(73),
        "{}",
        Text::from_utf8_lossy(&native.stderr)
    );
}

#[test]
fn returned_raw_records_keep_their_word_layout_for_reads_and_writes() {
    let symbols = concat!(
        "base/protocols.vr Drop Drop#drop\n",
        "base/result.vr Result\n",
        "base/memory.vr alloc dealloc\n",
        "mem/allocator.vr AllocError AllocError.message cbgr_alloc cbgr_dealloc\n",
        "mem/hazard.vr HAZARD_POINTERS_PER_THREAD MAX_THREADS WORD_BYTES ROW_BYTES TABLE RETIRED_HEAD RETIRED_COUNT current_table hazard_domain_active is_hazard_protected noop_retired_drop RetiredNode enqueue retire_cbgr_raw retire_cbgr_with_drop\n",
        "intrinsics/atomic.vr ORDERING_ACQUIRE ORDERING_ACQ_REL ORDERING_SEQ_CST atomic_load_u64 atomic_cas_u64 atomic_fetch_add_u64\n",
        "intrinsics/runtime/cbgr.vr cbgr_allocate cbgr_deallocate cbgr_invalidate\n",
    );
    let module = joined_task::module_from_units(symbols, "base/protocols.vr",
        include_str!("fixtures/returned_record_layout.vr"), &[]);
    joined_task::check_both_images(module.clone(), "core.base.protocols.probe_record", 1);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let run = source_image::execute_module(wire, |_| {});
    assert_eq!(run.status.code(), Some(0), "{}", Text::from_utf8_lossy(&run.stderr));
}

#[test]
fn borrowed_tuple_storage_preserves_updates_reads_and_replacements_natively() {
    let source = r#"
        type RowCount is { total: Int };

        implement RowCount {
            fn record(&mut self, value: Int) { self.total = value; }
            fn read(&self) -> Int { self.total }
        }

        fn selected_count<'a>(rows: &'a mut List<(Int, RowCount)>, which: Int) -> &'a mut RowCount {
            &mut rows[which].1
        }

        fn shared_count<'a>(rows: &'a List<(Int, RowCount)>, which: Int) -> &'a RowCount {
            &rows[which].1
        }

        fn direct_count<'a>(row: &'a mut (Int, RowCount)) -> &'a mut RowCount {
            &mut row.1
        }

        fn direct_shared<'a>(row: &'a (Int, RowCount)) -> &'a RowCount {
            &row.1
        }

        fn named_count<'a>(row: &'a mut (Int, RowCount)) -> Maybe<&'a mut RowCount> {
            Maybe.Some(&mut row.1)
        }

        fn named_tag<'a>(row: &'a mut (Int, RowCount)) -> Maybe<&'a mut Int> {
            Maybe.Some(&mut row.0)
        }

        fn main() -> Int {
            let mut rows: List<(Int, RowCount)> = [
                (11, RowCount { total: 17 }),
                (33, RowCount { total: 42 }),
            ];
            selected_count(&mut rows, 1).record(73);
            if shared_count(&rows, 1).total != 73 { return 1; }
            if shared_count(&rows, 1).read() != 73 { return 2; }
            if selected_count(&mut rows, 1).read() != 73 { return 3; }

            match named_count(&mut rows[0]) {
                Maybe.Some(count) => count.record(19),
                Maybe.None => return 4,
            }
            if shared_count(&rows, 0).total != 19 || rows[0].0 != 11 || rows[1].0 != 33 {
                return 5;
            }

            // Whole-value replacement and scalar field write through returned variant borrows.
            match named_count(&mut rows[0]) {
                Maybe.Some(count) => *count = RowCount { total: 88 },
                Maybe.None => return 6,
            }
            match named_tag(&mut rows[0]) {
                Maybe.Some(tag) => *tag = 99,
                Maybe.None => return 7,
            }
            if rows[0].0 != 99 || rows[0].1.total != 88 || rows[1].0 != 33 || rows[1].1.total != 73 {
                return 8;
            }

            // Direct stack-local tuple (not inside a List).
            let mut local: (Int, RowCount) = (5, RowCount { total: 10 });
            direct_count(&mut local).record(61);
            if direct_shared(&local).read() != 61 { return 9; }
            match named_count(&mut local) {
                Maybe.Some(count) => *count = RowCount { total: 73 },
                Maybe.None => return 10,
            }
            match named_tag(&mut local) {
                Maybe.Some(tag) => *tag = 21,
                Maybe.None => return 11,
            }
            if local.0 != 21 || local.1.read() != 73 { return 12; }
            shared_count(&rows, 1).read()
        }
    "#;
    let module = joined_task::module_from_units("base/maybe.vr Maybe", "base/maybe.vr", source, &[]);
    joined_task::check_both_images(module.clone(), "core.base.maybe.main", 73);
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    source_image::run_module(wire, |_| {});
}
