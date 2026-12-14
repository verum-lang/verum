//! The temporary that carries a successful allocation is distinct from its
//! raw block. Exercise both through the actual allocator and Shared declarations.
#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

use verum_vbc::interpreter::Interpreter;

const PROBES: &str = r#"
    fn matched_release() -> Int {
        let (raw, generation, epoch) = match cbgr_alloc(24, 8) {
            Result.Ok(info) => info,
            Result.Err(_) => return 1,
        };
        match unsafe { cbgr_dealloc(raw as &unsafe Byte) } {
            Result.Ok(_) => 73,
            Result.Err(_) => 2,
        }
    }

    fn discarded_release() -> Int {
        let (raw, generation, epoch) = match cbgr_alloc(24, 8) {
            Result.Ok(info) => info,
            Result.Err(_) => return 1,
        };
        let _ = unsafe { cbgr_dealloc(raw as &unsafe Byte) };
        73
    }

    fn invalid_size() -> Int {
        let (raw, generation, epoch) = match cbgr_alloc(0, 8) {
            Result.Ok(info) => info,
            Result.Err(_) => return 73,
        };
        let _ = unsafe { cbgr_dealloc(raw as &unsafe Byte) };
        1
    }

    fn null_release() -> Int {
        match unsafe { cbgr_dealloc(0 as &unsafe Byte) } {
            Result.Ok(_) => 1,
            Result.Err(_) => 73,
        }
    }

    fn shared_lifetime() -> Int {
        let owner: Shared<Int> = Shared.new(73);
        let result = Maybe.Some(42).inspect(|value| {
            assert(*value == 42);
            assert(owner.strong_count() == 2);
        });
        if result.unwrap() != 42 { return 1; }
        if owner.strong_count() != 1 { return 2; }
        *owner.get()
    }

    fn borrowed_pair() -> Int {
        let pair = (41, 32);
        let (left, right) = &pair;
        assert(*left == 41 && *right == 32);
        pair.0 + pair.1
    }

    fn returned_pair() -> Int {
        let (left, right) = (41, 32);
        left + right
    }

    fn transferred_owner() -> Int {
        let owner: Shared<Int> = Shared.new(73);
        {
            let (another, n) = (owner, 7);
            if another.strong_count() != 2 || *another.get() != 73 || n != 7 { return 1; }
        }
        if owner.strong_count() != 1 { return 2; }
        *owner.get()
    }

    fn skipped_owner() -> Int {
        let owner: Shared<Int> = Shared.new(73);
        {
            let (_, n) = (owner, 7);
            if n != 7 { return 1; }
        }
        if owner.strong_count() != 1 { return 2; }
        *owner.get()
    }

    fn forwarded(owner: Shared<Int>) -> Result<Shared<Int>, Int> {
        Result.Ok(owner)
    }

    fn discard_one_owner() -> Int {
        let owner: Shared<Int> = Shared.new(73);
        let _ = forwarded(owner);
        if owner.strong_count() != 1 { return 1; }
        *owner.get()
    }

    fn matched_local() -> Int {
        let owner: Shared<Int> = Shared.new(73);
        {
            let pair = (owner, 3);
            {
                let (another, n) = match true { true => pair, false => (owner, 2) };
                if n != 3 || *another.get() != 73 || another.strong_count() != 3 { return 11; }
            }
            if pair.0.strong_count() != 2 || pair.1 != 3 { return 12; }
        }
        if owner.strong_count() != 1 { return 13; }
        *owner.get()
    }

    fn observed_block() -> Int {
        let owner: Shared<Int> = Shared.new(73);
        {
            let slot: Maybe<Shared<Int>> = Maybe.Some(owner);
            let value = match unsafe { slot } {
                Maybe.Some(item) => *item.get(),
                Maybe.None => 0,
            };
            if value != 73 || owner.strong_count() != 2 { return 1; }
            if ({ slot }) is Maybe.None || owner.strong_count() != 2 { return 2; }
        }
        if owner.strong_count() != 1 { return 3; }
        *owner.get()
    }

    fn wildcard_owner() -> Int {
        let owner: Shared<Int> = Shared.new(73);
        let _ = owner;
        if owner.strong_count() != 1 { return 14; }
        *owner.get()
    }

    fn wildcard_nested() -> Int {
        let owner: Shared<Int> = Shared.new(73);
        let _ = { let alias = owner; forwarded(alias) };
        if owner.strong_count() != 1 { return 15; }
        *owner.get()
    }

    fn matched_ignored() -> Int {
        let owner: Shared<Int> = Shared.new(73);
        {
            let pair = (owner, 3);
            {
                let (_, n) = match false { true => (owner, 2), false => pair };
                if n != 3 { return 17; }
            }
            if pair.0.strong_count() != 2 || pair.1 != 3 { return 18; }
        }
        if owner.strong_count() != 1 { return 19; }
        *owner.get()
    }
"#;

fn check(name: &str) {
    let source = joined_task::module_from_units(
        include_str!("fixtures/counted_weak.symbols"),
        "base/memory.vr",
        PROBES,
        &[
            ("base/memory.vr", "Shared<T>.new"),
            ("base/maybe.vr", "Maybe<T>.inspect"),
        ],
    );
    let bytes = verum_vbc::serialize::serialize_module(&source).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    for (layer, module) in [("source", source), ("wire", wire)] {
        let entry = module
            .find_function_by_name(&format!("core.base.memory.{name}"))
            .unwrap();
        let mut vm = Interpreter::try_new_validated(module.into()).unwrap();
        vm.run_global_ctors().unwrap();
        let heap = vm.state.heap.allocated();
        let raw = vm.state.cbgr_allocations.clone();
        let extents = vm.state.cbgr_bridge_extents.clone();
        for round in 1..=3 {
            let detail = format!("{name} {layer} call {round}");
            let result = vm.execute_function(entry).unwrap();
            assert_eq!(result.try_as_i64(), Some(73), "{detail}");
            assert_eq!(vm.state.cbgr_allocations, raw, "{detail}");
            assert_eq!(vm.state.cbgr_bridge_extents, extents, "{detail}");
            assert_eq!(vm.state.heap.allocated(), heap, "{detail}");
        }
    }
}

#[test]
fn matched_result_retires_the_unpacked_tuple() {
    check("matched_release");
}

#[test]
fn wildcard_retires_the_call_result_inside_unsafe() {
    check("discarded_release");
}

#[test]
fn rejected_allocation_skips_the_tuple_exit() {
    check("invalid_size");
}

#[test]
fn null_deallocation_remains_an_error() {
    check("null_release");
}

#[test]
fn shared_capture_retains_only_the_live_owner() {
    check("shared_lifetime");
}

#[test]
fn borrowed_tuple_survives_destructuring() {
    check("borrowed_pair");
}

#[test]
fn tuple_literal_retires_after_binding() {
    check("returned_pair");
}

#[test]
fn discard_releases_just_the_returned_shared_owner() {
    check("discard_one_owner");
}

#[test]
fn transferred_fields_keep_a_separate_owner() {
    check("transferred_owner");
}

#[test]
fn ignored_fields_remain_in_the_tuple_until_cleanup() {
    check("skipped_owner");
}

#[test]
fn matching_a_local_keeps_the_original_tuple_alive() {
    check("matched_local");
}

#[test]
fn observing_a_block_retires_its_result_and_keeps_the_original_place() {
    check("observed_block");
}

#[test]
fn discarding_a_place_retains_the_original_owner() {
    check("wildcard_owner");
}

#[test]
fn discarding_a_nested_block_retires_its_tail() {
    check("wildcard_nested");
}

#[test]
fn ignoring_a_matched_field_does_not_drop_its_source() {
    check("matched_ignored");
}
