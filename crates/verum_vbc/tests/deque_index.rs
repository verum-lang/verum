#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod joined_task;

#[test]
fn reads_and_writes_follow_the_logical_head_of_a_wrapped_ring() {
    let probe = r#"
fn probe_index() -> Int {
    let mut ring: Deque<Int> = Deque.with_capacity(2);
    ring.push_back(11);
    ring.push_back(22);
    if !(ring.pop_front() is Maybe.Some(11)) { return -1; }
    ring.push_back(33);
    if ring[0] != 22 || ring[1] != 33 { return -2; }
    ring[0] = 41;
    if !(ring.pop_front() is Maybe.Some(41)) || ring[0] != 33 { return -3; }
    73
}
"#;
    let module = joined_task::module_with_rosters(
        "collections/deque.vr", probe, &["deque_operations.symbols"],
    );
    joined_task::check_both_images(module, "core.collections.deque.probe_index", 73);
}

#[test]
fn ordered_comparisons_borrow_the_original_adjacent_elements() {
    let probe = r#"
type OwnedKey is { major: Int, minor: Int };
implement Drop for OwnedKey { fn drop(&mut self) {} }

fn by_major(left: &OwnedKey, right: &OwnedKey) -> Ordering {
    left.major.cmp(&right.major)
}
fn minor_key(item: &OwnedKey) -> Int { item.minor }

fn probe_sorted() -> Int {
    let mut ints: Deque<Int> = Deque.with_capacity(2);
    if !ints.is_sorted() { return 1; }
    ints.push_back(9);
    if !ints.is_sorted() { return 2; }
    ints.push_back(9);
    if !ints.is_sorted() { return 3; }
    ints.pop_front();
    ints.push_back(7);
    if ints.is_sorted() { return 4; }
    let mut keys: Deque<OwnedKey> = Deque.with_capacity(2);
    if !keys.is_sorted_by(by_major) || !keys.is_sorted_by_key(minor_key) { return 5; }
    keys.push_back(OwnedKey { major: 2, minor: 3 });
    keys.push_back(OwnedKey { major: 1, minor: 4 });
    if keys.is_sorted_by(by_major) || !keys.is_sorted_by_key(minor_key) { return 6; }
    keys.pop_front();
    keys.push_back(OwnedKey { major: 1, minor: 0 });
    if !keys.is_sorted_by(by_major) || keys.is_sorted_by_key(minor_key) { return 7; }
    if keys.index(0).minor != 4 || keys.index(1).minor != 0 { return 8; }
    73
}
"#;
    let module = joined_task::module_with_rosters(
        "collections/deque.vr", probe, &["deque_operations.symbols"],
    );
    joined_task::check_both_images(module, "core.collections.deque.probe_sorted", 73);
}
