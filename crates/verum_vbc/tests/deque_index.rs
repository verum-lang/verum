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
