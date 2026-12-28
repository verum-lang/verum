//! Ambient roots must remain disjoint at the point of retirement, even
//! when a previous walk accepted the same slots and object identities.
use super::{InterpreterState, Value};
use crate::{VbcModule, interpreter::heap::OBJECT_HEADER_SIZE};
use std::sync::Arc;
use verum_common::List;

fn vm() -> InterpreterState {
    InterpreterState::new(Arc::new(VbcModule::new("ambient.roots".into())))
}

fn address(value: Value) -> usize {
    assert!(value.is_regular_ptr());
    value.as_ptr::<u8>().addr()
}

fn mirror(state: &mut InterpreterState, slot: u16, raw: u64) {
    let word = state.static_mut_cell_addr(slot).cast::<u64>();
    // SAFETY: the test module has no typed scalar declarations. Each mirror
    // is an aligned u64 with no concurrent access or intervening table edit.
    unsafe { word.write(raw) };
}

fn publish(state: &mut InterpreterState, slot: u16, value: Value, tls: bool) {
    if tls {
        state.tls_set(usize::from(slot), value).unwrap();
    } else {
        state.write_program_slot(slot, value).unwrap();
    }
    let raw = if value.is_regular_ptr() {
        address(value) as u64
    } else {
        value.as_i64() as u64
    };
    mirror(state, slot, raw);
}

#[test]
fn shared_graph_is_rechecked_after_a_nested_write_without_changing_the_mirrors() {
    let mut state = vm();
    let target = state.alloc_tuple(&[Value::from_i64(99)]).unwrap();
    let start = address(target);
    let protected = start..start + OBJECT_HEADER_SIZE + size_of::<Value>();
    let permits = |p| !protected.contains(&p);
    let shared = state.alloc_tuple(&[Value::from_bool(true)]).unwrap();
    let root = state.alloc_tuple(&[shared, shared]).unwrap();
    publish(&mut state, 1, root, false);
    publish(&mut state, 2, shared, true);
    publish(&mut state, 3, Value::from_i64(-7), true);
    assert!(state.ambient_roots_disjoint(permits));
    assert!(!state.ambient_roots_disjoint(|p| p != address(shared)));

    let object = state
        .heap
        .get_object(shared.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE))
        .unwrap();
    for value in [
        target,
        Value::from_i64(start as i64),
        Value::from_i64((protected.end - 1) as i64),
    ] {
        // SAFETY: shared is a live, one-field tuple. This synchronous write
        // through its data pointer occurs outside either read-only traversal.
        unsafe { object.data_ptr().cast::<Value>().write(value) };
        assert!(state.ambient_roots_disjoint(|_| true));
        assert!(!state.ambient_roots_disjoint(permits));
    }
}

#[test]
fn every_slot_requires_one_matching_native_mirror_on_every_visit() {
    for tls in [false, true] {
        let mut state = vm();
        let root = state.alloc_tuple(&[Value::from_i64(1)]).unwrap();
        if tls {
            state.tls_set(7, root).unwrap();
        } else {
            state.write_program_slot(7, root).unwrap();
        }
        assert!(!state.ambient_roots_disjoint(|_| true));
        mirror(&mut state, 7, address(root) as u64);
        assert!(state.ambient_roots_disjoint(|_| true));
        mirror(&mut state, 7, root.bits());
        assert!(!state.ambient_roots_disjoint(|_| true));
        publish(&mut state, 7, Value::from_i64(-17), tls);
        assert!(state.ambient_roots_disjoint(|_| true));
        assert!(!state.ambient_roots_disjoint(|p| p != (-17_i64) as usize));
        mirror(&mut state, 7, 0);
        assert!(!state.ambient_roots_disjoint(|_| true));
    }
}

#[test]
fn matching_counts_cannot_cover_colliding_slots_or_out_of_range_tls() {
    let mut state = vm();
    let v = Value::from_i64(8);
    publish(&mut state, 1, v, false);
    mirror(&mut state, 2, 8);
    assert!(!state.ambient_roots_disjoint(|_| true));
    state.tls_set(1, v).unwrap();
    assert!(!state.ambient_roots_disjoint(|_| true));

    let mut state = vm();
    state.tls_set(usize::from(u16::MAX) + 1, v).unwrap();
    mirror(&mut state, 0, 8);
    assert!(!state.ambient_roots_disjoint(|_| true));
}

#[test]
fn a_nested_reference_or_non_base_pointer_is_not_an_owned_object() {
    let mut state = vm();
    publish(&mut state, 1, Value::from_i64(3), false);
    let reference = state.borrow_static_slot(1, false, false).unwrap();
    assert!(reference.is_cbgr_ref());
    let owner = state.alloc_tuple(&[Value::from_i64(1)]).unwrap();
    let interior = Value::from_ptr(owner.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE));
    let mut host = 0_u64;
    for field in [reference, interior, Value::from_ptr(&raw mut host)] {
        let root = state.alloc_tuple(&[field]).unwrap();
        publish(&mut state, 2, root, true);
        assert!(!state.ambient_roots_disjoint(|_| true));
    }
    publish(&mut state, 2, owner, true);
    assert!(state.ambient_roots_disjoint(|_| true));
    state.heap.expose_object_field(address(owner), 0).unwrap();
    assert!(!state.ambient_roots_disjoint(|_| true));
}

#[test]
fn external_contexts_and_wide_cells_prevent_retirement() {
    let mut state = vm();
    let root = state.alloc_tuple(&[Value::from_i64(123)]).unwrap();
    assert!(state.ambient_roots_disjoint(|_| true));
    state.context_stack.provide(42, root, 0);
    assert!(!state.ambient_roots_disjoint(|_| true));
    state.context_stack.clear();
    publish(&mut state, 1, root, false);
    assert!(state.ambient_roots_disjoint(|_| true));
    state.host_globals.insert("host".into(), root);
    assert!(!state.ambient_roots_disjoint(|_| true));
    state.host_globals.clear();
    state.user_tls_slots.insert(1, root);
    assert!(!state.ambient_roots_disjoint(|_| true));
    state.user_tls_slots.clear();
    assert!(state.ambient_roots_disjoint(|_| true));
    state.static_mut_cell_addr_sized(5, 16);
    assert!(!state.ambient_roots_disjoint(|_| true));
}

#[test]
fn the_root_budget_combines_static_and_tls_slots() {
    let mut state = vm();
    for id in 0..128 {
        publish(&mut state, id, Value::from_i64(3), id % 2 == 0);
    }
    assert!(state.ambient_roots_disjoint(|_| true));
    publish(&mut state, 128, Value::from_i64(3), true);
    assert!(!state.ambient_roots_disjoint(|_| true));
}

#[test]
fn the_object_budget_counts_a_deep_shared_chain_once() {
    let mut state = vm();
    let mut head = Value::from_i64(1);
    for _ in 0..1024 {
        head = state.alloc_tuple(&[head]).unwrap();
    }
    publish(&mut state, 1, head, false);
    publish(&mut state, 2, head, true);
    assert!(state.ambient_roots_disjoint(|_| true));
    let extra = state.alloc_tuple(&[head]).unwrap();
    publish(&mut state, 1, extra, false);
    assert!(!state.ambient_roots_disjoint(|_| true));
}

#[test]
fn the_word_budget_counts_payloads_once_across_the_entire_graph() {
    let mut state = vm();
    let words: List<_> = std::iter::repeat_n(Value::from_i64(9), 8190).collect();
    let payload = state.alloc_tuple(&words).unwrap();
    let root = state.alloc_tuple(&[payload, payload]).unwrap();
    publish(&mut state, 1, root, true);
    assert!(state.ambient_roots_disjoint(|_| true));
    let extra = state.alloc_tuple(&[root]).unwrap();
    publish(&mut state, 2, extra, false);
    assert!(!state.ambient_roots_disjoint(|_| true));
}
