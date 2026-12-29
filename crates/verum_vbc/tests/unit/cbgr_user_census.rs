//! Count at the physical CBGR allocation boundary, including early exits.
use super::{
    InterpreterState, cbgr_user_allocate, cbgr_user_deallocate, cbgr_user_invalidate,
    cbgr_user_realloc,
};
use crate::module::VbcModule;
use std::sync::Arc;

fn state() -> InterpreterState {
    InterpreterState::new(Arc::new(VbcModule::new("raw_census".into())))
}

#[test]
fn resizing_tracks_simultaneous_payloads_until_actual_free() {
    let mut vm = state();
    assert_eq!(cbgr_user_allocate(&mut vm, 0, 8), 0);
    let a = cbgr_user_allocate(&mut vm, 13, 64);
    assert_ne!(a, 0);
    assert_eq!(cbgr_user_realloc(&mut vm, a, -1), 0);
    let b = cbgr_user_realloc(&mut vm, a, 41);
    assert_ne!(b, 0);
    assert_ne!(a, b);
    // Revocation precedes physical deallocation for guarded owners.
    assert!(cbgr_user_invalidate(&mut vm, b).is_some());
    let t = vm.cbgr_user_census();
    assert!(t.complete);
    assert_eq!((t.issued_count, t.issued_bytes), (2, 54));
    assert_eq!((t.retired_count, t.retired_bytes), (1, 13));
    assert_eq!((t.peak_count, t.peak_bytes), (2, 54));
    assert_eq!((t.live_count, t.live_bytes), (1, 41));
    assert_eq!((t.indexed_count, t.indexed_bytes), (1, 41));
    cbgr_user_deallocate(&mut vm, b);
    let t = vm.cbgr_user_census();
    assert!(t.complete);
    assert_eq!((t.live_count, t.live_bytes), (0, 0));
    assert_eq!((t.retired_count, t.retired_bytes), (2, 54));
    assert_eq!((t.release_attempts, t.double_releases), (2, 0));
    assert_eq!((t.peak_count, t.peak_bytes), (2, 54));
}

#[test]
fn null_unknown_and_repeated_releases_are_distinct_before_early_return() {
    let mut vm = state();
    let p = cbgr_user_allocate(&mut vm, 19, 8);
    assert_ne!(p, 0);
    cbgr_user_deallocate(&mut vm, 0);
    cbgr_user_deallocate(&mut vm, p + 1);
    cbgr_user_deallocate(&mut vm, -1);
    let t = vm.cbgr_user_census();
    assert!(t.complete);
    assert_eq!((t.live_bytes, t.retired_count), (19, 0));
    assert_eq!((t.unknown_releases, t.null_releases), (2, 1));
    cbgr_user_deallocate(&mut vm, p);
    cbgr_user_deallocate(&mut vm, p);
    let t = vm.cbgr_user_census();
    assert!(t.complete);
    assert_eq!((t.release_attempts, t.double_releases), (5, 1));
    assert_eq!((t.unknown_releases, t.null_releases), (2, 1));
    assert_eq!((t.retired_count, t.retired_bytes), (1, 19));
    assert_eq!((t.live_count, t.live_bytes), (0, 0));
}

#[test]
fn reissuing_an_address_starts_a_new_lifetime() {
    let mut vm = state();
    // Inject the same address deterministically into the observer only.
    // Host allocators need not hand a recently freed address back to us.
    let a = 0x2000;
    let ledger = &mut vm.cbgr_user_traffic;
    for size in [5, 31] {
        ledger.issue(a, size);
        ledger.attempt(a as i64);
        ledger.retire(a);
    }
    let t = vm.cbgr_user_census();
    assert!(t.complete);
    assert_eq!((t.address_reuses, t.double_releases), (1, 0));
    assert_eq!((t.issued_count, t.issued_bytes), (2, 36));
    assert_eq!((t.retired_count, t.retired_bytes), (2, 36));
    assert_eq!((t.peak_count, t.peak_bytes), (1, 31));
    // Reset forgets history. An old lifetime cannot classify a new run.
    vm.reset();
    cbgr_user_deallocate(&mut vm, a as i64);
    let t = vm.cbgr_user_census();
    assert!(t.complete);
    assert_eq!((t.unknown_releases, t.double_releases), (1, 0));
    assert_eq!((t.issued_count, t.address_reuses), (0, 0));
}

#[test]
fn independent_indexes_catch_wrong_size_and_missing_header() {
    let mut vm = state();
    let p = cbgr_user_allocate(&mut vm, 19, 8);
    assert_ne!(p, 0);
    let user = p as usize;
    let header = user - verum_common::layout::ALLOCATION_HEADER_SIZE as usize;
    assert_eq!(vm.cbgr_bridge_extents.insert(user, 18), Some(19));
    let t = vm.cbgr_user_census();
    assert!(!t.complete && t.mismatches > 0);
    assert_eq!((t.live_bytes, t.indexed_bytes), (19, 18));
    vm.cbgr_bridge_extents.insert(user, 19);
    assert!(vm.cbgr_allocations.remove(&header));
    assert!(!vm.cbgr_user_census().complete);
    assert!(vm.cbgr_allocations.insert(header));
    cbgr_user_deallocate(&mut vm, p);
    assert!(vm.cbgr_user_census().complete);
}
