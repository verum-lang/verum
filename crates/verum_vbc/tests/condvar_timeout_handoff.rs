#![cfg(feature = "codegen")]

#[allow(dead_code)]
#[path = "fixtures/joined_task.rs"]
mod source;

#[test]
fn a_zero_timeout_reacquires_and_returns_the_guard_before_its_final_drop() {
    let probe = r#"
        mount core.sync.condvar.Condvar;
        mount core.sync.mutex.Mutex;

        fn observe_handoff() -> Int {
            let mutex = Mutex.new(41);
            let condition = Condvar.new();
            {
                let first = match mutex.lock() {
                    Result.Ok(held) => held,
                    Result.Err(_) => return -1,
                };
                let (mut second, timed_out) = match condition.wait_timeout(first, 0) {
                    Result.Ok(pair) => pair,
                    Result.Err(_) => return -2,
                };
                assert(timed_out);
                assert(mutex.is_locked());
                *second = 73;
            }
            assert(!mutex.is_locked());
            match mutex.into_inner() {
                Result.Ok(value) => value,
                Result.Err(_) => -3,
            }
        }
    "#;
    let module = source::module_with_units("mod.vr", probe, &[
        ("sync/condvar.vr", "Condvar.new Condvar.wait_timeout Condvar.wait_inner mount:AtomicInt mount:AtomicU32 mount:MemoryOrdering mount:Mutex mount:LockResult mount:MutexGuard mount:PoisonError"),
        ("sync/atomic.vr", "AtomicU32.new AtomicU32.load AtomicU32.park_if_equal FutexLock.is_locked"),
        ("sync/mutex.vr", "MutexGuard<T>.unlock_for_wait Mutex<T>.is_locked"),
    ]);
    source::check_both_images(module, "core.observe_handoff", 73);
}
