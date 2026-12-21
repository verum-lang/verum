#![cfg(target_os = "macos")]

#[allow(dead_code)]
#[path = "../../verum_vbc/tests/fixtures/joined_task.rs"]
mod joined_task;
#[allow(dead_code)]
#[path = "support/source_image.rs"]
mod source_image;
#[path = "../../verum_vbc/tests/support/stdlib_client.rs"]
mod stdlib_client;

fn run(symbols: &str, client: &str) {
    let source = stdlib_client::module(symbols, client);
    let wire = verum_vbc::deserialize::deserialize_module_validated(
        &verum_vbc::serialize::serialize_module(&source).unwrap(),
    )
    .unwrap();
    source_image::run_module(wire, |_| {});
}

#[test]
fn a_named_pthread_owns_its_argument_tls_and_join_result() {
    run(
        include_str!("../../verum_vbc/tests/fixtures/darwin_pthread.symbols"),
        include_str!("../../verum_vbc/tests/fixtures/darwin_pthread.vr"),
    );
}

#[test]
fn captured_workers_are_refused_before_pthread_creation() {
    run(
        include_str!("../../verum_vbc/tests/fixtures/darwin_pthread.symbols"),
        include_str!("../../verum_vbc/tests/fixtures/darwin_pthread_refusal.vr"),
    );
}

#[test]
fn an_owned_empty_closure_returns_its_worker_argument() {
    run(
        include_str!("../../verum_vbc/tests/fixtures/darwin_pthread.symbols"),
        include_str!("../../verum_vbc/tests/fixtures/darwin_pthread_empty_closure.vr"),
    );
}

#[test]
fn runtime_threads_join_and_retire_each_owned_result_once() {
    run(
        include_str!("../../verum_vbc/tests/fixtures/runtime_thread.symbols"),
        include_str!("../../verum_vbc/tests/fixtures/runtime_thread.vr"),
    );
}

#[test]
fn pthread_timed_wait_observes_the_deadline_and_returns_with_the_mutex_locked() {
    run(
        include_str!("../../verum_vbc/tests/fixtures/darwin_condition_timeout.symbols"),
        include_str!("../../verum_vbc/tests/fixtures/darwin_condition_timeout.vr"),
    );
}

#[test]
fn foreign_record_arguments_preserve_both_native_and_managed_addresses() {
    run(
        "base/result.vr Result",
        include_str!("../../verum_vbc/tests/fixtures/foreign_record_inputs.vr"),
    );
}

#[test]
fn local_pthread_pointer_out_parameter_creates_and_joins_native_thread() {
    let client = r#"
        module darwin_pthread_outparam;
        mount core.sys.darwin.libsystem.{PthreadT, PthreadAttr, pthread_create, pthread_join};
        mount core.intrinsics.atomic.{atomic_store_u32, atomic_load_u32, ORDERING_RELEASE, ORDERING_ACQUIRE};

        static mut RAN: UInt32 = 0;

        fn worker(arg: *mut Byte) -> *mut Byte {
            unsafe { atomic_store_u32(&mut RAN as *mut UInt32, 1, ORDERING_RELEASE); }
            arg
        }

        fn via_param(mut handle: PthreadT, payload: *mut Byte) -> Int {
            if !handle.is_null() { return 30; }
            let out: *mut PthreadT = unsafe { &mut handle as *mut PthreadT };
            if out.is_null() { return 31; }
            let rc = unsafe { pthread_create(out, 0 as *const PthreadAttr, worker, payload) };
            if rc != 0 { return 32; }
            if handle.is_null() { return 33; }
            let mut joined: *mut Byte = 0 as *mut Byte;
            let jrc = unsafe { pthread_join(handle, &mut joined as *mut *mut Byte) };
            if jrc != 0 { return 34; }
            if (joined as Int) != (payload as Int) { return 35; }
            0
        }

        fn main() -> Int {
            // 1. Direct PthreadT local out-parameter (T5168 slot7 repro)
            let mut handle: PthreadT = 0 as *mut Byte;
            if !handle.is_null() { return 1; }
            let out: *mut PthreadT = unsafe { &mut handle as *mut PthreadT };
            if out.is_null() { return 2; }
            let payload: *mut Byte = 73 as *mut Byte;
            let rc = unsafe { pthread_create(out, 0 as *const PthreadAttr, worker, payload) };
            if rc != 0 { return 3; }
            if handle.is_null() { return 4; }
            let mut joined: *mut Byte = 0 as *mut Byte;
            let jrc = unsafe { pthread_join(handle, &mut joined as *mut *mut Byte) };
            if jrc != 0 { return 5; }
            if unsafe { atomic_load_u32(&mut RAN as *const UInt32, ORDERING_ACQUIRE) } != 1 { return 6; }
            if (joined as Int) != 73 { return 7; }

            // 2. Preserved USize storage control (slot8)
            let mut handle_word: USize = 0;
            let word_out: *mut PthreadT = unsafe { &mut handle_word as *mut USize as *mut PthreadT };
            if word_out.is_null() { return 10; }
            let rc2 = unsafe { pthread_create(word_out, 0 as *const PthreadAttr, worker, 91 as *mut Byte) };
            if rc2 != 0 { return 11; }
            if handle_word == 0 { return 12; }
            let mut joined2: *mut Byte = 0 as *mut Byte;
            let jrc2 = unsafe { pthread_join(handle_word as PthreadT, &mut joined2 as *mut *mut Byte) };
            if jrc2 != 0 { return 13; }
            if (joined2 as Int) != 91 { return 14; }

            // 3. Unannotated *mut Byte local out-parameter
            let mut raw = 0 as *mut Byte;
            let rc3 = unsafe { pthread_create(&mut raw as *mut PthreadT, 0 as *const PthreadAttr, worker, 55 as *mut Byte) };
            if rc3 != 0 { return 20; }
            if raw.is_null() { return 21; }
            let mut joined3: *mut Byte = 0 as *mut Byte;
            let jrc3 = unsafe { pthread_join(raw, &mut joined3 as *mut *mut Byte) };
            if jrc3 != 0 { return 22; }
            if (joined3 as Int) != 55 { return 23; }

            // 4. Pointer-typed parameter out-parameter
            let prc = via_param(0 as *mut Byte, 42 as *mut Byte);
            if prc != 0 { return prc; }

            73
        }
    "#;
    run(
        include_str!("../../verum_vbc/tests/fixtures/darwin_pthread.symbols"),
        client,
    );
}

#[test]
fn oneshot_concurrent_send_and_drop_preserve_atomicity_and_unlocked_callbacks() {
    const ONESHOT: &str = "RecvError OneshotInner OneshotSender OneshotReceiver close_oneshot oneshot OneshotSender<T>.send Drop@OneshotSender<T>.drop Drop@OneshotReceiver<T>.drop Future@OneshotReceiver<T>.poll";
    let probe = r#"
        mount core.async.waker.{RawWaker, RawWakerVTable, Waker, Context};
        mount core.sys.darwin.libsystem.{PthreadT, PthreadAttr, pthread_create, pthread_join};
        mount core.sys.darwin.thread.yield_now;
        mount core.sync.atomic.{AtomicU64, MemoryOrdering};

        static TARGET_VAL: AtomicU64 = AtomicU64.new(0);
        static SEND_STATUS: AtomicU64 = AtomicU64.new(0);
        static RACE_WAKES: AtomicU64 = AtomicU64.new(0);
        static UNLOCKED_WAKES: AtomicU64 = AtomicU64.new(0);
        static UNLOCKED_WAKER_DROPS: AtomicU64 = AtomicU64.new(0);
        static LOCKED_OBSERVATIONS: AtomicU64 = AtomicU64.new(0);
        static UNLOCKED_PAYLOAD_DROPS: AtomicU64 = AtomicU64.new(0);

        fn noop_drop_cb(_data: &unsafe Byte) {}
        fn counted_race_wake(_data: &unsafe Byte) {
            let _ = RACE_WAKES.fetch_add(1, MemoryOrdering.AcqRel);
        }
        fn counted_race_clone(data: &unsafe Byte) -> RawWaker {
            RawWaker.new(data, RawWakerVTable.new(counted_race_clone, counted_race_wake, counted_race_wake, noop_drop_cb))
        }
        fn counted_race_waker() -> Waker {
            unsafe { Waker.from_raw(counted_race_clone(0 as &unsafe Byte)) }
        }

        fn race_probe_lock_free(data: &unsafe Byte) -> Bool {
            if data as Int == 0 { return false; }
            let lock = data as &FutexLock;
            if lock.try_lock() {
                lock.unlock();
                true
            } else {
                false
            }
        }

        fn race_wake(data: &unsafe Byte) {
            if race_probe_lock_free(data) {
                let _ = UNLOCKED_WAKES.fetch_add(1, MemoryOrdering.AcqRel);
            } else {
                let _ = LOCKED_OBSERVATIONS.fetch_add(1, MemoryOrdering.AcqRel);
            }
        }

        fn race_drop(data: &unsafe Byte) {
            if race_probe_lock_free(data) {
                let _ = UNLOCKED_WAKER_DROPS.fetch_add(1, MemoryOrdering.AcqRel);
            } else {
                let _ = LOCKED_OBSERVATIONS.fetch_add(1, MemoryOrdering.AcqRel);
            }
        }

        fn race_clone(data: &unsafe Byte) -> RawWaker {
            RawWaker.new(data, RawWakerVTable.new(race_clone, race_wake, race_wake, race_drop))
        }

        fn race_lock_addr(lock: &FutexLock) -> &unsafe Byte {
            lock as &unsafe Byte
        }

        fn race_lock_waker(lock: &FutexLock) -> Waker {
            unsafe { Waker.from_raw(race_clone(lock as &unsafe Byte)) }
        }

        type affine NativeDropPayload is { lock_ptr: &unsafe Byte };

        implement Drop for NativeDropPayload {
            fn drop(&mut self) {
                if race_probe_lock_free(self.lock_ptr) {
                    let _ = UNLOCKED_PAYLOAD_DROPS.fetch_add(1, MemoryOrdering.AcqRel);
                } else {
                    let _ = LOCKED_OBSERVATIONS.fetch_add(1, MemoryOrdering.AcqRel);
                }
            }
        }

        fn send_worker(arg: *mut Byte) -> *mut Byte {
            let boxed = unsafe { Heap.from_raw(arg as *mut OneshotSender<Int>) };
            let tx = boxed.into_inner();
            let val = TARGET_VAL.load(MemoryOrdering.Acquire) as Int;
            let status: UInt64 = match tx.send(val) {
                Result.Ok(()) => 1,
                Result.Err(_) => 2,
            };
            SEND_STATUS.store(status, MemoryOrdering.Release);
            0 as *mut Byte
        }

        fn drop_worker(arg: *mut Byte) -> *mut Byte {
            let boxed = unsafe { Heap.from_raw(arg as *mut OneshotSender<Int>) };
            let tx = boxed.into_inner();
            drop(tx);
            0 as *mut Byte
        }

        fn main() -> Int {
            // Phase 1: 100 concurrent pthread send-vs-poll races.
            // A receiver must NEVER observe RecvError while a successful sender publishes.
            let mut i = 0;
            while i < 100 {
                let target = 1000 + i;
                TARGET_VAL.store(target as UInt64, MemoryOrdering.Release);
                SEND_STATUS.store(0, MemoryOrdering.Release);
                let (tx, mut rx) = oneshot<Int>();
                let waker = counted_race_waker();
                let mut cx = Context.from_waker(&waker);
                let raw_tx = Heap.new(tx).into_raw() as *mut Byte;
                let mut handle: PthreadT = 0 as *mut Byte;
                let rc = unsafe {
                    pthread_create(&mut handle as *mut PthreadT, 0 as *const PthreadAttr, send_worker, raw_tx)
                };
                if rc != 0 { return 10; }

                let mut got: Int = -1;
                let mut spins: Int = 0;
                while spins < 2000000 {
                    match rx.poll(&mut cx) {
                        Poll.Pending => {
                            yield_now();
                            spins += 1;
                        }
                        Poll.Ready(Result.Ok(v)) => {
                            got = v;
                            break;
                        }
                        Poll.Ready(Result.Err(_)) => {
                            return 11;
                        }
                    }
                }
                let mut joined: *mut Byte = 0 as *mut Byte;
                if unsafe { pthread_join(handle, &mut joined as *mut *mut Byte) } != 0 { return 12; }
                if got != target { return 13; }
                if SEND_STATUS.load(MemoryOrdering.Acquire) != 1 { return 14; }
                // Consume-once: re-polling after delivery observes closed.
                if !(rx.poll(&mut cx) is Poll.Ready(Result.Err(_))) { return 15; }
                drop(rx);
                drop(waker);
                i += 1;
            }

            // Phase 2: 30 concurrent pthread unsent-sender-drop deliveries.
            // Receiver registers a lock-probing waker, waits on the wake notification
            // (so no other thread contends on the mutex during wake), then observes RecvError.
            let mut j = 0;
            while j < 30 {
                let wakes_before = UNLOCKED_WAKES.load(MemoryOrdering.Acquire);
                let (tx, mut rx) = oneshot<Int>();
                let keep = tx.inner.clone();
                let waker = race_lock_waker(&keep.get().futex);
                let mut cx = Context.from_waker(&waker);
                if !rx.poll(&mut cx).is_pending() { return 20; }
                let raw_tx = Heap.new(tx).into_raw() as *mut Byte;
                let mut handle: PthreadT = 0 as *mut Byte;
                let rc = unsafe {
                    pthread_create(&mut handle as *mut PthreadT, 0 as *const PthreadAttr, drop_worker, raw_tx)
                };
                if rc != 0 { return 21; }

                let mut spins = 0;
                while UNLOCKED_WAKES.load(MemoryOrdering.Acquire) == wakes_before && spins < 2000000 {
                    yield_now();
                    spins += 1;
                }
                let mut joined: *mut Byte = 0 as *mut Byte;
                if unsafe { pthread_join(handle, &mut joined as *mut *mut Byte) } != 0 { return 23; }
                if UNLOCKED_WAKES.load(MemoryOrdering.Acquire) != wakes_before + 1 { return 25; }
                if !(rx.poll(&mut cx) is Poll.Ready(Result.Err(_))) { return 24; }
                drop(rx);
                drop(waker);
                drop(keep);
                j += 1;
            }

            // Phase 3: Unconsumed sent value drops immediately and outside lock on receiver drop.
            let (tx3, rx3) = oneshot<NativeDropPayload>();
            let keep3 = tx3.inner.clone();
            let lock_ptr3 = race_lock_addr(&keep3.get().futex);
            if !(tx3.send(NativeDropPayload { lock_ptr: lock_ptr3 }) is Result.Ok(())) { return 30; }
            if UNLOCKED_PAYLOAD_DROPS.load(MemoryOrdering.Acquire) != 0 { return 31; }
            drop(rx3);
            if UNLOCKED_PAYLOAD_DROPS.load(MemoryOrdering.Acquire) != 1 { return 32; }
            drop(keep3);

            if LOCKED_OBSERVATIONS.load(MemoryOrdering.Acquire) != 0 { return 40; }
            if UNLOCKED_WAKER_DROPS.load(MemoryOrdering.Acquire) == 0 { return 41; }
            73
        }
    "#;
    let module = joined_task::module_with_units(
        "async/channel.vr",
        probe,
        &[
            ("async/channel.vr", ONESHOT),
            (
                "sys/darwin/libsystem.vr",
                "PthreadAttr pthread_create pthread_join sched_yield",
            ),
            ("sys/darwin/thread.vr", "yield_now"),
            (
                "sync/atomic.vr",
                "AtomicU64.new AtomicU64.load AtomicU64.store AtomicU64.fetch_add",
            ),
        ],
    );
    let bytes = verum_vbc::serialize::serialize_module(&module).unwrap();
    let wire = verum_vbc::deserialize::deserialize_module_validated(&bytes).unwrap();
    let out = source_image::execute_module(wire, |_| {});
    assert_eq!(
        out.status.code(),
        Some(73),
        "status={:?} stderr={}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
}
