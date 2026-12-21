#![cfg(target_os = "macos")]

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
