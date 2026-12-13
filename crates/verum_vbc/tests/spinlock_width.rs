//! The four spinlock operations share the same UInt32 cell, including under contention.
#![cfg(feature = "codegen")]

#[path = "support/stdlib_client.rs"]
mod stdlib_client;

use std::sync::{
    Arc,
    atomic::{AtomicU32, Ordering},
    mpsc,
};
use std::time::Duration;
use verum_vbc::{
    Value, VbcModule, deserialize::deserialize_module_validated, interpreter::Interpreter,
    serialize::serialize_module,
};

fn image() -> Arc<VbcModule> {
    let module = stdlib_client::module(
        "intrinsics/runtime/sync.vr spinlock_lock spinlock_try_lock spinlock_unlock spinlock_is_locked",
        r#"
        module app.locks;
        mount core.intrinsics.runtime.sync.{spinlock_lock, spinlock_try_lock, spinlock_unlock, spinlock_is_locked};
        fn acquire(p: *mut UInt32) -> Int { spinlock_lock(p); 1 }
        fn attempt(p: *mut UInt32) -> Int { if spinlock_try_lock(p) { 1 } else { 0 } }
        fn release(p: *mut UInt32) -> Int { spinlock_unlock(p); 0 }
        fn held(p: *mut UInt32) -> Int { if spinlock_is_locked(p) { 1 } else { 0 } }
        "#,
    );
    Arc::new(deserialize_module_validated(&serialize_module(&module).unwrap()).unwrap())
}

fn call(module: &Arc<VbcModule>, entry: &str, address: Value) -> i64 {
    let id = module
        .find_function_by_name(&format!("app.locks.{entry}"))
        .unwrap();
    Interpreter::new(module.clone())
        .execute_function_with_args(id, &[address])
        .unwrap()
        .try_as_i64()
        .unwrap()
}

#[test]
fn lock_unlock_and_reacquire_leave_adjacent_words_untouched() {
    let module = image();
    let words = [0x1234_abcd, 0, 0x9876_5432].map(AtomicU32::new);
    let ptr = Value::from_ptr(words[1].as_ptr());
    let addr = Value::from_i64(words[1].as_ptr() as i64);
    for (take, release) in [(ptr, addr), (addr, ptr)] {
        assert_eq!(call(&module, "held", take), 0);
        assert_eq!(call(&module, "acquire", take), 1);
        assert_eq!(words[1].load(Ordering::Acquire), 1);
        assert_eq!(call(&module, "held", release), 1);
        assert_eq!(call(&module, "attempt", release), 0);
        assert_eq!(call(&module, "release", release), 0);
        assert_eq!(words[1].load(Ordering::Acquire), 0);
        assert_eq!(call(&module, "attempt", take), 1);
        assert_eq!(call(&module, "release", release), 0);
        assert_eq!(words[0].load(Ordering::Relaxed), 0x1234_abcd);
        assert_eq!(words[2].load(Ordering::Relaxed), 0x9876_5432);
    }
}

#[test]
fn zero_first_byte_cannot_bypass_a_held_word() {
    let module = image();
    // The first byte in memory is zero on either endianness.
    let occupied = u32::from_ne_bytes([0, 1, 0, 0]);
    let word = Arc::new(AtomicU32::new(occupied));
    let ptr = Value::from_ptr(word.as_ptr());
    assert_eq!(call(&module, "held", ptr), 1);
    assert_eq!(call(&module, "attempt", ptr), 0);

    let (ready, started) = mpsc::sync_channel(0);
    let (acquired, result) = mpsc::channel();
    let worker = {
        let word = word.clone();
        let module = module.clone();
        std::thread::spawn(move || {
            let entry = module.find_function_by_name("app.locks.acquire").unwrap();
            let mut vm = Interpreter::new(module);
            let ptr = Value::from_ptr(word.as_ptr());
            ready.send(()).unwrap();
            vm.execute_function_with_args(entry, &[ptr]).unwrap();
            acquired.send(word.load(Ordering::Acquire)).unwrap();
        })
    };
    started.recv_timeout(Duration::from_secs(5)).unwrap();
    assert_eq!(
        result.recv_timeout(Duration::from_millis(150)),
        Err(mpsc::RecvTimeoutError::Timeout),
        "acquisition must wait for the entire lock word to become zero"
    );
    assert_eq!(word.load(Ordering::Acquire), occupied);
    call(&module, "release", ptr);
    assert_eq!(result.recv_timeout(Duration::from_secs(5)).unwrap(), 1);
    worker.join().unwrap();
    call(&module, "release", ptr);
    assert_eq!(word.load(Ordering::Acquire), 0);
}

#[test]
fn unaligned_and_short_lock_words_are_rejected_before_touching_storage() {
    let module = image();
    let mut storage = [0_u32; 2];
    let base = storage.as_mut_ptr().cast::<u8>();
    for offset in [1, 4] {
        let pointer = Value::from_ptr(base.wrapping_add(offset));
        for entry in ["acquire", "attempt", "release", "held"] {
            let id = module
                .find_function_by_name(&format!("app.locks.{entry}"))
                .unwrap();
            let mut vm = Interpreter::new(module.clone());
            // The first address is unaligned, the second has only three bytes left.
            vm.state.cbgr_bridge_extents.insert(base.addr(), 7);
            let result = vm.execute_function_with_args(id, &[pointer]);
            vm.state.cbgr_bridge_extents.remove(&base.addr());
            let err = result.unwrap_err();
            assert!(err.to_string().contains("aligned UInt32"), "{err}");
            assert_eq!(storage, [0, 0]);
        }
    }
}
