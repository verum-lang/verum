//! Regression tests for T0829:
//! 1. Thread-local NaN-boxed Value side tables (`BOXED_INTS`, `BOXED_I128S`,
//!    `THIN_REFS`, `FAT_REFS`) remain completely isolated when sibling threads
//!    repeatedly call `reset_global_value_tables()`.
//! 2. `store_referent` (`DerefMut`) through a `FatRef` respects element stride
//!    (`reserved == 1` writes exactly 1 byte without clobbering adjacent canary
//!    bytes), rejects 0-length / read-only / freed slices, and preserves CBGR
//!    safety.

use std::sync::{
    Arc, Barrier,
    atomic::{AtomicBool, Ordering},
};
use std::thread;

use verum_common::List;
use verum_vbc::{
    Capabilities, FatRef, ThinRef, Value,
    instruction::{Instruction, Reg},
    interpreter::{Interpreter, InterpreterError, InterpreterState},
    module::{FunctionDescriptor, FunctionId, VbcModule},
    reset_global_value_tables,
};

#[test]
fn concurrent_reset_does_not_corrupt_sibling_thin_and_fat_refs() {
    const WORKER_THREADS: usize = 6;
    const RESET_THREADS: usize = 4;
    const ITERATIONS: usize = 4_000;

    let start = Arc::new(Barrier::new(WORKER_THREADS + RESET_THREADS));
    let done = Arc::new(AtomicBool::new(false));
    let mut workers = List::new();
    let mut resetters = List::new();

    for tid in 0..WORKER_THREADS {
        let start = Arc::clone(&start);
        workers.push(thread::spawn(move || {
            start.wait();
            let mut backing: [u64; 16] = [0; 16];
            let mut thin_vals = List::new();
            let mut fat_vals = List::new();
            let mut i64_vals = List::new();
            let mut i128_vals = List::new();

            for i in 0..ITERATIONS {
                let slot = i % backing.len();
                let ptr = (&mut backing[slot] as *mut u64).cast::<u8>();
                let gen_tag = ((tid as u32) << 16) ^ (i as u32) | 1;
                let thin = ThinRef::new(ptr, gen_tag, 7, Capabilities::MUT_EXCLUSIVE);
                let mut fat = FatRef::slice(ptr, gen_tag, 7, Capabilities::MUT_EXCLUSIVE, 8);
                fat.reserved = 1;

                let big_i64 = (1i64 << 55) + ((tid as i64) << 20) + i as i64;
                let big_u128 = (u128::from(u64::MAX) << 64) | ((tid as u128) << 32) | i as u128;

                let v_thin = Value::from_thin_ref(thin);
                let v_fat = Value::from_fat_ref(fat);
                let v_i64 = Value::from_i64(big_i64);
                let v_i128 = Value::from_i128_raw_signed(big_u128, false);

                thin_vals.push((v_thin, ptr, gen_tag));
                fat_vals.push((v_fat, ptr, gen_tag));
                i64_vals.push((v_i64, big_i64));
                i128_vals.push((v_i128, big_u128));

                if i % 64 == 0 {
                    for &(v, expected_ptr, expected_gen) in &thin_vals {
                        let got = v.try_as_thin_ref().expect("sibling reset must not drop ThinRef");
                        assert_eq!(got.ptr, expected_ptr);
                        assert_eq!(got.generation, expected_gen);
                    }
                    for &(v, expected_ptr, expected_gen) in &fat_vals {
                        let got = v.try_as_fat_ref().expect("sibling reset must not drop FatRef");
                        assert_eq!(got.ptr(), expected_ptr);
                        assert_eq!(got.generation(), expected_gen);
                        assert_eq!(got.reserved, 1);
                    }
                    for &(v, expected) in &i64_vals {
                        assert_eq!(v.as_i64(), expected);
                    }
                    for &(v, expected) in &i128_vals {
                        assert_eq!(v.as_i128_raw(), expected);
                        assert!(!v.boxed_i128_is_signed());
                    }
                }
            }

            // Final verification before cleaning up this thread's own tables.
            for &(v, expected_ptr, expected_gen) in &thin_vals {
                let got = v.try_as_thin_ref().expect("ThinRef intact at end of worker");
                assert_eq!(got.ptr, expected_ptr);
                assert_eq!(got.generation, expected_gen);
            }
            for &(v, expected_ptr, expected_gen) in &fat_vals {
                let got = v.try_as_fat_ref().expect("FatRef intact at end of worker");
                assert_eq!(got.ptr(), expected_ptr);
                assert_eq!(got.generation(), expected_gen);
            }
            reset_global_value_tables();
            // After THIS thread resets its own tables, its old handles are gone.
            assert!(thin_vals[0].0.try_as_thin_ref().is_none());
            assert!(fat_vals[0].0.try_as_fat_ref().is_none());
        }));
    }

    for _ in 0..RESET_THREADS {
        let start = Arc::clone(&start);
        let done = Arc::clone(&done);
        resetters.push(thread::spawn(move || {
            start.wait();
            while !done.load(Ordering::Relaxed) {
                let _ = Value::from_i64(i64::MAX - 7);
                let mut byte = 0u8;
                let _ = Value::from_thin_ref(ThinRef::new(
                    &mut byte as *mut u8,
                    1,
                    0,
                    Capabilities::READ_ONLY,
                ));
                reset_global_value_tables();
                thread::yield_now();
            }
        }));
    }

    for h in workers {
        h.join().expect("worker thread panicked under concurrent resets");
    }
    done.store(true, Ordering::Relaxed);
    for h in resetters {
        h.join().expect("resetter thread panicked");
    }
}

fn run_deref_mut(fat_ref: FatRef, stored: Value) -> Result<Value, InterpreterError> {
    let mut module = VbcModule::new("fat_ref_store_test".into());
    let name = module.intern_string("main");
    let mut func = FunctionDescriptor::new(name);
    func.id = FunctionId(0);
    func.register_count = 4;
    let body = vec![
        Instruction::DerefMut {
            ref_reg: Reg(0),
            value: Reg(1),
        },
        Instruction::LoadUnit { dst: Reg(2) },
        Instruction::Ret { value: Reg(2) },
    ];
    let offset = module.bytecode.len() as u32;
    for instr in &body {
        verum_vbc::bytecode::encode_instruction(instr, &mut module.bytecode);
    }
    func.bytecode_offset = offset;
    func.bytecode_length = (module.bytecode.len() as u32) - offset;
    func.instructions = Some(body);
    module.add_function(func);

    let mut interp = Interpreter::new(Arc::new(module));
    let _ = InterpreterState::new; // ensure state import stays linked
    let fat_val = Value::from_fat_ref(fat_ref);
    interp.execute_function_with_args(FunctionId(0), &[fat_val, stored])
}

#[test]
fn store_referent_fat_ref_packed_byte_no_overflow_and_negative_controls() {
    reset_global_value_tables();

    // Positive: 1-byte packed [Byte; 1] slice (reserved == 1) writes ONLY byte 0
    // and leaves trailing sentinel bytes [1..16] completely untouched.
    let mut buf = [0xAAu8; 16];
    let mut fat_byte = FatRef::slice(
        buf.as_mut_ptr(),
        1,
        0,
        Capabilities::MUT_EXCLUSIVE,
        1,
    );
    fat_byte.reserved = 1;
    run_deref_mut(fat_byte, Value::from_i64(0x5A)).expect("writable 1-byte packed slice succeeds");
    assert_eq!(buf[0], 0x5A);
    assert!(
        buf[1..].iter().all(|&b| b == 0xAA),
        "writing to a 1-byte packed FatRef must not overflow adjacent bytes: {:?}",
        &buf[..8]
    );

    // Negative 1: 0-length FatRef must be rejected (never write 8 bytes out of bounds).
    let mut guard = [0xBBu8; 16];
    let mut zero_len = FatRef::slice(
        guard.as_mut_ptr(),
        1,
        0,
        Capabilities::MUT_EXCLUSIVE,
        0,
    );
    zero_len.reserved = 1;
    let err = run_deref_mut(zero_len, Value::from_i64(0x11))
        .expect_err("0-length FatRef write must fail");
    assert!(
        matches!(err, InterpreterError::IndexOutOfBounds { index: 0, length: 0 }),
        "expected IndexOutOfBounds, got {err:?}"
    );
    assert!(guard.iter().all(|&b| b == 0xBB));

    // Negative 2: read-only FatRef (lacking WRITE capability) must be rejected.
    let mut ro_guard = [0xCCu8; 16];
    let mut read_only = FatRef::slice(
        ro_guard.as_mut_ptr(),
        1,
        0,
        Capabilities::READ_ONLY,
        1,
    );
    read_only.reserved = 1;
    let err = run_deref_mut(read_only, Value::from_i64(0x22))
        .expect_err("read-only FatRef write must fail");
    assert!(
        matches!(err, InterpreterError::CapabilityDenied { .. }),
        "expected CapabilityDenied, got {err:?}"
    );
    assert!(ro_guard.iter().all(|&b| b == 0xCC));

    // Negative 3: null FatRef must be rejected.
    let null_fat = FatRef::slice(
        std::ptr::null_mut(),
        1,
        0,
        Capabilities::MUT_EXCLUSIVE,
        1,
    );
    let err = run_deref_mut(null_fat, Value::from_i64(0x33))
        .expect_err("null FatRef write must fail");
    assert!(
        matches!(
            err,
            InterpreterError::NullPointer | InterpreterError::NullPointerAt { .. }
        ),
        "expected NullPointer/NullPointerAt, got {err:?}"
    );

    reset_global_value_tables();
}
