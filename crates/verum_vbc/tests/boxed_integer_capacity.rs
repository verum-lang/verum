//! Negative and boundary regression tests for T6749:
//! Boxed integer side-table (`BOXED_INTS`, `BOXED_I128S`) must fail closed at
//! capacity without silently wrapping to inline zero or aliasing slot 0.

use std::sync::Arc;

use verum_common::List;
use verum_vbc::{
    Value,
    bytecode::encode_instructions,
    instruction::{BinaryIntOp, BitwiseOp, Instruction, Reg},
    interpreter::{Interpreter, InterpreterError},
    module::{Constant, FunctionDescriptor, FunctionId, VbcModule},
    reset_global_value_tables,
    value::{
        BOXED_INT_INDEX_MASK, BoxedIntegerCapacityGuard, BoxedIntegerTableOverflow, MAX_SMALL_INT,
        MIN_SMALL_INT, ValueTableUsage, admit_boxed_integer_index,
    },
};

fn build_module(
    instructions: &[Instruction],
    constants: &[Constant],
    reg_count: u16,
) -> Arc<VbcModule> {
    let mut module = VbcModule::new("boxed_int_capacity_test".to_string());
    for c in constants {
        module.constants.push(c.clone());
    }
    let name = module.intern_string("main");
    let offset = module.bytecode.len() as u32;
    encode_instructions(instructions, &mut module.bytecode);
    let len = module.bytecode.len() as u32 - offset;
    let mut desc = FunctionDescriptor::new(name);
    desc.id = FunctionId(0);
    desc.bytecode_offset = offset;
    desc.bytecode_length = len;
    desc.register_count = reg_count;
    module.functions.push(desc);
    Arc::new(module)
}

#[test]
fn pure_admission_accepts_last_representable_and_rejects_first_overflow_for_both_widths() {
    for width in [64u8, 128u8] {
        // Small bounded ceiling: indices 0, 1, 2 admitted; index 3 rejected.
        assert_eq!(admit_boxed_integer_index(0, 2, width), Ok(0));
        assert_eq!(admit_boxed_integer_index(2, 2, width), Ok(2));
        assert_eq!(
            admit_boxed_integer_index(3, 2, width),
            Err(BoxedIntegerTableOverflow {
                width_bits: width,
                capacity: 3,
            })
        );

        // Wire ceiling (BOXED_INT_INDEX_MASK) clamps any larger max_index.
        let mask = BOXED_INT_INDEX_MASK as usize;
        assert_eq!(
            admit_boxed_integer_index(mask, u64::MAX, width),
            Ok(BOXED_INT_INDEX_MASK)
        );
        assert_eq!(
            admit_boxed_integer_index(mask + 1, u64::MAX, width),
            Err(BoxedIntegerTableOverflow {
                width_bits: width,
                capacity: mask + 1,
            })
        );
    }
}

#[test]
fn boxed_i64_and_i128_fail_closed_preserving_prior_handles_signedness_and_no_mutation() {
    // Isolate on a fresh thread so thread-local table indices start at 0.
    std::thread::spawn(|| {
        reset_global_value_tables();
        let _guard = BoxedIntegerCapacityGuard::with_max_entries(2, 2);

        // --- 64-bit boxed integers ---
        let w0 = MAX_SMALL_INT + 17;
        let w1 = MIN_SMALL_INT - 99;
        let w2 = i64::MAX - 5;

        let h0 = Value::try_from_i64(w0).expect("slot 0 must succeed");
        let h1 = Value::try_from_i64(w1).expect("last representable slot 1 must succeed");
        assert!(h0.is_boxed_int() && h1.is_boxed_int());
        assert_eq!(ValueTableUsage::current_thread().boxed_i64.entries, 2);

        // First unrepresentable integer fails closed with zero mutation.
        let err = Value::try_from_i64(w2).expect_err("slot 2 must fail closed");
        assert_eq!(
            err,
            BoxedIntegerTableOverflow {
                width_bits: 64,
                capacity: 2,
            }
        );
        assert_eq!(ValueTableUsage::current_thread().boxed_i64.entries, 2);

        // Prior handles remain completely intact; inline ints still work.
        assert_eq!(h0.try_as_i64(), Some(w0));
        assert_eq!(h1.try_as_i64(), Some(w1));
        assert_eq!(Value::try_from_i64(42).unwrap().as_i64(), 42);
        assert_eq!(ValueTableUsage::current_thread().boxed_i64.entries, 2);

        // Infallible constructor MUST panic with explicit diagnostic rather than
        // returning inline 0 or corrupting the value.
        let panic_res = std::panic::catch_unwind(|| Value::from_i64(w2));
        assert!(panic_res.is_err(), "Value::from_i64 must fail closed on overflow");
        assert_eq!(ValueTableUsage::current_thread().boxed_i64.entries, 2);

        // --- 128-bit boxed integers (both signed Int128 and unsigned UInt128) ---
        let s0: i128 = -((1i128 << 120) + 13);
        let u1: u128 = u128::MAX - 7;
        let u2: u128 = (1u128 << 110) + 33;

        let d0 = Value::try_from_i128(s0).expect("i128 slot 0 must succeed");
        let d1 = Value::try_from_u128(u1).expect("u128 last slot 1 must succeed");
        assert!(d0.is_boxed_i128() && d0.boxed_i128_is_signed());
        assert!(d1.is_boxed_i128() && !d1.boxed_i128_is_signed());
        assert_eq!(ValueTableUsage::current_thread().boxed_i128.entries, 2);

        // First unrepresentable 128-bit integer MUST fail closed — never alias slot 0!
        let err128 = Value::try_from_u128(u2).expect_err("i128 slot 2 must fail closed");
        assert_eq!(
            err128,
            BoxedIntegerTableOverflow {
                width_bits: 128,
                capacity: 2,
            }
        );
        assert_eq!(ValueTableUsage::current_thread().boxed_i128.entries, 2);
        assert_eq!(d0.as_i128_raw(), s0 as u128);
        assert!(d0.boxed_i128_is_signed());
        assert_eq!(d1.as_i128_raw(), u1);
        assert!(!d1.boxed_i128_is_signed());

        let panic_128 = std::panic::catch_unwind(|| Value::from_u128(u2));
        assert!(panic_128.is_err(), "Value::from_u128 must fail closed on overflow");
        assert_eq!(ValueTableUsage::current_thread().boxed_i128.entries, 2);

        reset_global_value_tables();
    })
    .join()
    .expect("test thread panicked");
}

#[test]
fn interpreter_cached_word_path_and_uncached_arith_paths_have_fail_closed_parity() {
    std::thread::spawn(|| {
        // Case 1: Cached `set_word` path (Shl) vs uncached `AddI` path on i64 overflow.
        reset_global_value_tables();
        {
            // Capacity = 1 boxed i64:
            //   r0 = 1, r1 = 50 -> Shl r2 = 1 << 50 (occupies slot 0, cached in word_results)
            //   Shl r3 = 1 << 50 (cache HIT in word_results -> succeeds without new slot!)
            //   r4 = 51 -> Shl r5 = 1 << 51 (cache MISS, slot 1 > cap 1 -> OutOfMemory!)
            let _guard = BoxedIntegerCapacityGuard::with_max_entries(1, 1);
            let prog_cached = build_module(
                &[
                    Instruction::LoadI { dst: Reg(0), value: 1 },
                    Instruction::LoadI { dst: Reg(1), value: 50 },
                    Instruction::Bitwise { op: BitwiseOp::Shl, dst: Reg(2), a: Reg(0), b: Reg(1) },
                    Instruction::Bitwise { op: BitwiseOp::Shl, dst: Reg(3), a: Reg(0), b: Reg(1) },
                    Instruction::LoadI { dst: Reg(4), value: 51 },
                    Instruction::LoadI { dst: Reg(5), value: 777 },
                    Instruction::Bitwise { op: BitwiseOp::Shl, dst: Reg(5), a: Reg(0), b: Reg(4) },
                    Instruction::Ret { value: Reg(5) },
                ],
                &[],
                6,
            );
            let mut interp = Interpreter::new(prog_cached);
            let err = interp
                .execute_function(FunctionId(0))
                .expect_err("cached set_word path must fail closed at capacity");
            assert!(
                matches!(err, InterpreterError::OutOfMemory { requested: 8, available: 0 }),
                "expected OutOfMemory, got {err:?}"
            );
            // Table not mutated beyond capacity, prior register values intact, dst preserved.
            assert_eq!(ValueTableUsage::current_thread().boxed_i64.entries, 1);
            assert_eq!(interp.state.get_reg(Reg(2)).as_i64(), 1i64 << 50);
            assert_eq!(interp.state.get_reg(Reg(3)).as_i64(), 1i64 << 50);
            assert_eq!(interp.state.get_reg(Reg(5)).as_i64(), 777);
        }

        // Case 2: Uncached `AddI` path (MAX_SMALL_INT + 1 -> slot 0, then + 1 -> OutOfMemory).
        reset_global_value_tables();
        {
            let _guard = BoxedIntegerCapacityGuard::with_max_entries(1, 1);
            let prog_uncached = build_module(
                &[
                    Instruction::LoadI { dst: Reg(0), value: MAX_SMALL_INT },
                    Instruction::LoadI { dst: Reg(1), value: 1 },
                    Instruction::BinaryI { op: BinaryIntOp::Add, dst: Reg(2), a: Reg(0), b: Reg(1) },
                    Instruction::LoadI { dst: Reg(3), value: 999 },
                    Instruction::BinaryI { op: BinaryIntOp::Add, dst: Reg(3), a: Reg(2), b: Reg(1) },
                    Instruction::Ret { value: Reg(3) },
                ],
                &[],
                4,
            );
            let mut interp = Interpreter::new(prog_uncached);
            let err = interp
                .execute_function(FunctionId(0))
                .expect_err("uncached AddI path must fail closed at capacity");
            assert!(
                matches!(err, InterpreterError::OutOfMemory { requested: 8, available: 0 }),
                "expected OutOfMemory, got {err:?}"
            );
            assert_eq!(ValueTableUsage::current_thread().boxed_i64.entries, 1);
            assert_eq!(interp.state.get_reg(Reg(2)).as_i64(), MAX_SMALL_INT + 1);
            assert_eq!(interp.state.get_reg(Reg(3)).as_i64(), 999);
        }

        // Case 3: LoadK Constant::Int128 + AddI on boxed 128-bit integers fails closed.
        reset_global_value_tables();
        {
            let _guard = BoxedIntegerCapacityGuard::with_max_entries(2, 1);
            let v0: u128 = (1u128 << 100) + 5;
            let v1: u128 = (1u128 << 100) + 9;
            let prog_i128 = build_module(
                &[
                    Instruction::LoadK { dst: Reg(0), const_id: 0 },
                    Instruction::LoadI { dst: Reg(1), value: 123 },
                    Instruction::LoadK { dst: Reg(1), const_id: 1 },
                    Instruction::Ret { value: Reg(1) },
                ],
                &[
                    Constant::Int128 { raw: v0, signed: false },
                    Constant::Int128 { raw: v1, signed: true },
                ],
                2,
            );
            let mut interp = Interpreter::new(prog_i128);
            let err = interp
                .execute_function(FunctionId(0))
                .expect_err("boxed i128 LoadK must fail closed at capacity");
            let expected_bytes = std::mem::size_of::<(u128, bool)>();
            assert!(
                matches!(err, InterpreterError::OutOfMemory { requested, available: 0 } if requested == expected_bytes),
                "expected {expected_bytes}-byte OutOfMemory, got {err:?}"
            );
            assert_eq!(ValueTableUsage::current_thread().boxed_i128.entries, 1);
            assert_eq!(interp.state.get_reg(Reg(0)).as_i128_raw(), v0);
            assert!(!interp.state.get_reg(Reg(0)).boxed_i128_is_signed());
            assert_eq!(interp.state.get_reg(Reg(1)).as_i64(), 123);
        }

        // Case 4: Replay across two independent VM instances preserves independent indices.
        reset_global_value_tables();
        {
            let _guard = BoxedIntegerCapacityGuard::with_max_entries(4, 2);
            let prog = build_module(
                &[
                    Instruction::LoadI { dst: Reg(0), value: 1 },
                    Instruction::LoadI { dst: Reg(1), value: 52 },
                    Instruction::Bitwise { op: BitwiseOp::Shl, dst: Reg(2), a: Reg(0), b: Reg(1) },
                    Instruction::Ret { value: Reg(2) },
                ],
                &[],
                3,
            );
            let mut vm1 = Interpreter::new(Arc::clone(&prog));
            let r1 = vm1.execute_function(FunctionId(0)).unwrap();
            let mut vm2 = Interpreter::new(prog);
            let r2 = vm2.execute_function(FunctionId(0)).unwrap();
            assert_eq!(r1.as_i64(), 1i64 << 52);
            assert_eq!(r2.as_i64(), 1i64 << 52);
            assert_ne!(r1.to_bits(), r2.to_bits(), "independent VMs must hold independent indices");
            assert_eq!(ValueTableUsage::current_thread().boxed_i64.entries, 2);
        }

        // Ensure zero residual leaks in this test thread.
        let mut leftovers = List::new();
        leftovers.push(ValueTableUsage::current_thread().boxed_i64.entries);
        reset_global_value_tables();
        assert_eq!(ValueTableUsage::current_thread().boxed_i64.entries, 0);
        assert_eq!(leftovers[0], 2);
    })
    .join()
    .expect("test thread panicked");
}

#[test]
fn literal_loads_share_a_limit_and_publish_only_after_admission() {
    use Instruction::{LoadI, LoadK, Ret};

    for miss in [
        LoadI {
            dst: Reg(2),
            value: MIN_SMALL_INT - 1,
        },
        LoadK {
            dst: Reg(2),
            const_id: 1,
        },
    ] {
        let program = build_module(
            &[
                LoadK {
                    dst: Reg(0),
                    const_id: 0,
                },
                // The table is now full. A validated cache hit and an inline
                // write still succeed before the second wide value is needed.
                LoadK {
                    dst: Reg(1),
                    const_id: 0,
                },
                LoadI {
                    dst: Reg(2),
                    value: MAX_SMALL_INT,
                },
                miss,
                Ret { value: Reg(2) },
            ],
            &[
                Constant::Int(MAX_SMALL_INT + 1),
                Constant::Int(MIN_SMALL_INT - 1),
            ],
            3,
        );
        let mut vm = Interpreter::new(program);
        let before = ValueTableUsage::current_thread();
        let first = {
            let _guard = BoxedIntegerCapacityGuard::with_max_entries(
                before.boxed_i64.entries as u64 + 1,
                before.boxed_i128.entries as u64,
            );
            assert!(matches!(
                vm.execute_function(FunctionId(0)),
                Err(InterpreterError::OutOfMemory {
                    requested: 8,
                    available: 0
                })
            ));
            assert_eq!(vm.state.global_instruction_count, 4);
            assert_eq!(
                ValueTableUsage::current_thread().boxed_i64.entries,
                before.boxed_i64.entries + 1
            );
            let first = vm.state.get_reg(Reg(0));
            assert_eq!(first.try_as_i64(), Some(MAX_SMALL_INT + 1));
            assert_eq!(vm.state.get_reg(Reg(1)).to_bits(), first.to_bits());
            assert_eq!(vm.state.get_reg(Reg(2)).try_as_i64(), Some(MAX_SMALL_INT));
            assert_eq!(vm.state.literal_cache.len(), 1);
            assert_eq!(
                vm.state.literal_cache[0].unwrap().to_bits(),
                first.to_bits()
            );
            first
        };
        vm.reset();
        let second = vm.execute_function(FunctionId(0)).unwrap();
        assert_eq!(second.try_as_i64(), Some(MIN_SMALL_INT - 1));
        assert_eq!(first.try_as_i64(), Some(MAX_SMALL_INT + 1));
    }
}
