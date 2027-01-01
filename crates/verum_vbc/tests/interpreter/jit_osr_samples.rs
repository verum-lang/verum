//! T6652. A clean loop exit resumes the same frame, while a division fault
//! restores the same loop at its failing instruction.
use super::*;

#[test]
fn bounded_rows_keep_existing_sites_and_reconcile_overflow() {
    let mut samples = OsrSamples::default();
    for pc in 0..MAX_ROWS as u32 {
        samples.record(FunctionId(0), pc, 5000, Exit::Clean);
    }
    samples.record(FunctionId(0), 0, 5000, Exit::Clean);
    samples.record(FunctionId(1), 0, 5000, Exit::Clean);
    samples.record(FunctionId(0), 0, 4000, Exit::Deoptimized);
    samples.record(FunctionId(1), 0, 0, Exit::EntryGuard);
    assert_eq!(samples.rows().count(), MAX_ROWS);
    assert_eq!(samples.rows().next().unwrap().exits.clean, 2);
    assert_eq!(
        samples.unattributed(),
        OsrExits {
            clean: 1,
            deoptimized: 1,
            entry_guards: 1
        }
    );
    assert_eq!(
        samples.totals(),
        OsrExits {
            clean: MAX_ROWS as u64 + 2,
            deoptimized: 1,
            entry_guards: 1
        }
    );
}

#[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "linux", target_os = "macos", target_os = "freebsd", target_os = "windows")
))]
mod live {
    use super::*;
    use crate::{
        Value,
        bytecode::{decode_instruction, encode_instructions_with_fixup},
        instruction::{BinaryIntOp, CompareOp, Instruction as I, Reg, UnaryIntOp},
        interpreter::{Interpreter, InterpreterConfig, InterpreterError, InterpreterImage},
        jit::JitPolicy,
        module::{FunctionDescriptor, ParamDescriptor, VbcModule},
        typed_facts::TypedExecutionFacts,
        types::{TypeId, TypeRef},
        value::{BoxedIntegerCapacityGuard, MIN_SMALL_INT, ValueTableUsage},
    };

    const SCALAR: FunctionId = FunctionId(0);
    const LOOP: FunctionId = FunctionId(1);

    fn machine() -> Interpreter {
        let mut module = VbcModule::new("osr_samples".into());
        let mut scalar = FunctionDescriptor::new(module.intern_string("answer"));
        scalar.id = SCALAR;
        scalar.register_count = 1;
        scalar.return_type = TypeRef::Concrete(TypeId::INT);
        scalar.bytecode_length = encode_instructions_with_fixup(
            &[
                I::LoadI {
                    dst: Reg(0),
                    value: 42,
                },
                I::Ret { value: Reg(0) },
            ],
            &mut module.bytecode,
        ) as u32;
        module.add_function(scalar);

        let mut f = FunctionDescriptor::new(module.intern_string("divide_loop"));
        f.id = LOOP;
        f.bytecode_offset = module.bytecode.len() as u32;
        f.register_count = 5;
        f.return_type = TypeRef::Concrete(TypeId::INT);
        for name in ["limit", "seed", "divisor"] {
            f.params.push(ParamDescriptor {
                name: module.intern_string(name),
                type_ref: TypeRef::Concrete(TypeId::INT),
                ..Default::default()
            });
        }
        // The allocation rules out whole-frame native execution.
        let body = [
            I::LoadI {
                dst: Reg(3),
                value: 0,
            },
            I::NewList {
                dst: Reg(4),
                capacity_hint: 0,
            },
            I::JmpCmp {
                op: CompareOp::Ge,
                a: Reg(3),
                b: Reg(0),
                offset: 4,
            },
            I::BinaryI {
                op: BinaryIntOp::Div,
                dst: Reg(1),
                a: Reg(1),
                b: Reg(2),
            },
            I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: Reg(3),
                src: Reg(3),
            },
            I::Jmp { offset: -3 },
            I::Ret { value: Reg(1) },
        ];
        f.bytecode_length = encode_instructions_with_fixup(&body, &mut module.bytecode) as u32;
        module.add_function(f);
        module.header.function_table_count = 2;
        module.typed_facts = TypedExecutionFacts::derive_for_module(&module);
        InterpreterImage::from_linked(module.into())
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy: JitPolicy::AllowNative,
                timeout_ms: 0,
                max_instructions: 0,
                count_instructions: false,
                ..Default::default()
            })
            .unwrap()
    }

    #[test]
    fn actual_resume_pc_distinguishes_a_clean_loop_a_fault_and_a_function_return() {
        let mut vm = machine();
        // Decode the tested wire independently of the OSR plan.
        let module = &vm.state.module;
        let f = module.get_function(LOOP).unwrap();
        let body = &module.bytecode[f.bytecode_offset as usize..];
        let mut pos = 0;
        let pcs: [u32; 7] = std::array::from_fn(|_| {
            let pc = pos as u32;
            decode_instruction(body, &mut pos).unwrap();
            pc
        });
        assert_eq!(pos, f.bytecode_length as usize);
        assert_eq!(vm.execute_function(SCALAR).unwrap().try_as_i64(), Some(42));
        let cache = vm.state.baseline_jit().unwrap();
        let whole = LiveFrameExits {
            returned: 1,
            deoptimized: 0,
        };
        assert_eq!(cache.whole_function_exits(), Some(whole));
        assert_eq!(cache.osr_samples().rows().count(), 0);
        for _ in 0..2 {
            let args = [3, 64, 2].map(Value::from_i64);
            let value = vm.execute_function_with_args(LOOP, &args).unwrap();
            assert_eq!(value.try_as_i64(), Some(8));
        }
        let args = [3, 64, 0].map(Value::from_i64);
        assert!(matches!(
            vm.execute_function_with_args(LOOP, &args),
            Err(InterpreterError::DivisionByZero)
        ));
        let cache = vm.state.baseline_jit().unwrap();
        assert_eq!(cache.whole_function_exits(), Some(whole));
        assert_eq!(
            cache.function_exit_breakdown(),
            Some(FunctionExitBreakdown {
                ordinary: whole,
                ..Default::default()
            })
        );
        assert_eq!(
            cache.live_frame_exits(),
            LiveFrameExits {
                returned: 3,
                deoptimized: 1
            }
        );
        let mut rows = cache.osr_samples().rows();
        for (exit_pc, clean, deoptimized) in [(pcs[3], 0, 1), (pcs[6], 2, 0)] {
            assert_eq!(
                rows.next(),
                Some(OsrSample {
                    function_id: LOOP,
                    entry_pc: pcs[2],
                    exit_pc,
                    exits: OsrExits {
                        clean,
                        deoptimized,
                        entry_guards: 0
                    },
                })
            );
        }
        assert_eq!(rows.next(), None);
        assert_eq!(cache.osr_samples().unattributed(), OsrExits::default());
    }

    #[test]
    fn reader_breakdown_declines_inconsistent_or_saturated_ledgers() {
        let mut vm = machine();
        let cache = vm.state.baseline_jit.as_mut().unwrap();
        cache.reader_publications.windows = 1;
        assert_eq!(cache.function_exit_breakdown(), None);
        cache.exits.returned = 1;
        assert_eq!(cache.function_exit_breakdown().unwrap().readers, 1);
        cache.reader_publications.pair_second = 1;
        assert_eq!(cache.function_exit_breakdown(), None);
        cache.reader_publications.pair_second = 0;
        cache.exits.returned = u64::MAX;
        assert_eq!(cache.function_exit_breakdown(), None);
    }

    #[test]
    fn failed_boxing_does_not_publish_an_osr_exit() {
        let mut vm = machine();
        let args = [1, 64, 2].map(Value::from_i64);
        assert_eq!(
            vm.execute_function_with_args(LOOP, &args)
                .unwrap()
                .try_as_i64(),
            Some(32)
        );
        let cache = vm.state.baseline_jit().unwrap();
        let before = cache.osr_samples().totals();
        assert_eq!(before.clean, 1);
        let combined = cache.live_frame_exits();
        // Both inputs fit inline. Their quotient needs a new boxed integer
        // when the verified exit restores r1.
        let args = [1, MIN_SMALL_INT, -1].map(Value::from_i64);
        let usage = ValueTableUsage::current_thread();
        let _guard = BoxedIntegerCapacityGuard::with_max_entries(
            usage.boxed_i64.entries as u64,
            usage.boxed_i128.entries as u64,
        );
        assert!(matches!(
            vm.execute_function_with_args(LOOP, &args),
            Err(InterpreterError::OutOfMemory { .. })
        ));
        let cache = vm.state.baseline_jit().unwrap();
        assert_eq!(cache.osr_samples().totals(), before);
        assert_eq!(cache.live_frame_exits(), combined);
    }
}

#[test]
fn bounded_admissions_keep_relative_pc_and_do_not_pollute_exits() {
    let mut samples = OsrSamples::default();
    for i in 0..=MAX_ROWS {
        samples.reject_body(
            FunctionId(i as u32),
            1,
            false,
            &crate::jit::verify::JitRejectReason::CalleeDepthExceeded {
                pc: 9,
                callee: FunctionId(7),
            },
        );
    }
    samples.reject_body(
        FunctionId(0),
        1,
        false,
        &crate::jit::verify::JitRejectReason::CalleeDepthExceeded {
            pc: 9,
            callee: FunctionId(7),
        },
    );
    assert_eq!(samples.admissions().count(), MAX_ROWS);
    let first = samples.admissions().next().unwrap();
    assert_eq!(first.function_id, FunctionId(0));
    assert_eq!(first.outcome, "depth_deferred");
    assert_eq!(first.pc, Some(9));
    assert_eq!(first.attempts, 2);
    assert_eq!(samples.admission_losses(), 1);
    assert_eq!(samples.totals(), OsrExits::default());
}

#[test]
fn bounded_loop_scan_counts_losses_and_discards_successful_candidates() {
    let mut scan = LoopScan::default();
    for pc in 0..65 {
        scan.begin(pc);
        scan.stage("scan_live_inputs", None);
        scan.finish(pc == 0);
    }
    scan.note(None, "scan_invalid_target", Some(99));
    let mut samples = OsrSamples::default();
    samples.record_scan(FunctionId(7), false, scan);
    assert_eq!(samples.admissions().count(), 64);
    assert_eq!(samples.admission_losses(), 1);
    assert!(samples.admissions().all(|row| row.header_pc.is_some_and(|pc| pc > 0)));
    assert_eq!(samples.totals(), OsrExits::default());
}
