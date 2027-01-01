//! A caller may still need the second element after reusing the call result
//! register. A second binding can also outlive the caller's own typed drop.
use super::*;
use verum_vbc::instruction::BinaryIntOp;

const READ: FunctionId = ID;
const ALIAS: FunctionId = FunctionId(1);
const COPY: FunctionId = FunctionId(2);
const MAKE: FunctionId = FunctionId(3);
const BORROW: FunctionId = FunctionId(4);

fn readers() -> [Interpreter; 3] {
    let mut module = VbcModule::new("returned_reads".into());
    let mut define = |id: FunctionId, name: &str, code: &[I]| {
        let mut f = FunctionDescriptor::new(module.intern_string(name));
        f.id = id;
        for param in ["x", "y"] {
            f.params.push(ParamDescriptor {
                name: module.intern_string(param),
                type_ref: TypeRef::Concrete(TypeId::INT),
                ..Default::default()
            });
        }
        f.register_count = 7;
        f.return_type = if id == READ || id == BORROW {
            TypeRef::Concrete(TypeId::INT)
        } else {
            array_type()
        };
        f.bytecode_offset = module.bytecode.len() as u32;
        encode_instructions_with_fixup(code, &mut module.bytecode);
        f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
        assert_eq!(module.add_function(f), id);
    };
    let output = Reg(2);
    let binding = Reg(3);
    let saved = Reg(6);
    for (id, name) in [(READ, "difference"), (ALIAS, "alias"), (COPY, "copy")] {
        let mut code = List::from_iter([
            I::Call {
                dst: output,
                func_id: MAKE.0,
                args: RegRange::new(Reg(0), 2),
            },
            I::Mov {
                dst: binding,
                src: output,
            },
            I::LoadI {
                dst: output,
                value: 0,
            },
            I::GetE {
                dst: Reg(4),
                arr: binding,
                idx: output,
            },
            I::LoadI {
                dst: output,
                value: 1,
            },
        ]);
        let retire = || I::DropTyped {
            src: binding,
            type_ref: array_type(),
        };
        if id == ALIAS {
            code.extend([
                I::Mov {
                    dst: saved,
                    src: binding,
                },
                retire(),
            ]);
        } else if id == COPY {
            code.extend([
                I::CloneTyped {
                    dst: saved,
                    src: binding,
                    type_ref: array_type(),
                },
                // The clone must retain y when the original changes to [x,x].
                I::SetE {
                    arr: binding,
                    idx: output,
                    value: Reg(4),
                },
                retire(),
            ]);
        }
        code.extend([
            I::GetE {
                dst: Reg(5),
                arr: if id == READ { binding } else { saved },
                idx: output,
            },
            I::BinaryI {
                op: BinaryIntOp::Sub,
                dst: Reg(5),
                a: Reg(4),
                b: Reg(5),
            },
        ]);
        if id == READ {
            code.extend([retire(), I::Ret { value: Reg(5) }]);
        } else {
            code.extend([
                I::SetE {
                    arr: saved,
                    idx: output,
                    value: Reg(5),
                },
                I::Ret { value: saved },
            ]);
        }
        define(id, name, &code);
    }
    define(
        MAKE,
        "make",
        &[
            I::NewList {
                dst: output,
                capacity_hint: 2,
            },
            I::ListPush {
                list: output,
                val: Reg(0),
            },
            I::ListPush {
                list: output,
                val: Reg(1),
            },
            I::Mov {
                dst: binding,
                src: output,
            },
            I::Mov {
                dst: saved,
                src: binding,
            },
            I::Ret { value: saved },
        ],
    );
    // Use x both as the first element and as the index. A call with
    // x = 2 must fault only after the caller can pay for GetE.
    define(
        BORROW,
        "borrow",
        &[
            I::Call {
                dst: output,
                func_id: MAKE.0,
                args: RegRange::new(Reg(0), 2),
            },
            I::Mov {
                dst: binding,
                src: output,
            },
            I::LoadI {
                dst: Reg(4),
                value: -31,
            },
            I::LoadI {
                dst: saved,
                value: -17,
            },
            I::Ref {
                dst: saved,
                src: binding,
            },
            I::GetE {
                dst: Reg(4),
                arr: saved,
                idx: Reg(0),
            },
            I::DropTyped {
                src: binding,
                type_ref: array_type(),
            },
            I::Ret { value: Reg(4) },
        ],
    );
    module_machines(module)
}

fn check_pair(vm: &Interpreter, pair: Value, x: i64, y: i64) {
    let data = backing_of(vm, pair, 2);
    assert!(vm.state.heap.get_object(data).is_some());
    assert_eq!(
        vm.state.list_elements(pair).unwrap().as_slice(),
        &[Value::from_i64(x), Value::from_i64(y)]
    );
}

#[test]
fn both_reads_and_escaped_results_survive_repeated_frame_reuse() {
    for (image, mut vm) in readers().into_iter().enumerate() {
        vm.state.config.cbgr_enabled = true;
        let mut escaped = List::new();
        for (x, y) in [(41, 7), (-8, 11), (0, -2)] {
            let args = [Value::from_i64(x), Value::from_i64(y)];
            for id in [ALIAS, COPY] {
                let value = vm.execute_function_with_args(id, &args).unwrap();
                escaped.push((value, x, x - y));
            }
            let live = vm.state.heap.allocated();
            let diff = vm.execute_function_with_args(READ, &args).unwrap();
            assert_eq!(diff.try_as_i64(), Some(x - y));
            if image != 0 {
                assert_eq!(vm.state.heap.allocated(), live);
            }
            for &(value, first, second) in &escaped {
                check_pair(&vm, value, first, second);
            }
        }
    }
}

#[test]
fn stopping_between_reads_preserves_the_exposed_owner_across_resume() {
    for mut vm in readers() {
        vm.state.config.cbgr_enabled = true;
        let args = [Value::from_i64(13), Value::from_i64(21)];
        vm.execute_function_with_args(READ, &args).unwrap();
        let mut previous = None;
        for _ in 0..2 {
            // Call, six producer instructions, Mov, LoadI, GetE, LoadI.
            let limit = vm.state.global_instruction_count + 11;
            vm.state.config.max_instructions = limit;
            let stop = vm.execute_function_with_args(READ, &args);
            assert!(
                matches!(stop, Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1)
            );
            let slot = 3;
            if let Some((generation, epoch)) = previous {
                assert!(!vm.state.registers.validate_ref(slot, generation, epoch));
            }
            previous = Some(vm.state.registers.get_generation_epoch(slot));
            let owner = vm.state.get_reg(Reg(3));
            assert_eq!(vm.state.get_reg(Reg(4)).try_as_i64(), Some(13));
            check_pair(&vm, owner, 13, 21);
            vm.state.config.max_instructions = 0;
            assert_eq!(vm.state.global_instruction_count, limit + 1);
            let result = dispatch_loop_table(&mut vm.state).unwrap();
            assert_eq!(result.try_as_i64(), Some(-8));
            check_pair(&vm, owner, 13, 21);
        }
    }
}

// The caller pays for Call (1), then MAKE for its six operations (2..7).
// On return, the caller pays for Mov (8), both sentinels (9..10), Ref (11),
// GetE (12), DropTyped (13) and Ret (14). A refused step advances only
// the attempted instruction counter. Resumption retries its original PC.
#[test]
fn returned_loan_stops_before_each_effect_and_resumes_exactly_once() {
    use verum_vbc::bytecode::decode_instruction;

    for mut vm in readers() {
        vm.state.config.cbgr_enabled = true;
        let args = [Value::from_i64(1), Value::from_i64(23)];
        for counted in [false, true] {
            vm.state.config.count_instructions = counted;
            for cut in [6, 7, 10, 11, 12] {
                let start = vm.state.global_instruction_count;
                let refs = vm.state.stats.cbgr_stats.tier0_refs;
                let executed = vm.state.stats.instructions;
                let limit = start + cut;
                vm.state.config.max_instructions = limit;
                let stop = vm.execute_function_with_args(BORROW, &args);
                assert!(matches!(stop,
                    Err(InterpreterError::InstructionLimitExceeded { count, limit: cap })
                    if (count, cap) == (limit + 1, limit)));
                let state = &mut vm.state;
                assert_eq!(state.global_instruction_count, limit + 1);
                assert_eq!(
                    state.stats.instructions - executed,
                    u64::from(counted) * cut
                );
                assert_eq!(
                    state.stats.cbgr_stats.tier0_refs - refs,
                    u64::from(cut >= 11)
                );
                assert_eq!(state.call_stack.depth(), if cut == 6 { 2 } else { 1 });
                let frame = state.call_stack.current().unwrap();
                assert_eq!(frame.function, if cut == 6 { MAKE } else { BORROW });
                let f = state.module.get_function(frame.function).unwrap();
                let mut at = (f.bytecode_offset + state.pc()) as usize;
                let pending = decode_instruction(&state.module.bytecode, &mut at).unwrap();
                assert!(matches!(
                    (cut, pending),
                    (6, I::Ret { value: Reg(6) })
                        | (
                            7,
                            I::Mov {
                                dst: Reg(3),
                                src: Reg(2)
                            }
                        )
                        | (
                            10,
                            I::Ref {
                                dst: Reg(6),
                                src: Reg(3)
                            }
                        )
                        | (
                            11,
                            I::GetE {
                                dst: Reg(4),
                                arr: Reg(6),
                                idx: Reg(0)
                            }
                        )
                        | (12, I::DropTyped { src: Reg(3), .. })
                ));
                if cut >= 10 {
                    assert_eq!(
                        state.get_reg(Reg(4)).try_as_i64(),
                        Some(if cut == 12 { 23 } else { -31 })
                    );
                    let loan = state.get_reg(Reg(6));
                    if cut == 10 {
                        assert_eq!(loan.try_as_i64(), Some(-17));
                    } else {
                        assert!(loan.is_cbgr_regref());
                        assert_eq!(loan.cbgr_regref_abs(), 3);
                        assert_eq!(
                            loan.cbgr_regref_generation(),
                            state.registers.get_generation(3)
                        );
                    }
                }
                // Keep the denied attempt in the counter and grant exactly
                // the unpaid suffix. A second charge or stale PC is visible.
                state.config.max_instructions = start + 15;
                let result = dispatch_loop_table(state).unwrap();
                assert_eq!(result.try_as_i64(), Some(23));
                assert_eq!(state.global_instruction_count, start + 15);
                assert_eq!(state.stats.instructions - executed, 14 * u64::from(counted));
                assert_eq!(state.stats.cbgr_stats.tier0_refs - refs, 1);
                assert_eq!(state.call_stack.depth(), 0);
            }
        }
    }
}

#[test]
fn resumed_gete_rechecks_the_borrow_and_index_before_writing() {
    for stale in [false, true] {
        for mut vm in readers() {
            vm.state.config.cbgr_enabled = true;
            let args = [
                Value::from_i64(if stale { 1 } else { 2 }),
                Value::from_i64(23),
            ];
            vm.state.config.max_instructions = 11;
            let stop = vm.execute_function_with_args(BORROW, &args);
            assert!(matches!(
                stop,
                Err(InterpreterError::InstructionLimitExceeded {
                    count: 12,
                    limit: 11
                })
            ));
            assert_eq!(vm.state.get_reg(Reg(4)).try_as_i64(), Some(-31));
            if stale {
                vm.state.registers.bump_generation(3);
            }
            vm.state.config.max_instructions = 13;
            let error = dispatch_loop_table(&mut vm.state).unwrap_err();
            if stale {
                assert!(matches!(error, InterpreterError::CbgrPanic { failure, .. }
                    if failure.kind == CbgrViolationKind::GenerationMismatch
                    && failure.target == CbgrTarget::Register(3)));
            } else {
                assert!(matches!(
                    error,
                    InterpreterError::IndexOutOfBounds {
                        index: 2,
                        length: 2
                    }
                ));
            }
            assert_eq!(vm.state.global_instruction_count, 13);
            assert_eq!(vm.state.stats.cbgr_stats.tier0_refs, 1);
            assert_eq!(vm.state.get_reg(Reg(4)).try_as_i64(), Some(-31));
        }
    }
}
