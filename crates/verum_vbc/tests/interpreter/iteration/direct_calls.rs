//! Two ordinary direct edges from the same graph, with a destination that
//! aliases its argument. Neither the call sites nor the private scalar
//! return plan may be inferred from the callee's declaration.
use super::*;
use crate::interpreter::InterpreterError;

const TARGET: FunctionId = FunctionId(2);
const BEFORE_CALL: u64 = ROUND - 9 + 2; // through projection, LoadI and GetE
const INVOCATION: u64 = 4; // Call, AddF, DropTyped, Ret
const TURN: u64 = BEFORE_CALL + 2 * INVOCATION + 2; // final AddF and backedge

fn image() -> Interpreter {
    fixture_with(20, Loop::Borrowed, |m| {
        let caller = &mut m.functions[CALLER.0 as usize];
        let start = caller.bytecode_offset as usize;
        let mut pc = start;
        let mut ops = List::new();
        // The projection's first move overwrites the private sum before
        // either ordinary call. Both sites may therefore be cold.
        for _ in 0..6 {
            ops.push(decode_instruction(&m.bytecode, &mut pc).unwrap());
        }
        let double = || I::Call {
            dst: Reg(2),
            func_id: TARGET.0,
            args: RegRange::new(Reg(2), 1),
        };
        ops[3] = I::JmpIf {
            cond: Reg(2),
            offset: 9,
        };
        ops.extend([
            I::LoadI {
                dst: Reg(4),
                value: 1,
            },
            I::GetE {
                dst: Reg(2),
                arr: Reg(5),
                idx: Reg(4),
            },
            double(),
            double(),
            I::BinaryF {
                op: BinaryFloatOp::Add,
                dst: Reg(3),
                a: Reg(2),
                b: Reg(2),
            },
            I::Jmp { offset: -11 },
            I::GetF {
                dst: Reg(2),
                obj: Reg(0),
                field_idx: 0,
            },
            I::Ret { value: Reg(2) },
        ]);
        m.bytecode.truncate(start);
        encode_instructions_with_fixup(&ops, &mut m.bytecode);
        caller.bytecode_length = (m.bytecode.len() - start) as u32;

        let float = TypeRef::Concrete(TypeId::FLOAT);
        let mut f = FunctionDescriptor::new(m.intern_string("twice"));
        f.id = TARGET;
        f.params.push(ParamDescriptor {
            name: m.intern_string("value"),
            type_ref: float.clone(),
            ..Default::default()
        });
        f.return_type = float.clone();
        f.register_count = 2;
        f.bytecode_offset = m.bytecode.len() as u32;
        let body = [
            I::BinaryF {
                op: BinaryFloatOp::Add,
                dst: Reg(1),
                a: Reg(0),
                b: Reg(0),
            },
            I::DropTyped {
                src: Reg(0),
                type_ref: float,
            },
            I::Ret { value: Reg(1) },
        ];
        f.bytecode_length = encode_instructions_with_fixup(&body, &mut m.bytecode) as u32;
        assert_eq!(m.add_function(f), TARGET);
        m.header.function_table_count = 3;
    })
}

fn warm() -> Interpreter {
    let mut vm = image();
    let s = &mut vm.state;
    s.transient.leave(false);
    s.config.max_instructions = TURN;
    assert!(matches!(
        dispatch_loop_table(s),
        Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == TURN + 1
    ));
    assert_eq!((s.pc(), s.call_stack.depth()), (0, 1));
    assert_eq!(s.get_reg(Reg(3)).try_as_f64(), Some(16.));
    assert!(!s.transient.enter(0, &s.module));
    s.global_instruction_count = 0;
    s.config.max_instructions = TURN;
    vm
}

#[test]
fn cold_call_retains_its_charge_and_two_hot_calls_rejoin_the_original_loop() {
    let mut vm = image();
    let s = &mut vm.state;
    enter_cycle(s);
    assert_eq!(s.global_instruction_count, BEFORE_CALL);
    assert!(matches!(next(s), I::Call { func_id, .. } if func_id == TARGET.0));
    assert_eq!(s.get_reg(Reg(2)).try_as_f64(), Some(2.));
    assert_eq!(s.call_stack.depth(), 1);

    let mut vm = warm();
    let s = &mut vm.state;
    s.context_stack.provide(1, Value::unit(), 1);
    s.context_stack.provide(2, Value::unit(), 2);
    enter_cycle(s);
    // One activation, without returning to the instruction dispatcher.
    assert_eq!((s.global_instruction_count, s.pc()), (TURN, 0));
    assert_eq!(s.call_stack.depth(), 1);
    assert_eq!(s.get_reg(Reg(2)).try_as_f64(), Some(8.));
    assert_eq!(s.get_reg(Reg(3)).try_as_f64(), Some(16.));
    assert!(s.context_stack.get(1).is_some());
    assert!(s.context_stack.get(2).is_none());
}

#[test]
fn hot_call_cannot_spend_the_unavailable_last_ret_or_consume_a_future_poll() {
    for poll in [false, true] {
        for completed in [0, 1] {
            let mut vm = warm();
            let s = &mut vm.state;
            let prefix = BEFORE_CALL + completed * INVOCATION;
            let denied = prefix + INVOCATION;
            let start = if poll {
                s.config.max_instructions = 0;
                s.config.cancel_flag = Some(Arc::new(AtomicBool::new(false)));
                256 - denied
            } else {
                s.config.max_instructions = denied - 1;
                0
            };
            s.global_instruction_count = start;
            enter_cycle(s);
            assert_eq!(s.global_instruction_count, start + prefix);
            assert!(matches!(next(s), I::Call { .. }));
            assert_eq!(s.call_stack.depth(), 1);
            assert_eq!(
                s.get_reg(Reg(2)).try_as_f64(),
                Some(2. + 2. * completed as f64)
            );
        }
    }
}

#[test]
fn each_wire_stop_matches_counted_dispatch_including_the_callee_and_slot_epochs() {
    for poll in [false, true] {
        for offset in BEFORE_CALL..=TURN {
            let execute = |counted| {
                let mut vm = warm();
                let s = &mut vm.state;
                let cursor = s.get_reg(Reg(0));
                s.transient.leave(false);
                s.config.count_instructions = counted;
                if poll {
                    s.config.max_instructions = 0;
                    s.global_instruction_count = 256 - offset;
                    s.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
                } else {
                    s.config.max_instructions = offset;
                }
                let error = dispatch_loop_table(s).expect_err("stop at exact instruction");
                assert_eq!(
                    s.global_instruction_count,
                    if poll { 256 } else { offset + 1 }
                );
                let frames = s
                    .call_stack
                    .iter()
                    .map(|f| (f.function, f.pc, f.return_pc))
                    .collect::<List<_>>();
                let mut slots = List::new();
                for r in 1..s.registers.top() as u32 {
                    if r != 5 {
                        // List backing differs between the two VMs.
                        slots.push((
                            s.registers.get_absolute(r).bits(),
                            s.registers.get_generation_epoch(r),
                        ));
                    }
                }
                // Reuse the very slots shared by the producer and the two
                // callees. This exposes missed or duplicated retirements.
                let base = s.registers.push_frame(SLOTS);
                let epochs = (base..base + u32::from(SLOTS))
                    .map(|r| s.registers.get_generation_epoch(r))
                    .collect::<List<_>>();
                let record =
                    super::super::super::memory_collections::direct_record(s, cursor).unwrap();
                let at = record.field(0).unwrap().try_as_i64();
                assert_eq!(at, Some(4));
                (format!("{error:?}"), frames, slots, epochs, at)
            };
            assert_eq!(
                execute(false),
                execute(true),
                "poll={poll}, offset={offset}"
            );
        }
    }
}

#[test]
fn physical_backedge_reenters_through_both_nested_calls_before_a_guarded_last_jump() {
    // Compare the same initial register file, cursor, code and generation
    // history. The reference forces two distinct admissions with a fuel
    // boundary between them. No poll falls inside either nested call.
    let run = |separate: bool| {
        let mut vm = warm();
        let s = &mut vm.state;
        s.config.timeout_ms = 0;
        let start = 256 - 2 * TURN;
        s.global_instruction_count = start;
        if separate {
            s.config.max_instructions = start + TURN;
            enter_cycle(s);
            assert_eq!((s.global_instruction_count, s.pc()), (start + TURN, 0));
        }
        s.config.max_instructions = 256;
        enter_cycle(s);
        assert_eq!(
            (s.global_instruction_count, s.pc(), s.call_stack.depth()),
            (256, 0, 1)
        );
        assert_eq!(s.get_reg(Reg(2)).try_as_f64(), Some(8.));
        assert_eq!(s.get_reg(Reg(3)).try_as_f64(), Some(16.));
        let cursor = s.get_reg(Reg(0));
        let record = super::super::super::memory_collections::direct_record(s, cursor).unwrap();
        assert_eq!(record.field(0).unwrap().try_as_i64(), Some(6));
        // Reopen the inactive producer and both reused callee slots.
        let _ = s.registers.push_frame(6);
        (
            (1..=4)
                .map(|i| s.get_reg(Reg(i)).bits())
                .collect::<List<_>>(),
            (0..s.registers.top())
                .map(|i| s.registers.get_generation_epoch(i as u32))
                .collect::<List<_>>(),
            s.heap.stats().total_allocs,
            s.heap.stats().total_frees,
        )
    };
    assert_eq!(run(false), run(true));
}
