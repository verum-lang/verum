//! Bound method, indexed Float backedge and a flag-dependent empty return.
use super::super::super::memory_collections::direct_record;
use super::*;

const WIDTH: u16 = 12;
// Bind (including CallM), 19 producer operations, 13 consumer operations.
pub(in super::super::super) const TURN: u64 = 33;
const END: i64 = 4;
pub(in super::super::super) const PREFIX: u64 = END as u64 * TURN;
// Bind, four tests, four flag operations, Make, four moves, Ret and IsVar.
pub(in super::super::super) const EMPTY: u64 = 16;

pub(in super::super::super) fn image(observe: bool) -> Interpreter {
    let mut vm = configured_return(Reg(4), Some(&[]), |m| {
        configure(m, Loop::Borrowed, |ops| {
            // Normally kill the result after an unrelated write. Repeating
            // the tag test instead requires the actual returned sum.
            ops[15] = if observe {
                I::IsVar {
                    dst: Reg(4),
                    value: Reg(1),
                    tag: 0,
                }
            } else {
                I::LoadUnit { dst: Reg(4) }
            };
            ops[16] = if observe {
                I::Ret { value: Reg(4) }
            } else {
                I::LoadI {
                    dst: Reg(1),
                    value: 7,
                }
            };
        });
        let name = m.intern_string("inclusive");
        let cell = m.types.iter_mut().find(|ty| ty.id == CELL).unwrap();
        cell.fields.push(FieldDescriptor {
            name,
            type_ref: TypeRef::Concrete(TypeId::BOOL),
            declaration_type: Some(TypeRef::Concrete(TypeId::BOOL)),
            ..Default::default()
        });
        let body = m
            .bytecode
            .split_off(m.functions[CALLER.0 as usize].bytecode_offset as usize);
        m.bytecode.clear();
        // The real range step, including its shared epilogue and the
        // inclusive equality arm. Keep the fixture's unrelated type names.
        let field = |dst, field_idx| I::GetF {
            dst: Reg(dst),
            obj: Reg(0),
            field_idx,
        };
        let mov = |dst, src| I::Mov {
            dst: Reg(dst),
            src: Reg(src),
        };
        let make = |dst, tag| I::MakeVariantTyped {
            dst: Reg(dst),
            type_id: TypeId::FIRST_USER,
            tag,
            field_count: tag,
        };
        let copy = |dst, src| I::CloneTyped {
            dst: Reg(dst),
            src: Reg(src),
            type_ref: TypeRef::Concrete(TypeId::INT),
        };
        let code = [
            field(2, 0),
            field(3, 1),
            I::CmpI {
                op: CompareOp::Lt,
                dst: Reg(4),
                a: Reg(2),
                b: Reg(3),
            },
            I::JmpNot {
                cond: Reg(4),
                offset: 17 - 3, // Ordinals are relative to the branch itself.
            },
            field(4, 0),
            copy(3, 4),
            mov(5, 3),
            field(2, 0),
            I::LoadI {
                dst: Reg(6),
                value: 1,
            },
            I::BinaryI {
                op: BinaryIntOp::Add,
                dst: Reg(7),
                a: Reg(2),
                b: Reg(6),
            },
            I::SetF {
                obj: Reg(0),
                field_idx: 0,
                value: Reg(7),
            },
            make(7, 1),
            I::SetVariantData {
                variant: Reg(7),
                field: 0,
                value: Reg(5),
            },
            mov(6, 7),
            I::DropTyped {
                src: Reg(5),
                type_ref: TypeRef::Concrete(TypeId::INT),
            },
            mov(1, 6),
            I::Jmp { offset: 38 - 16 },
            field(8, 2),
            mov(2, 8),
            I::JmpNot {
                cond: Reg(2),
                offset: 24 - 19,
            },
            field(8, 0),
            field(9, 1),
            I::CmpI {
                op: CompareOp::Eq,
                dst: Reg(10),
                a: Reg(8),
                b: Reg(9),
            },
            mov(2, 10),
            I::JmpNot {
                cond: Reg(2),
                offset: 34 - 24,
            },
            I::LoadFalse { dst: Reg(2) },
            I::SetF {
                obj: Reg(0),
                field_idx: 2,
                value: Reg(2),
            },
            make(2, 1),
            field(10, 0),
            copy(9, 10),
            I::SetVariantData {
                variant: Reg(2),
                field: 0,
                value: Reg(9),
            },
            mov(10, 2),
            mov(5, 10),
            I::Jmp { offset: 37 - 33 },
            make(9, 0),
            mov(8, 9),
            mov(5, 8),
            mov(1, 5),
            mov(11, 1),
            I::Ret { value: Reg(11) },
        ];
        encode_instructions_with_fixup(&code, &mut m.bytecode);
        let producer = &mut m.functions[ID.0 as usize];
        producer.register_count = WIDTH;
        producer.bytecode_length = m.bytecode.len() as u32;
        let caller = &mut m.functions[CALLER.0 as usize];
        caller.bytecode_offset = m.bytecode.len() as u32;
        m.bytecode.extend_from_slice(&body);
        if observe {
            caller.return_type = TypeRef::Concrete(TypeId::BOOL);
        } else {
            encode_instructions_with_fixup(
                &[field(2, 0), I::Ret { value: Reg(2) }],
                &mut m.bytecode,
            );
        }
        caller.bytecode_length = m.bytecode.len() as u32 - caller.bytecode_offset;
    });
    let s = &mut vm.state;
    let owner = allocate(
        s,
        CELL,
        &[
            Value::from_i64(0),
            Value::from_i64(END),
            Value::from_bool(false),
        ],
    );
    // Keep live pages for both empty and one-field variants.
    let _seed = allocate(s, TypeId(42_318), &[Value::unit()]);
    let data = allocate(
        s,
        TypeId(42_317),
        &[Value::from_f64(1.), Value::from_f64(2.)],
    );
    let two = Value::from_i64(2);
    let list = allocate(s, TypeId::LIST, &[two, two, data]);
    s.set_reg(Reg(0), owner);
    s.set_reg(Reg(5), list);
    vm
}

fn compare(inclusive: bool, observe: bool, fuel: u64, stop_after_commit: bool, phase: u64) {
    use crate::interpreter::InterpreterError;
    let execute = |fast: bool| {
        let mut vm = image(observe);
        let s = &mut vm.state;
        let owner = s.get_reg(Reg(0));
        let list = s.get_reg(Reg(5));
        if inclusive {
            // Warm exactly the same edge on false in both executions, then
            // change the flag in place. Neither the proof nor the receiver
            // changed. The final element must be produced exactly once.
            s.config.max_instructions = 2 * TURN;
            enter_cycle(s);
            assert_eq!((s.global_instruction_count, s.pc()), (2 * TURN, 0));
            s.set_reg(Reg(4), Value::from_bool(true));
            super::super::super::memory_collections::set_field(s, Reg(0), 2, Reg(4)).unwrap();
        }
        if fast && stop_after_commit {
            // The scheduler ordinarily reserves whole turns. Give it a full
            // window, then stop before the first unpaid consumer branch.
            enter_cycle(s);
            assert_eq!(s.global_instruction_count, PREFIX + EMPTY);
            assert_eq!(s.call_stack.depth(), 1);
            let caller = s.module.get_function(CALLER).unwrap();
            let mut pc = caller.bytecode_offset as usize + s.pc() as usize;
            assert!(matches!(
                decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
                I::JmpIf { cond: Reg(2), .. }
            ));
            assert!(s.get_reg(Reg(1)).is_unit());
            assert_eq!(s.get_reg(Reg(2)).bits(), Value::from_bool(true).bits());
            assert_eq!(s.get_reg(Reg(3)).bits(), Value::from_f64(9.).bits());
        }
        s.transient.leave(false);
        s.global_instruction_count += phase;
        s.config.max_instructions = fuel;
        s.config.count_instructions = !fast;
        let result = dispatch_loop_table(s);
        if fuel == 0 {
            let expected = if observe {
                Value::from_bool(true)
            } else {
                Value::from_i64(END)
            };
            assert_eq!(result.as_ref().unwrap().bits(), expected.bits());
            // Inclusive equality costs 38, then the false arm pays one
            // JmpIf and two (observer) or four (overwrite) instructions.
            let last = if inclusive { 38 } else { 0 };
            let tail = if observe { 3 } else { 5 };
            assert_eq!(
                s.global_instruction_count,
                phase + PREFIX + last + EMPTY + tail
            );
        } else {
            assert!(matches!(
                &result,
                Err(InterpreterError::InstructionLimitExceeded { count, limit })
                    if *count == fuel + 1 && *limit == fuel
            ));
        }
        #[cfg(feature = "heap_census")]
        if phase == 0 {
            let exits = s.heap.census_early_exits();
            let commit = fast && !observe && !inclusive && (fuel == 0 || stop_after_commit);
            assert_eq!(exits.terminal_committed, u64::from(commit));
            if fast && (fuel == 0 || stop_after_commit) {
                assert!(exits.producer_branch > 0);
            }
        }
        let record = direct_record(s, owner).unwrap();
        assert_eq!(record.field(0).unwrap().try_as_i64(), Some(END));
        assert_eq!(record.field(1).unwrap().try_as_i64(), Some(END));
        assert_eq!(
            record.field(2).unwrap().bits(),
            Value::from_bool(false).bits()
        );
        // Compare pointer equivalence classes across independent VMs.
        // Include all inactive registers, including the four copies of the
        // returned empty shell. Never dereference a retired pointer.
        const N: usize = (SLOTS + WIDTH) as usize;
        let regs: [Value; N] = std::array::from_fn(|i| s.registers.get(0, Reg(i as u16)));
        assert_eq!(regs[0].bits(), owner.bits());
        assert_eq!(regs[5].bits(), list.bits());
        let slots = regs.map(|v| {
            if v.is_regular_ptr() {
                (
                    true,
                    regs.iter().position(|r| r.bits() == v.bits()).unwrap() as u64,
                )
            } else {
                (false, v.bits())
            }
        });
        let top = s.registers.top();
        if top < N {
            assert_eq!(s.registers.push_frame((N - top) as u16) as usize, top);
        }
        let ages: [_; N] = std::array::from_fn(|i| s.registers.get_generation_epoch(i as u32));
        let stack = s
            .call_stack
            .iter()
            .map(|f| (f.function, f.pc))
            .collect::<List<_>>();
        let next = s.heap.next_generation();
        let h = s.heap.stats();
        (
            result
                .map(|v| v.bits())
                .map_err(|error| format!("{error:?}")),
            s.global_instruction_count,
            stack,
            top,
            slots,
            ages,
            next,
            s.heap.current_epoch(),
            (h.total_allocs, h.total_frees, h.total_bytes),
            (h.cbgr_failures, h.generation_mismatches, h.epoch_violations),
        )
    };
    assert_eq!(
        execute(true),
        execute(false),
        "inclusive={inclusive} observe={observe} fuel={fuel} phase={phase}"
    );
}

#[test]
fn terminal_empty_return_matches_dispatch_and_preserves_the_unpaid_branch() {
    // The same loop may start at any position relative to the next
    // dispatcher poll. Compare all slot versions as well as the result.
    for phase in 0..=super::super::super::POLL_MASK {
        compare(false, false, 0, false, phase);
    }
    compare(false, false, PREFIX + EMPTY, true, 0);
    for offset in 0..=EMPTY + 1 {
        compare(false, false, PREFIX + offset, false, 0);
    }
}

#[test]
fn terminal_return_rechecks_the_live_flag_and_refuses_a_second_observer() {
    compare(true, false, 0, false, 0);
    compare(false, true, 0, false, 0);
}

#[test]
fn terminal_poll_respects_a_cancellation_source_even_when_it_is_clear() {
    use crate::interpreter::InterpreterError;
    use std::sync::atomic::Ordering;

    const POLL: u64 = super::super::super::POLL_MASK + 1;
    // Numeric turns end at 248. The empty producer crosses 256, and the
    // first unpaid branch follows IsVar at count 264.
    const START: u64 = POLL - PREFIX - EMPTY / 2;
    for cancel_at_header in [None, Some(false), Some(true)] {
        let mut vm = image(false);
        let s = &mut vm.state;
        s.config.timeout_ms = 0;
        s.global_instruction_count = START;
        // Warm the actual backedge. Cold scheduling cannot reserve the
        // final partial poll page, even without an external interrupt.
        s.config.max_instructions = START + 2 * TURN;
        enter_cycle(s);
        assert_eq!((s.global_instruction_count, s.pc()), (START + 2 * TURN, 0));
        s.config.max_instructions = 0;
        s.config.cancel_flag = cancel_at_header.map(|_| Arc::new(AtomicBool::new(false)));
        // Match the dispatcher's charge and PC on entry to Bind.
        s.global_instruction_count += 1;
        s.set_pc(1);
        assert!(matches!(
            extended::handle_extended(s),
            Ok(DispatchResult::Continue)
        ));
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.get_reg(Reg(3)).bits(), Value::from_f64(9.).bits());
        if let Some(cancel) = cancel_at_header {
            assert_eq!((s.global_instruction_count, s.pc()), (START + PREFIX, 0));
            // A cancellation can arrive after the last completed turn.
            s.config
                .cancel_flag
                .as_ref()
                .unwrap()
                .store(cancel, Ordering::Relaxed);
        } else {
            assert_eq!(s.global_instruction_count, START + PREFIX + EMPTY);
            let caller = s.module.get_function(CALLER).unwrap();
            let mut pc = caller.bytecode_offset as usize + s.pc() as usize;
            assert!(matches!(
                decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
                I::JmpIf { cond: Reg(2), .. }
            ));
            assert_eq!(s.get_reg(Reg(2)).bits(), Value::from_bool(true).bits());
        }
        #[cfg(feature = "heap_census")]
        assert_eq!(
            s.heap.census_early_exits().terminal_committed,
            u64::from(cancel_at_header.is_none())
        );
        s.transient.leave(false);
        let result = dispatch_loop_table(s);
        if cancel_at_header == Some(true) {
            assert!(matches!(
                result,
                Err(InterpreterError::InstructionLimitExceeded {
                    count: POLL,
                    limit: 0
                })
            ));
            assert_eq!(s.global_instruction_count, POLL);
        } else {
            assert_eq!(result.unwrap().try_as_i64(), Some(END));
            assert_eq!(s.global_instruction_count, START + PREFIX + EMPTY + 5);
        }
    }
}
