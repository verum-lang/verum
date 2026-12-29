//! End-to-end tests through a real bound call. The iterator increments the
//! cursor by two. Different branches write different registers and consume
//! different amounts of fuel, including a branch with no list access.
use super::*;
use crate::interpreter::InterpreterError;

#[derive(Clone, Copy, Debug)]
enum Shape {
    Direct,
    TestFirst,
    TestLast,
    Store,
    OtherLatch,
    SideEntry,
    BackwardArm,
}

const HOLDER: TypeId = TypeId(TypeId::FIRST_USER + 3);
const PREFIX: u64 = ROUND - 9;

fn image(shape: Shape, axis: i64, length: usize) -> Interpreter {
    let mut vm = fixture_with(8, Loop::Borrowed, |m| {
        let list = TypeRef::Instantiated {
            base: TypeId::LIST,
            args: vec![TypeRef::Concrete(TypeId::FLOAT)],
        };
        let mut holder = TypeDescriptor {
            id: HOLDER,
            name: m.intern_string("Samples"),
            kind: TypeKind::Record,
            ..Default::default()
        };
        holder.fields.push(FieldDescriptor {
            name: m.intern_string("items"),
            type_ref: list.clone(),
            declaration_type: Some(list),
            ..Default::default()
        });
        m.types.push(holder);
        m.header.type_table_count += 1;
        let caller = &mut m.functions[CALLER.0 as usize];
        caller.register_count = 142;
        let start = caller.bytecode_offset as usize;
        let mut pc = start;
        let mut ops = List::new();
        // Use the existing fixture's binding and tag test without changing
        // the producer, its declaration, or the call's ABI.
        for _ in 0..3 {
            ops.push(decode_instruction(&m.bytecode, &mut pc).unwrap());
        }
        let get = |arr, idx| I::GetE {
            dst: Reg(135),
            arr: Reg(arr),
            idx: Reg(idx),
        };
        let mov = |dst, src| I::Mov {
            dst: Reg(dst),
            src: Reg(src),
        };
        let add = |a, b| I::BinaryF {
            op: BinaryFloatOp::Add,
            dst: Reg(137),
            a: Reg(a),
            b: Reg(b),
        };
        let drop_float = || I::DropTyped {
            src: Reg(135),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        };
        ops.extend([
            I::JmpIf {
                cond: Reg(2),
                offset: 0,
            },
            I::GetVariantData {
                dst: Reg(2),
                variant: Reg(1),
                field: 0,
            },
            mov(141, 2),
        ]);
        match shape {
            Shape::Direct | Shape::OtherLatch | Shape::SideEntry => {
                ops.extend([get(5, 141), add(3, 135), mov(3, 137)]);
            }
            Shape::Store => ops.extend([
                get(5, 141),
                I::SetE {
                    arr: Reg(5),
                    idx: Reg(141),
                    value: Reg(135),
                },
            ]),
            Shape::TestFirst | Shape::BackwardArm => ops.extend([
                I::LoadI {
                    dst: Reg(11),
                    value: axis,
                },
                I::CmpI {
                    op: CompareOp::Ne,
                    dst: Reg(12),
                    a: Reg(141),
                    b: Reg(11),
                },
                I::DropTyped {
                    src: Reg(11),
                    type_ref: TypeRef::Concrete(TypeId::INT),
                },
                I::JmpNot {
                    cond: Reg(12),
                    offset: if matches!(shape, Shape::BackwardArm) {
                        -3
                    } else {
                        7
                    },
                },
                get(5, 141),
                add(3, 135),
                mov(3, 137),
                drop_float(),
                I::LoadUnit { dst: Reg(11) },
                I::Jmp { offset: 3 },
                add(4, 4),
                mov(4, 137),
                mov(11, 137),
            ]),
            Shape::TestLast => ops.extend([
                I::GetF {
                    dst: Reg(127),
                    obj: Reg(6),
                    field_idx: 0,
                },
                I::LoadI {
                    dst: Reg(128),
                    value: 1,
                },
                I::BinaryI {
                    op: BinaryIntOp::Mul,
                    dst: Reg(129),
                    a: Reg(141),
                    b: Reg(128),
                },
                get(127, 129),
                I::LoadI {
                    dst: Reg(11),
                    value: axis,
                },
                I::CmpI {
                    op: CompareOp::Eq,
                    dst: Reg(12),
                    a: Reg(141),
                    b: Reg(11),
                },
                I::JmpIf {
                    cond: Reg(12),
                    offset: 4,
                },
                add(3, 135),
                mov(3, 137),
                I::Jmp { offset: 3 },
                add(4, 135),
                mov(4, 137),
                drop_float(),
            ]),
        }
        let offset = if matches!(shape, Shape::OtherLatch) {
            1 // exit instead of the binding
        } else {
            -(ops.len() as i32)
        };
        ops.push(I::Jmp { offset });
        ops[3] = I::JmpIf {
            cond: Reg(2),
            offset: ops.len() as i32 - 3,
        };
        ops.extend([
            I::GetF {
                dst: Reg(2),
                obj: Reg(0),
                field_idx: 0,
            },
            I::Ret { value: Reg(2) },
        ]);
        if matches!(shape, Shape::SideEntry) {
            // Even an unreachable incoming edge to the AddF prevents
            // treating this range as a single-entry continuation.
            ops.push(I::Jmp {
                offset: 7 - ops.len() as i32,
            });
        }
        m.bytecode.truncate(start);
        encode_instructions_with_fixup(&ops, &mut m.bytecode);
        caller.bytecode_length = (m.bytecode.len() - start) as u32;
    });
    let s = &mut vm.state;
    let values = [1., 2., 3., 4., 5., 6., 7.].map(Value::from_f64);
    let data = allocate(s, TypeId::UNIT, &values[..length]);
    let size = Value::from_i64(length as i64);
    let list = allocate(s, TypeId::LIST, &[size, size, data]);
    let holder = allocate(s, HOLDER, &[list]);
    s.set_reg(Reg(3), Value::from_f64(0.));
    s.set_reg(Reg(4), Value::from_f64(2.));
    s.set_reg(Reg(5), list);
    s.set_reg(Reg(6), holder);
    vm
}

#[test]
fn wide_reductions_close_both_arms_in_one_activation() {
    for (shape, axis, width, actual, sum, other, retirements) in [
        (Shape::Direct, 2, 23, 92, 16., 2., 0),
        (Shape::TestFirst, 2, 31, 120, 13., 4., 3),
        (Shape::TestFirst, 0, 31, 120, 15., 4., 3),
        (Shape::TestLast, 2, 31, 123, 13., 5., 4),
    ] {
        let mut vm = image(shape, axis, 7);
        let s = &mut vm.state;
        let before = s.registers.get_generation(135);
        s.config.max_instructions = 4 * width;
        enter_cycle(s);
        assert_eq!(
            (s.pc(), s.global_instruction_count),
            (0, actual),
            "{shape:?}"
        );
        assert_eq!(s.call_stack.depth(), 1);
        assert_eq!(s.get_reg(Reg(141)).try_as_i64(), Some(6));
        assert_eq!(s.get_reg(Reg(3)).bits(), Value::from_f64(sum).bits());
        assert_eq!(s.get_reg(Reg(4)).bits(), Value::from_f64(other).bits());
        assert_eq!(s.registers.get_generation(135), before + retirements);
        if matches!(shape, Shape::TestLast) {
            assert_eq!(s.get_reg(Reg(127)).bits(), s.get_reg(Reg(5)).bits());
            assert_eq!(s.get_reg(Reg(129)).try_as_i64(), Some(6));
        }
        #[cfg(feature = "heap_census")]
        {
            let report = s.heap.census();
            assert_eq!(report.iteration_batches, 1);
            assert_eq!(report.iteration_runs[0].0.full_turns, 3);
            assert_eq!(report.iteration_runs[0].0.scheduled_steps, width);
        }
    }
}

#[test]
fn skipped_invalid_index_and_late_fault_charge_the_committed_store_once() {
    // The skip at index 2 has no data. Index 4 must fault after the cursor
    // has advanced to 6 and the condition's temporary has been retired.
    let mut vm = image(Shape::TestFirst, 2, 1);
    let s = &mut vm.state;
    let generation = s.registers.get_generation(11);
    let cursor = s.get_reg(Reg(0));
    enter_cycle(s);
    assert_eq!(s.global_instruction_count, 31 + 27 + PREFIX + 4);
    assert_eq!(s.registers.get_generation(11), generation + 3);
    assert!(s.get_reg(Reg(11)).is_unit());
    assert!(matches!(next(s), I::GetE { .. }));
    assert_eq!(s.get_reg(Reg(4)).bits(), Value::from_f64(4.).bits());
    s.transient.leave(false);
    assert!(matches!(
        dispatch_loop_table(s),
        Err(InterpreterError::IndexOutOfBounds {
            index: 4,
            length: 1
        })
    ));
    let record = super::super::super::memory_collections::direct_record(s, cursor).unwrap();
    assert_eq!(record.field(0).unwrap().try_as_i64(), Some(6));
}

#[test]
fn a_consumer_store_can_preserve_an_element_on_an_exclusive_owner() {
    let mut vm = image(Shape::Store, 2, 7);
    let s = &mut vm.state;
    let fuel = 4 * (PREFIX + 3);
    s.config.max_instructions = fuel;
    enter_cycle(s);
    assert_eq!((s.pc(), s.global_instruction_count), (0, fuel));
    assert_eq!(s.get_reg(Reg(135)).try_as_f64(), Some(7.));
}

#[test]
fn a_different_destination_an_external_entry_or_an_inner_cycle_stays_on_wire() {
    for shape in [Shape::OtherLatch, Shape::SideEntry, Shape::BackwardArm] {
        let mut vm = image(shape, 2, 7);
        let s = &mut vm.state;
        s.config.max_instructions = 128;
        enter_cycle(s);
        assert_eq!(s.global_instruction_count, PREFIX, "{shape:?}");
        assert!(matches!(next(s), I::GetE { .. } | I::LoadI { .. }));
        assert_eq!(s.get_reg(Reg(3)).bits(), Value::from_f64(0.).bits());
        assert_eq!(s.get_reg(Reg(4)).bits(), Value::from_f64(2.).bits());
    }
}

#[test]
fn branch_fuel_and_poll_match_dispatch_before_and_after_a_prepaid_bind() {
    // Changing the arm on the first warm turn must not charge either the
    // hint's longer width or the binding a second time.
    for warm in [false, true] {
        let start = if warm { 62 } else { 0 };
        for poll in [false, true] {
            for offset in 1..=120 - start {
                let execute = |ordinary| {
                    let mut vm = image(Shape::TestFirst, 4, 7);
                    let s = &mut vm.state;
                    if warm {
                        s.config.max_instructions = start;
                        enter_cycle(s);
                        assert_eq!((s.pc(), s.global_instruction_count), (0, start));
                    }
                    let cursor = s.get_reg(Reg(0));
                    s.transient.leave(false);
                    s.config.count_instructions = ordinary;
                    if poll {
                        s.config.max_instructions = 0;
                        s.global_instruction_count = 256 - offset;
                        s.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
                    } else {
                        s.config.max_instructions = start + offset;
                    }
                    let error = dispatch_loop_table(s).expect_err("forced wire stop");
                    assert_eq!(
                        s.global_instruction_count,
                        if poll { 256 } else { start + offset + 1 }
                    );
                    let stack = s
                        .call_stack
                        .iter()
                        .map(|f| (f.function, f.pc))
                        .collect::<List<_>>();
                    let record =
                        super::super::super::memory_collections::direct_record(s, cursor).unwrap();
                    let position = record.field(0).unwrap().try_as_i64();
                    let scratch = [3u16, 4, 11, 12, 135, 137, 141].map(|r| {
                        (
                            s.registers.get(0, Reg(r)).bits(),
                            s.registers.get_generation_epoch(u32::from(r)),
                        )
                    });
                    let generation = s.heap.next_generation();
                    let stats = s.heap.stats();
                    (
                        format!("{error:?}"),
                        stack,
                        position,
                        scratch,
                        generation,
                        stats.total_allocs,
                        stats.total_frees,
                    )
                };
                assert_eq!(
                    execute(false),
                    execute(true),
                    "warm={warm}, poll={poll}, offset={offset}"
                );
            }
        }
    }
}
