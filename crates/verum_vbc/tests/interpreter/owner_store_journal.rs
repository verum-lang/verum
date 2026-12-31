// Exercise producer, transfer, consumer and both cleanup edges in the
// serialized caller. Every attempt starts at the real New instruction.
use super::*;
use crate::{
    instruction::BinaryIntOp,
    interpreter::{InterpreterError, dispatch_table::handlers::list_storage::DirectList, heap},
    value::Capabilities,
};

#[derive(Clone, Copy)]
struct Program {
    turns: usize,
    scatter: bool,
}

impl Program {
    fn cost(self) -> u64 {
        // Two extra body instructions compared with the read-only fixture.
        12 + self.turns as u64 * 36 + 20
    }

    fn delta(self) -> i64 {
        let n = self.turns as i64;
        n * (n - 1) / 2 + if self.scatter { 0 } else { n }
    }

    fn image(self) -> (Interpreter, u32) {
        let (m, resume) = program(false, SLOTS, false, |_, code| {
            let binary = |op, dst, a, b| I::BinaryI {
                op,
                dst: Reg(dst),
                a: Reg(a),
                b: Reg(b),
            };
            let read = |dst, arr, idx| I::GetE {
                dst: Reg(dst),
                arr: Reg(arr),
                idx: Reg(idx),
            };
            let write = |arr, idx| I::SetE {
                arr: Reg(arr),
                idx: Reg(idx),
                value: Reg(9),
            };
            code[3] = I::LoadI {
                dst: Reg(2),
                value: self.turns as i64,
            };
            code[9] = I::TryBegin {
                handler_offset: 31 - 9,
            };
            code[13] = I::JmpIf {
                cond: Reg(2),
                offset: 28 - 13,
            };
            // r7 is zero. r5 and r12 may be *different* descriptors
            // pointing at the same backing. Observe both store versions.
            code[18] = binary(BinaryIntOp::Add, 9, 8, 4);
            code[19] = write(5, 7);
            code[20] = read(10, 12, 7);
            code[21] = binary(BinaryIntOp::Add, 9, 10, 11);
            code[22] = if self.scatter {
                write(17, 4)
            } else {
                write(5, 7)
            };
            code[23] = read(14, 5, 7);
            code[24] = read(15, 13, 4);
            code.insert(25, binary(BinaryIntOp::Mod, 16, 14, 15));
            code.insert(
                26,
                I::DropTyped {
                    src: Reg(8),
                    type_ref: TypeRef::Concrete(TypeId::INT),
                },
            );
            code[27] = I::Jmp { offset: 10 - 27 };
        });
        (frames(&m, SLOTS), resume)
    }

    fn finish(self, s: &mut InterpreterState, resume: u32) {
        let depth = s.call_stack.depth();
        for _ in 0..self.cost() {
            if s.call_stack.depth() == depth && s.pc() == resume {
                break;
            }
            step(s);
        }
        assert_eq!((s.call_stack.depth(), s.pc()), (depth, resume));
        assert_eq!(s.global_instruction_count, 160 + self.cost());
        assert!(s.exception_handlers.peek().is_none());
        assert!(s.get_reg(Reg(0)).is_unit());
        assert!(s.get_reg(Reg(1)).is_unit());
        assert!(s.get_reg(Reg(2)).is_truthy());
    }

    fn warm(self, root: bool, alias: bool) -> (Interpreter, u32, [Value; 3]) {
        let (mut vm, resume) = self.image();
        let s = &mut vm.state;
        let backing = words(s, TypeId::UNIT, &[Value::from_i64(3)]);
        let one = Value::from_i64(1);
        let owner = words(s, TypeId::LIST, &[one, one, backing]);
        let second = if alias {
            words(s, TypeId::LIST, &[one, one, backing])
        } else {
            owner
        };
        assert_eq!(owner.bits() != second.bits(), alias);
        let divisors = list(s, self.turns, self.turns, 97);
        let target = list(s, self.turns, self.turns, 0);
        // Allocate the alternate inputs before warming. No allocation can
        // steal an owner vacancy between a positive and its negative replay.
        let short = list(s, self.turns, self.turns - 1, 97);
        let zero = list(s, self.turns, self.turns, 0);
        let inputs = |s: &mut InterpreterState| {
            s.set_reg(Reg(5), owner);
            s.set_reg(Reg(11), one);
            s.set_reg(Reg(12), second);
            s.set_reg(Reg(13), divisors);
            s.set_reg(Reg(17), target);
        };
        inputs(s);
        for _ in 0..4 {
            prepare(s);
            let before = at(s, 5, 0);
            self.finish(s, resume);
            assert_eq!(at(s, 5, 0), before + self.delta());
        }
        if root {
            let nested = s.call_stack.pop_frame().unwrap();
            s.registers.pop_frame(nested.reg_base);
            inputs(s);
            prepare(s);
            assert_eq!(s.call_stack.depth(), 1);
            assert!(!s.call_stack.current_receiver_may_be_borrowed(Reg(0)));
            refuse(s);
            self.finish(s, resume);
            assert!(s.call_stack.current_receiver_may_be_borrowed(Reg(0)));
        }
        prepare(s);
        (vm, resume, [backing, short, zero])
    }

    fn close(self, s: &mut InterpreterState, resume: u32) {
        let start = at(s, 5, 0);
        let elided = s.heap.stats().elided_allocs;
        s.config.max_instructions = 160 + self.cost();
        step(s);
        // Avoid accepting an ordinary loop with correct final output.
        assert_eq!(s.pc(), resume);
        assert_eq!(s.heap.stats().elided_allocs - elided, self.turns as u64 + 2);
        self.finish(s, resume);
        let expected = start + self.delta();
        assert_eq!(at(s, 5, 0), expected);
        assert_eq!(at(s, 12, 0), expected);
        assert_eq!(
            s.get_reg(Reg(10)).as_i64(),
            expected - i64::from(!self.scatter)
        );
        assert_eq!(s.get_reg(Reg(14)).as_i64(), expected);
        assert_eq!(s.get_reg(Reg(16)).as_i64(), expected % 97);
        if self.scatter {
            for i in 0..self.turns as i64 {
                assert_eq!(at(s, 17, i), start + i * (i + 1) / 2 + 1);
            }
        }
        s.config.max_instructions = 0;
    }
}

fn list(s: &mut InterpreterState, capacity: usize, len: usize, last: i64) -> Value {
    let values = List::from_iter(
        (0..capacity).map(|i| Value::from_i64(if i + 1 == capacity { last } else { 97 })),
    );
    let data = words(s, TypeId::UNIT, values.as_slice());
    words(
        s,
        TypeId::LIST,
        &[
            Value::from_i64(len as i64),
            Value::from_i64(capacity as i64),
            data,
        ],
    )
}

fn at(s: &InterpreterState, r: u16, index: i64) -> i64 {
    DirectList::borrow(s, s.get_reg(Reg(r)))
        .unwrap()
        .get(index)
        .unwrap()
        .as_i64()
}

fn snapshot(s: &InterpreterState) -> List<u64> {
    snapshot_lists(s, [s.get_reg(Reg(5)), s.get_reg(Reg(17))])
}

fn snapshot_lists(s: &InterpreterState, lists: [Value; 2]) -> List<u64> {
    let mut values = List::new();
    for list in lists {
        let owner = DirectList::borrow(s, list).unwrap();
        for i in 0..owner.len() {
            values.push(owner.get(i as i64).unwrap().bits());
        }
    }
    values
}

fn refuse(s: &mut InterpreterState) {
    let owners = [s.get_reg(Reg(5)), s.get_reg(Reg(17))];
    refuse_lists(s, owners);
}

fn refuse_lists(s: &mut InterpreterState, lists: [Value; 2]) {
    let old = snapshot_lists(s, lists);
    #[cfg(feature = "heap_census")]
    let visits = terminal_visits(s);
    let slots = |s: &InterpreterState| {
        List::from_iter((0..SLOTS).filter(|&i| i != 1).map(|i| {
            (
                s.get_reg(Reg(i)).bits(),
                s.registers
                    .get_generation_epoch(s.reg_base() + u32::from(i)),
            )
        }))
    };
    let regs = slots(s);
    check_physical_new(s);
    #[cfg(feature = "heap_census")]
    assert_eq!(terminal_visits(s), visits);
    assert_eq!(snapshot_lists(s, lists), old);
    assert_eq!(slots(s), regs);
}

#[test]
fn writes_match_physical_dispatch_including_alias_budget_and_root_loan() {
    for root in [false, true] {
        for (turns, alias, scatter) in [(4, false, false), (32, true, false), (4, true, true)] {
            let p = Program { turns, scatter };
            let (mut fast, resume, _) = p.warm(root, alias);
            let (mut slow, _, _) = p.warm(root, alias);
            let s = &mut fast.state;
            let ordinary = &mut slow.state;
            p.close(s, resume);
            ordinary.config.max_instructions = 160 + p.cost() - 1;
            refuse(ordinary);
            ordinary.config.max_instructions = 0;
            p.finish(ordinary, resume);
            assert_eq!(snapshot(s), snapshot(ordinary));
            for i in 0..SLOTS {
                let r = Reg(i);
                assert_eq!(
                    s.call_stack.current_receiver_may_be_borrowed(r),
                    ordinary.call_stack.current_receiver_may_be_borrowed(r)
                );
                assert_eq!(
                    s.registers
                        .get_generation_epoch(s.reg_base() + u32::from(i)),
                    ordinary
                        .registers
                        .get_generation_epoch(ordinary.reg_base() + u32::from(i))
                );
                if !matches!(i, 5 | 12 | 13 | 17) {
                    assert_eq!(s.get_reg(r).bits(), ordinary.get_reg(r).bits(), "r{i}");
                }
            }
        }
    }
}

#[test]
fn a_late_invalid_integer_input_discards_the_first_aliasing_store() {
    let program = Program {
        turns: 4,
        scatter: false,
    };
    let (mut vm, resume, _) = program.warm(false, true);
    let s = &mut vm.state;
    program.close(s, resume);
    prepare(s);
    // The first SetE stages r9, and the read through r12 forwards it.
    // Only then does the second AddI demand the entry version of r11.
    s.set_reg(Reg(11), Value::from_f64(1.5));
    refuse(s);
}

#[test]
fn the_sixty_fifth_write_does_not_publish_a_prefix() {
    let p = Program {
        turns: 33,
        scatter: false,
    };
    let (mut vm, resume, _) = p.warm(false, true);
    let s = &mut vm.state;
    let start = at(s, 5, 0);
    refuse(s);
    p.finish(s, resume);
    assert_eq!(at(s, 5, 0), start + p.delta());
}

#[test]
fn final_turn_miss_replays_the_exact_effect_prefix_and_trap() {
    for failed in [Opcode::GetE, Opcode::SetE, Opcode::ModI] {
        let p = Program {
            turns: 4,
            scatter: failed == Opcode::SetE,
        };
        let (mut vm, resume, [_, short, zero]) = p.warm(false, true);
        let s = &mut vm.state;
        p.close(s, resume);
        prepare(s);
        let start = at(s, 5, 0);
        match failed {
            Opcode::GetE => s.set_reg(Reg(13), short),
            Opcode::SetE => s.set_reg(Reg(17), short),
            Opcode::ModI => s.set_reg(Reg(13), zero),
            _ => unreachable!(),
        }
        refuse(s);

        // The paid New is now physical. Dispatch through the actual handlers
        // to the offending instruction. No prefix may have run twice.
        s.config.count_instructions = true;
        let mut trapped = false;
        for _ in 0..p.cost() {
            validate_frame_parameter_convention(s).unwrap();
            let function = s.call_stack.current().unwrap().function;
            let off = s.module.get_function(function).unwrap().bytecode_offset + s.pc();
            let op = s.module.bytecode[off as usize];
            s.set_pc(s.pc() + 1);
            s.global_instruction_count += 1;
            match DISPATCH_TABLE[op as usize](s) {
                Ok(DispatchResult::Continue) => continue,
                Err(err) => {
                    assert_eq!(function, CALLER);
                    assert_eq!(op, failed as u8);
                    assert_eq!(s.get_reg(Reg(4)).as_i64(), 3);
                    match (failed, err) {
                        (Opcode::ModI, InterpreterError::DivisionByZero)
                        | (
                            Opcode::GetE | Opcode::SetE,
                            InterpreterError::IndexOutOfBounds {
                                index: 3,
                                length: 3,
                            },
                        ) => {}
                        (_, err) => panic!("unexpected failure {err:?}"),
                    }
                    trapped = true;
                    break;
                }
                _ => panic!("returned before the failing instruction"),
            }
        }
        assert!(trapped);
        assert_eq!(at(s, 5, 0), start + p.delta());
        if p.scatter {
            for i in 0..3 {
                assert_eq!(at(s, 17, i), start + i * (i + 1) / 2 + 1);
            }
        }
    }
}

#[test]
fn cached_writing_flow_rechecks_descriptor_backing_loan_and_vacancy() {
    enum Loss {
        Descriptor,
        Backing,
        Mutable,
        Stale,
        Vacancy,
    }
    for loss in [
        Loss::Descriptor,
        Loss::Backing,
        Loss::Mutable,
        Loss::Stale,
        Loss::Vacancy,
    ] {
        let p = Program {
            turns: 4,
            scatter: false,
        };
        let (mut vm, resume, [backing, _, _]) = p.warm(false, true);
        let s = &mut vm.state;
        p.close(s, resume);
        prepare(s);
        match loss {
            Loss::Descriptor | Loss::Backing => {
                let ptr = if matches!(loss, Loss::Descriptor) {
                    s.get_reg(Reg(5))
                } else {
                    backing
                };
                let addr = ptr.as_ptr::<u8>().wrapping_add(heap::OBJECT_HEADER_SIZE);
                let mut object = s.heap.get_object(addr).unwrap();
                // SAFETY: this VM is held exclusively, the fixture owns this
                // live allocation, and the previous dispatch has ended.
                unsafe { object.header_mut() }.attenuate_capabilities(Capabilities::READ);
            }
            Loss::Mutable => {
                let addr = backing
                    .as_ptr::<u8>()
                    .wrapping_add(heap::OBJECT_HEADER_SIZE);
                s.cbgr_mutable_ptrs.insert(addr.addr());
            }
            Loss::Stale => {
                s.registers.set(0, Reg(5), s.get_reg(Reg(5)));
                let stale = s.registers.get_generation(5).wrapping_add(1);
                s.set_reg(Reg(12), Value::cbgr_regref(5, stale, false));
            }
            Loss::Vacancy => {
                // Reject the last vacancy after every store was staged.
                let top = s.registers.top() as u32;
                let last = s.registers.get(top, Reg(9));
                assert!(last.is_regular_ptr());
                assert!(!s.heap.contains(last.as_ptr()));
                s.cbgr_mutable_ptrs.insert(last.as_ptr::<u8>().addr());
            }
        }
        refuse(s);
    }
}

// Distinct List descriptors can refer to one mutable buffer. The call
// executes after the reads, the store before the next iteration's reads.
fn call_journal(scatter: bool) -> (Interpreter, u32, Value, Value) {
    call_journal_at(if scatter { 4 } else { 7 })
}

fn call_journal_at(index: u16) -> (Interpreter, u32, Value, Value) {
    let (mut vm, resume, short, overlaps, _) = call_journal_image(index);
    warm_call_journal(&mut vm.state, resume);
    (vm, resume, short, overlaps)
}

fn call_journal_image(index: u16) -> (Interpreter, u32, Value, Value, Value) {
    let (m, resume) = program(false, SLOTS, true, |_, code| {
        code[21] = I::SetE {
            arr: Reg(17),
            idx: Reg(index),
            value: Reg(6),
        };
        // The pending store preserves the result of the return. A later
        // arithmetic consumer must read that same physical result version.
        code[22] = I::UnaryF {
            op: crate::instruction::UnaryFloatOp::Neg,
            dst: Reg(10),
            src: Reg(6),
        };
    });
    let mut vm = frames(&m, SLOTS);
    let s = &mut vm.state;
    let data = words(s, TypeId::UNIT, &[1., 2., 3., 4.].map(Value::from_f64));
    let four = Value::from_i64(4);
    let input = words(s, TypeId::LIST, &[four, four, data]);
    let output = words(s, TypeId::LIST, &[four, four, data]);
    let three = Value::from_i64(3);
    let short = words(s, TypeId::LIST, &[three, four, data]);
    // A descriptor from the read-only prefix must never become write data.
    let overlaps = words(s, TypeId::LIST, &[three, three, input]);
    s.set_reg(Reg(5), input);
    s.set_reg(Reg(17), output);
    if index == 13 {
        s.set_reg(Reg(13), three);
    }
    (vm, resume, short, overlaps, data)
}

fn warm_call_journal(s: &mut InterpreterState, resume: u32) {
    for _ in 0..4 {
        prepare(s);
        finish_call_journal(s, resume);
    }
    prepare(s);
}

fn finish_call_journal(s: &mut InterpreterState, resume: u32) {
    for _ in 0..WITH_CALL {
        if s.call_stack.depth() == 2 && s.pc() == resume {
            break;
        }
        step(s);
    }
    assert_eq!((s.call_stack.depth(), s.pc()), (2, resume));
    assert_eq!(s.global_instruction_count, 160 + WITH_CALL);
    assert!(s.exception_handlers.peek().is_none());
}

#[test]
fn a_child_segment_forwards_stores_without_publishing_before_parent_success() {
    use crate::interpreter::dispatch_table::handlers::list_storage::DirectStores;

    for accept in [false, true] {
        let (mut vm, _, _, _, _) = call_journal_image(4);
        let s = &mut vm.state;
        // This fixture bypasses the warm-up calls. Its wide frame needs
        // the earlier receiver loan before the owner can commit.
        assert!(s.call_stack.stage_owner_receiver(Reg(0)).is_none());
        s.call_stack.borrow_receiver(Reg(0)).unwrap();
        let before = s.heap.stats().elided_allocs;
        let mut reached_suffix = false;
        #[cfg(feature = "heap_census")]
        let reason = core::cell::Cell::new("");
        let ready = DirectStores::run_owner(
            s,
            Reg(0),
            3,
            1,
            3,
            #[cfg(feature = "heap_census")]
            &reason,
            |state, journal| {
                let parent = journal?;
                // Independent List headers, one shared physical backing.
                let input = DirectList::borrow(state, state.get_reg(Reg(5)))?;
                let output = state.get_reg(Reg(17));
                let put = |j: &mut DirectStores<'_>, v| {
                    j.stage(output, 0, Value::from_f64(v), &[output], &[])
                };
                put(parent, 5.)?;
                parent.stage_segment(
                    1,
                    #[cfg(feature = "heap_census")]
                    &reason,
                    |child| {
                        assert_eq!(child.read(&input, 0)?.try_as_f64(), Some(5.));
                        put(child, 7.)
                    },
                )?;
                assert_eq!(parent.read(&input, 0)?.try_as_f64(), Some(7.));
                assert_eq!(input.get(0)?.try_as_f64(), Some(1.));
                put(parent, 11.)?;
                reached_suffix = true;
                accept.then_some(())
            },
        );
        assert!(reached_suffix);
        assert_eq!(ready.is_some(), accept);
        assert_eq!(s.heap.stats().elided_allocs - before, if accept { 3 } else { 0 });
        let values = DirectList::borrow(s, s.get_reg(Reg(5))).unwrap();
        assert_eq!(values.get(0).unwrap().try_as_f64(), Some(if accept { 11. } else { 1. }));
    }
}

#[test]
fn a_failed_child_preserves_the_exact_visible_prefix() {
    use crate::interpreter::dispatch_table::handlers::list_storage::DirectStores;

    let (mut vm, _, _, _, _) = call_journal_image(4);
    let s = &mut vm.state;
    let before = snapshot(s);
    let mut checked = false;
    #[cfg(feature = "heap_census")]
    let reason = core::cell::Cell::new("");
    let ready = DirectStores::run_owner(
        s,
        Reg(0),
        3,
        1,
        3,
        #[cfg(feature = "heap_census")]
        &reason,
        |state, journal| {
            let parent = journal?;
            let input = DirectList::borrow(state, state.get_reg(Reg(5)))?;
            let output = state.get_reg(Reg(17));
            let put = |j: &mut DirectStores<'_>, v| {
                j.stage(output, 0, Value::from_f64(v), &[output], &[])
            };
            put(parent, 5.)?;
            for quota in [usize::MAX, 3, 2, 1] {
                let mut entered = false;
                let result = parent.stage_segment(
                    quota,
                    #[cfg(feature = "heap_census")]
                    &reason,
                    |child| {
                        entered = true;
                        put(child, 7.)?;
                        if quota == 1 {
                            put(child, 9.)?;
                        }
                        Some(())
                    },
                );
                assert!(result.is_none());
                assert_eq!(entered, quota <= 2);
                assert_eq!(parent.read(&input, 0)?.try_as_f64(), Some(5.));
            }
            checked = true;
            None::<()>
        },
    );
    assert!(checked && ready.is_none());
    assert_eq!(snapshot(s), before);
}

#[test]
fn scalar_call_stores_forward_across_turns_and_match_ordinary_dispatch() {
    let (mut fast, resume, _, _) = call_journal(false);
    let (mut slow, _, _, _) = call_journal(false);
    let s = &mut fast.state;
    let ordinary = &mut slow.state;
    let first = DirectList::borrow(s, s.get_reg(Reg(5))).unwrap().get(0).unwrap();
    let expected = [2., 3., 4.].into_iter()
        .fold(4. * first.try_as_f64().unwrap(), |x, v| 2. * (x + v));
    let elided = s.heap.stats().elided_allocs;
    #[cfg(feature = "heap_census")]
    let visits = terminal_visits(s);
    s.config.max_instructions = 160 + WITH_CALL;
    step(s);
    assert_eq!((s.pc(), s.global_instruction_count), (resume, 160 + WITH_CALL));
    assert_eq!(s.heap.stats().elided_allocs - elided, 6);
    assert_eq!(s.get_reg(Reg(6)).try_as_f64(), Some(expected));
    assert_eq!(s.get_reg(Reg(10)).try_as_f64(), Some(-expected));
    #[cfg(feature = "heap_census")]
    assert_eq!(terminal_visits(s), [visits[0] + 4, visits[1]]);
    ordinary.config.max_instructions = 160 + WITH_CALL - 1;
    refuse(ordinary);
    ordinary.config.max_instructions = 0;
    finish_call_journal(ordinary, resume);
    assert_eq!(snapshot(s), snapshot(ordinary));
    for i in 0..SLOTS {
        if !matches!(i, 5 | 17) {
            assert_eq!(s.get_reg(Reg(i)).bits(), ordinary.get_reg(Reg(i)).bits(), "r{i}");
        }
        assert_eq!(
            s.registers.get_generation_epoch(s.reg_base() + u32::from(i)),
            ordinary.registers.get_generation_epoch(ordinary.reg_base() + u32::from(i)),
        );
    }
}

#[test]
fn scalar_call_stores_abort_on_late_bounds_changed_target_and_earlier_descriptor() {
    for case in 0..3 {
        let (mut vm, _, short, overlaps) = call_journal(case == 0);
        let s = &mut vm.state;
        match case {
            0 => s.set_reg(Reg(17), short),
            1 => s.intercept_verdicts[DOUBLE.0 as usize] = u8::MAX,
            _ => s.set_reg(Reg(17), overlaps),
        }
        refuse(s);
    }
}

// Allocate every alternate descriptor before warming. Allocating a List
// afterwards could consume the vacant owner slot and mask an alias failure.
fn borrowed_call_journal(index: u16) -> (Interpreter, u32, [Value; 5]) {
    let (mut vm, resume, _, _, data) = call_journal_image(index);
    let s = &mut vm.state;
    let four = Value::from_i64(4);
    let three = Value::from_i64(3);
    let a = words(s, TypeId::UNIT, &[5., 7., 11., 13.].map(Value::from_f64));
    let b = words(s, TypeId::UNIT, &[1., 2., 3., 4.].map(Value::from_f64));
    let first = words(s, TypeId::LIST, &[four, four, a]);
    let second = words(s, TypeId::LIST, &[four, four, b]);
    let short = words(s, TypeId::LIST, &[three, four, a]);
    let descriptor = words(s, TypeId::LIST, &[three, three, first]);
    let address = data.as_ptr::<u8>().wrapping_add(heap::OBJECT_HEADER_SIZE);
    let payload = words(s, TypeId::LIST, &[four, four, Value::from_ptr(address)]);
    warm_call_journal(s, resume);
    (vm, resume, [first, second, short, descriptor, payload])
}

#[test]
fn scalar_call_store_reads_a_live_older_list_and_rebinds_without_a_generation_change() {
    let run = |closed: bool| {
        let (mut vm, resume, [first, second, ..]) = borrowed_call_journal(4);
        let s = &mut vm.state;
        let clock = s.registers.get_generation_epoch(5);
        let loan = Value::cbgr_regref(5, clock.0, false);
        let output = s.get_reg(Reg(17));
        s.set_reg(Reg(5), loan);
        let mut results = List::new();
        for (input, data, expected) in [
            (first, [5., 7., 11., 13.], [20., 24., 32., 36.]),
            (second, [1., 2., 3., 4.], [4., 6., 8., 10.]),
        ] {
            prepare(s);
            s.registers.set_absolute(5, input);
            s.config.max_instructions = 160 + WITH_CALL;
            if closed {
                let elided = s.heap.stats().elided_allocs;
                #[cfg(feature = "heap_census")]
                let visits = terminal_visits(s);
                step(s);
                assert_eq!((s.pc(), s.global_instruction_count), (resume, 160 + WITH_CALL));
                assert_eq!(s.heap.stats().elided_allocs - elided, 6);
                #[cfg(feature = "heap_census")]
                assert_eq!(terminal_visits(s), [visits[0] + 4, visits[1]]);
            } else {
                s.config.max_instructions -= 1;
                refuse_lists(s, [input, output]);
                s.config.max_instructions = 0;
            }
            finish_call_journal(s, resume);
            assert_eq!(s.get_reg(Reg(5)).bits(), loan.bits());
            assert_eq!(s.get_reg(Reg(17)).bits(), output.bits());
            assert_eq!(s.registers.get_absolute(5).bits(), input.bits());
            assert_eq!(s.registers.get_generation_epoch(5), clock);
            let words = snapshot_lists(s, [input, output]);
            let bits = |n| Value::from_f64(n).bits();
            assert_eq!(&words.as_slice()[..4], &data.map(bits));
            assert_eq!(&words.as_slice()[4..], &expected.map(bits));
            assert_eq!(s.get_reg(Reg(6)).try_as_f64(), Some(expected[3]));
            assert_eq!(s.get_reg(Reg(10)).try_as_f64(), Some(-expected[3]));
            for i in 0..SLOTS {
                let value = (!matches!(i, 5 | 17)).then(|| s.get_reg(Reg(i)).bits());
                let generation = s.registers.get_generation_epoch(s.reg_base() + u32::from(i));
                results.push((value, generation));
            }
        }
        results
    };
    assert_eq!(run(true), run(false));
}

#[test]
fn scalar_call_store_rechecks_loan_authority_extent_and_storage_before_any_write() {
    use crate::interpreter::dispatch_table::handlers::cbgr_helpers::CBGR_NO_CHECK_GENERATION;
    enum Loss {
        Stale, Mutable, SameFrame, NoCheck, OutOfScope, Disabled, Nested, OutputLoan,
        LateBounds, DescriptorAsBacking, PayloadAlias,
    }
    for loss in [
        Loss::Stale, Loss::Mutable, Loss::SameFrame, Loss::NoCheck, Loss::OutOfScope,
        Loss::Disabled,
        Loss::Nested, Loss::OutputLoan, Loss::LateBounds, Loss::DescriptorAsBacking,
        Loss::PayloadAlias,
    ] {
        // Repeatedly writing output[0] also keeps a three-word descriptor
        // in bounds. Aliasing must independently prevent the first store.
        let (mut vm, _, [first, _, short, descriptor, payload]) = borrowed_call_journal(7);
        let s = &mut vm.state;
        let generation = s.registers.get_generation(5);
        let mut loan = Value::cbgr_regref(5, generation, false);
        let mut input = first;
        let mut output = s.get_reg(Reg(17));
        s.registers.set_absolute(5, input);
        match loss {
            Loss::Stale => s.registers.bump_generation(5),
            Loss::Mutable => loan = Value::cbgr_regref(5, generation, true),
            Loss::SameFrame => {
                let here = s.reg_base() + 18;
                s.registers.set_absolute(here, input);
                loan = Value::cbgr_regref(here, s.registers.get_generation(here), false);
            }
            Loss::NoCheck => loan = Value::cbgr_regref(5, CBGR_NO_CHECK_GENERATION, false),
            Loss::OutOfScope => {
                loan = Value::cbgr_regref(s.registers.top() as u32, generation, false);
            }
            Loss::Disabled => s.config.cbgr_enabled = false,
            Loss::Nested => {
                s.registers.set_absolute(7, input);
                let inner = Value::cbgr_regref(7, s.registers.get_generation(7), false);
                s.registers.set_absolute(5, inner);
            }
            Loss::OutputLoan => {
                s.registers.set_absolute(7, output);
                let write = Value::cbgr_regref(7, s.registers.get_generation(7), false);
                s.set_reg(Reg(17), write);
            }
            Loss::LateBounds | Loss::PayloadAlias => {
                input = if matches!(loss, Loss::LateBounds) { short } else { payload };
                s.registers.set_absolute(5, input);
            }
            Loss::DescriptorAsBacking => {
                output = descriptor;
                s.set_reg(Reg(17), output);
            }
        }
        s.set_reg(Reg(5), loan);
        let older = |s: &InterpreterState| [5, 7].map(|r| {
            (s.registers.get_absolute(r).bits(), s.registers.get_generation_epoch(r))
        });
        let before = older(s);
        refuse_lists(s, [input, output]);
        assert_eq!(older(s), before);
    }
}

#[test]
fn scalar_call_store_declines_an_older_immutable_argument_sharing_output_storage() {
    for same_descriptor in [true, false] {
        let (mut vm, _, _, _) = call_journal(false);
        let s = &mut vm.state;
        let input = s.get_reg(Reg(5));
        if same_descriptor {
            s.set_reg(Reg(17), input);
        }
        let before = snapshot(s);
        let parent = 5;
        assert!(parent < s.reg_base());
        s.registers.set_absolute(parent, input);
        let generation = s.registers.get_generation(parent);
        let reference = Value::cbgr_regref(parent, generation, false);
        s.set_reg(Reg(5), reference);
        check_physical_new(s);
        assert_eq!(s.registers.get_generation(parent), generation);
        assert_eq!(s.registers.get_absolute(parent).bits(), input.bits());
        s.set_reg(Reg(5), input);
        assert_eq!(snapshot(s), before);
    }
}

#[test]
fn scalar_call_store_checks_the_readers_extent_before_forwarding() {
    // Store into output[3] on every turn. Both descriptors address the
    // same backing. Only the long reader may see the staged value 8.
    for shortened in [false, true] {
        let (mut vm, resume, short, _) = call_journal_at(13);
        let s = &mut vm.state;
        s.config.max_instructions = 160 + WITH_CALL;
        if shortened {
            s.set_reg(Reg(5), short);
            refuse(s);
        } else {
            let old = s.heap.stats().elided_allocs;
            step(s);
            assert_eq!((s.pc(), s.global_instruction_count), (resume, 160 + WITH_CALL));
            assert_eq!(s.heap.stats().elided_allocs - old, 6);
            // 4, 6, 8, 2 * (1 + 8). A stale read of the warm list
            // would double 1 + 18 instead.
            assert_eq!(s.get_reg(Reg(6)).try_as_f64(), Some(18.));
            for r in [5, 17] {
                let list = DirectList::borrow(s, s.get_reg(Reg(r))).unwrap();
                assert_eq!(list.get(3).unwrap().try_as_f64(), Some(18.));
            }
        }
    }
}

#[test]
fn scalar_call_store_rechecks_each_recording_gate_after_warmup() {
    use crate::interpreter::autodiff_record::{HessianInput, ScalarRecording};
    for gate in 0..3 {
        let (mut vm, _, _, _) = call_journal(false);
        let s = &mut vm.state;
        // Exercise each gate alone. No tape callback or data pointer is
        // used here. The only charged instruction must be physical New.
        match gate {
            0 => s.grad_recording = true,
            1 => {
                s.scalar_recording = Some(ScalarRecording::Forward {
                    depth: s.call_stack.depth(),
                });
            }
            _ => {
                s.hessian_input = Some(HessianInput {
                    owner: 0,
                    generation: 1,
                    epoch: 0,
                    data: 0,
                    len: 0,
                });
            }
        }
        refuse(s);
    }
}

#[test]
fn scalar_call_store_checks_the_combined_clock_before_commit() {
    // The constructor and the body each fit in isolation on both paths.
    // Only the final addition overflows in the second case. Stop exactly
    // at the first dispatch to avoid charging the continuation at MAX.
    for limit in [0, u64::MAX] {
        for overflow in [false, true] {
            let (mut vm, resume, _, _) = call_journal(false);
            let s = &mut vm.state;
            let start = u64::MAX - WITH_CALL + u64::from(overflow);
            s.global_instruction_count = start;
            s.config.max_instructions = limit;
            let before = snapshot(s);
            let old = s.heap.stats().elided_allocs;
            #[cfg(feature = "heap_census")]
            let visits = terminal_visits(s);
            step(s);
            if overflow {
                assert_eq!(s.global_instruction_count, start + 1);
                assert_ne!(s.pc(), resume);
                assert!(s.get_reg(Reg(1)).is_regular_ptr());
                assert_eq!(s.heap.stats().elided_allocs, old);
                assert_eq!(snapshot(s), before);
                #[cfg(feature = "heap_census")]
                assert_eq!(terminal_visits(s), visits);
            } else {
                assert_eq!((s.pc(), s.global_instruction_count), (resume, u64::MAX));
                assert_eq!(s.heap.stats().elided_allocs - old, 6);
                assert_ne!(snapshot(s), before);
                #[cfg(feature = "heap_census")]
                assert_eq!(terminal_visits(s), [visits[0] + 4, visits[1]]);
            }
        }
    }
}

fn nested_image(edit: fn(&mut List<I>)) -> (crate::VbcModule, u32) {
    program(false, SLOTS, false, |m, code| {
        let field = |field_idx| I::SetF { obj: Reg(11), field_idx, value: Reg(12) };
        let add =
            |dst, b| I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(dst), a: Reg(6), b: Reg(b) };
        let release = || I::DropTyped { src: Reg(10), type_ref: OWNER };
        code[3] = I::LoadI { dst: Reg(2), value: 2 };
        code[9] = I::TryBegin { handler_offset: 49 - 9 };
        code[13] = I::JmpIf { cond: Reg(2), offset: 46 - 13 };
        // Each child sees prior stores to the same list. The parent reads
        // the final child store before writing its own output.
        drop(code.splice(
            16..26,
            [
                I::GetE { dst: Reg(6), arr: Reg(5), idx: Reg(4) },
                I::New { dst: Reg(11), type_id: CELL.0, field_count: 3 },
                I::LoadI { dst: Reg(12), value: 0 },
                field(0),
                I::LoadI { dst: Reg(12), value: 3 },
                field(1),
                I::LoadFalse { dst: Reg(12) },
                field(2),
                I::Call { dst: Reg(11), func_id: PASS.0, args: RegRange::new(Reg(11), 1) },
                I::Mov { dst: Reg(10), src: Reg(11) },
                I::TryBegin { handler_offset: 40 - 26 },
                I::BindMethodReceiver { type_ref: OWNER },
                I::CallM {
                    dst: Reg(11),
                    receiver: Reg(10),
                    method_id: m.intern_string("dyn:returning.Step.advance").0,
                    args: RegRange::default(),
                },
                I::IsVar { dst: Reg(12), value: Reg(11), tag: 0 },
                I::JmpIf { cond: Reg(12), offset: 37 - 30 },
                I::GetVariantData { dst: Reg(13), variant: Reg(11), field: 0 },
                I::Mov { dst: Reg(14), src: Reg(13) },
                I::GetE { dst: Reg(9), arr: Reg(5), idx: Reg(14) },
                add(6, 9),
                I::SetE { arr: Reg(5), idx: Reg(4), value: Reg(6) },
                I::Jmp { offset: 27 - 36 },
                release(),
                I::TryEnd,
                I::Jmp { offset: 42 - 39 },
                release(),
                I::RethrowException,
                I::GetE { dst: Reg(9), arr: Reg(5), idx: Reg(4) },
                add(9, 9),
                I::SetE { arr: Reg(17), idx: Reg(4), value: Reg(9) },
                I::Jmp { offset: 10 - 45 },
            ],
        ));
        edit(code);
    })
}

fn nested_pcs(m: &crate::VbcModule) -> [usize; 52] {
    let base = m.get_function(CALLER).unwrap().bytecode_offset as usize;
    let mut cursor = base;
    std::array::from_fn(|_| {
        let pc = cursor - base;
        decode_instruction(&m.bytecode, &mut cursor).unwrap();
        pc
    })
}

#[test]
fn nested_cycles_keep_their_own_entry_latch_and_unwind_edges() {
    use crate::interpreter::transient::Cycle;
    let check = |edit: fn(&mut List<I>)| {
        let (m, _) = nested_image(edit);
        let pc = nested_pcs(&m);
        let caller = m.get_function(CALLER)?;
        let start = caller.bytecode_offset as usize;
        let wire = m.bytecode.get(start..start + caller.bytecode_length as usize)?;
        let mut ty = Default::default();
        encode_type_ref(&m.get_function(PASS)?.return_type, &mut ty);
        let split = Cycle::nesting_probe(
            &m,
            CALLER,
            FunctionId(0),
            [(pc[0], pc[10]), (pc[17], pc[27])],
            |end, cond, owner, landing| cleanup(wire, end, cond, owner, landing, &ty),
        )?;
        assert_eq!(split, [pc[15], pc[17], pc[42], pc[45]]);
        Some(())
    };
    assert!(check(|_| {}).is_some());
    for edit in [
        // External entry, interior branch, non-local exception, wrong exit.
        (|c: &mut List<I>| c[6] = I::Jmp { offset: 27 - 6 }) as fn(&mut List<I>),
        |c| c[16] = I::Jmp { offset: 33 - 16 },
        |c| c[26] = I::TryBegin { handler_offset: 49 - 26 },
        |c| c[30] = I::JmpIf { cond: Reg(12), offset: 46 - 30 },
        |c| c[36] = I::Jmp { offset: 10 - 36 },
        |c| c[37] = I::DropTyped { src: Reg(0), type_ref: OWNER },
        |c| c[38] = I::Nop,
        |c| c[33] = I::TryEnd,
        |c| c[41] = I::RetV,
        // Leaking an owner or a result prevents independent retirement.
        |c| c[33] = I::Mov { dst: Reg(9), src: Reg(0) },
        |c| c[16] = I::Mov { dst: Reg(6), src: Reg(11) },
        |c| c[42] = I::Mov { dst: Reg(9), src: Reg(11) },
        |c| c[43] = I::Mov { dst: Reg(0), src: Reg(9) },
    ] {
        assert!(check(edit).is_none());
    }
}

#[test]
fn nested_commits_preserve_prior_stores_on_a_late_child_budget_miss() {
    const CHILD: u64 = 12 + 3 * (24 + 4) + 20;
    const TURN: u64 = 24 + 1 + CHILD + 4;
    const SECOND: u64 = 160 + 12 + TURN + 24 + 1;
    const END: u64 = 160 + 12 + 2 * TURN + 20;
    let (m, resume) = nested_image(|_| {});
    let pcs = nested_pcs(&m);
    let run = |counted: bool| {
        let mut vm = frames(&m, SLOTS);
        let s = &mut vm.state;
        let inputs = |s: &mut InterpreterState| {
            for (r, values) in [(5, &[1., 2., 3.][..]), (17, &[0., 0.][..])] {
                let numbers = List::from_iter(values.iter().copied().map(Value::from_f64));
                let data = words(s, TypeId::UNIT, numbers.as_slice());
                let n = Value::from_i64(numbers.len() as i64);
                let list = words(s, TypeId::LIST, &[n, n, data]);
                s.set_reg(Reg(r), list);
            }
            prepare(s);
        };
        let until = |s: &mut InterpreterState, pc: u32, end: u64| {
            for _ in 0..END {
                if (s.call_stack.depth(), s.pc(), s.global_instruction_count) == (2, pc, end) {
                    return;
                }
                step(s);
            }
            panic!("did not reach {pc} at {end}");
        };
        inputs(s);
        for _ in 0..4 {
            prepare(s);
            until(s, resume, END);
        }
        inputs(s);
        s.config.count_instructions = counted;
        s.config.max_instructions = SECOND + CHILD - 1;
        let versions =
            |s: &InterpreterState| [0, 10].map(|r| s.registers.get_generation(s.reg_base() + r));
        let before = versions(s);
        until(s, pcs[17] as u32, SECOND);
        let first = snapshot(s);
        assert_eq!(
            first.as_slice(),
            [7., 2., 3., 14., 0.].map(|x| Value::from_f64(x).bits()).as_slice()
        );
        assert_eq!(versions(s), [before[0], before[1] + 1]);
        assert!(s.exception_handlers.peek().is_some());
        let owner = s.get_reg(Reg(0));
        assert!(owner.is_regular_ptr() && s.heap.contains(owner.as_ptr()));
        // The second child cannot publish even its first store. Only its
        // physical New is paid. Parent and child now coexist on the heap.
        step(s);
        assert_eq!((s.pc(), s.global_instruction_count), (pcs[18] as u32, SECOND + 1));
        let child = s.get_reg(Reg(11));
        assert!(child.is_regular_ptr() && s.heap.contains(child.as_ptr()));
        assert_ne!(child.bits(), owner.bits());
        assert_eq!(snapshot(s), first);
        assert_eq!(versions(s), [before[0], before[1] + 1]);
        s.config.max_instructions = 0;
        until(s, resume, END);
        assert!(s.exception_handlers.peek().is_none());
        assert_eq!(versions(s), [before[0] + 1, before[1] + 2]);
        snapshot(s)
    };
    let counted = run(true);
    assert_eq!(
        counted.as_slice(),
        [7., 21., 3., 14., 42.].map(|x| Value::from_f64(x).bits()).as_slice()
    );
    assert_eq!(run(false), counted);
}
