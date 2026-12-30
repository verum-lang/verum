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
    let mut values = List::new();
    for r in [5, 17] {
        let owner = DirectList::borrow(s, s.get_reg(Reg(r))).unwrap();
        for i in 0..owner.len() {
            values.push(owner.get(i as i64).unwrap().bits());
        }
    }
    values
}

fn refuse(s: &mut InterpreterState) {
    let old = snapshot(s);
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
    assert_eq!(snapshot(s), old);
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
