//! Real Bind, projected step and optional unary CallM. Exercise the graph
//! separately from the owner commit, warming its method exclusively
//! through ordinary Tier 0 dispatch.
use super::*;
use crate::interpreter::{InterpreterError, dispatch_table::DISPATCH_TABLE, transient::Cycle};

const WIDTH: u16 = 10;
const INCOMING: [Reg; 3] = [Reg(1), Reg(2), Reg(2)];
const TAKEN: u64 = 12;
const SKIPPED: u64 = 4;
const SKIP: i64 = 10;

fn image(dst: Reg) -> Interpreter {
    let mut vm = fixture_with(40, Loop::Borrowed, |m| {
        let selector = m.intern_string("Float.scale");
        let caller = &mut m.functions[CALLER.0 as usize];
        caller.register_count = WIDTH;
        let start = caller.bytecode_offset as usize;
        let mut pc = start;
        let mut ops = List::new();
        for _ in 0..5 {
            ops.push(decode_instruction(&m.bytecode, &mut pc).unwrap());
        }
        ops[3] = I::JmpIf {
            cond: Reg(2),
            offset: 14 - 3,
        };
        let float = TypeRef::Concrete(TypeId::FLOAT);
        ops.extend([
            I::Mov {
                dst: Reg(6),
                src: Reg(2),
            },
            I::CmpI {
                op: CompareOp::Eq,
                dst: Reg(7),
                a: Reg(6),
                b: Reg(8),
            },
            I::JmpIf {
                cond: Reg(7),
                offset: 13 - 7,
            },
            I::LoadI {
                dst: Reg(4),
                value: 1,
            },
            I::GetE {
                dst: Reg(3),
                arr: Reg(5),
                idx: Reg(4),
            },
            I::CallM {
                dst,
                receiver: Reg(3),
                method_id: selector.0,
                args: RegRange::default(),
            },
            I::Mov {
                dst: Reg(9),
                src: Reg(4),
            },
            I::DropTyped {
                src: Reg(4),
                type_ref: float.clone(),
            },
            I::Jmp { offset: -13 },
            I::GetF {
                dst: Reg(2),
                obj: Reg(0),
                field_idx: 0,
            },
            I::Ret { value: Reg(2) },
        ]);
        m.bytecode.truncate(start);
        caller.bytecode_length = encode_instructions_with_fixup(&ops, &mut m.bytecode) as u32;
        let mut f = FunctionDescriptor::new(selector);
        f.id = FunctionId(2);
        f.register_count = 2;
        f.has_source_body = true;
        f.return_type = float.clone();
        f.params.push(ParamDescriptor {
            name: m.intern_string("self"),
            type_ref: float.clone(),
            ..Default::default()
        });
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(
            &[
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
            ],
            &mut m.bytecode,
        ) as u32;
        m.add_function(f);
        m.header.function_table_count = 3;
    });
    vm.state.set_reg(Reg(8), Value::from_i64(SKIP));
    vm
}

fn warm() -> Interpreter {
    let mut vm = image(Reg(4));
    let s = &mut vm.state;
    s.transient.leave(false);
    // The original ROUND includes ten opcodes from Mov through the latch.
    let budget = 4 * (ROUND - 10 + TAKEN);
    s.config.max_instructions = budget;
    assert!(matches!(
        dispatch_loop_table(s),
        Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == budget + 1
    ));
    assert_eq!((s.pc(), s.call_stack.depth()), (0, 1));
    assert_eq!(s.get_reg(Reg(9)).try_as_f64(), Some(4.0));
    assert!(!s.transient.enter(0, &s.module));
    s.global_instruction_count = 0;
    s.config.max_instructions = 0;
    vm
}

fn wire(s: &mut InterpreterState, item: Value) {
    let f = s.module.get_function(CALLER).unwrap();
    let code = &s.module.bytecode[f.bytecode_offset as usize..];
    let mut pc = 0;
    for _ in 0..5 {
        decode_instruction(code, &mut pc).unwrap();
    }
    s.config.count_instructions = true;
    s.set_reg(Reg(2), item);
    s.set_pc(pc as u32);
    for _ in 0..TAKEN {
        validate_frame_parameter_convention(s).unwrap();
        let f = s
            .module
            .get_function(s.call_stack.current().unwrap().function)
            .unwrap();
        let op = s.module.bytecode[(f.bytecode_offset + s.pc()) as usize];
        s.global_instruction_count += 1;
        s.set_pc(s.pc() + 1);
        assert!(matches!(
            DISPATCH_TABLE[op as usize](s).unwrap(),
            DispatchResult::Continue
        ));
        if s.pc() == 0 && s.call_stack.depth() == 1 {
            return;
        }
    }
    panic!("failed to rejoin the original binding");
}

fn snapshot(s: &InterpreterState) -> [(u64, (u32, u16)); WIDTH as usize] {
    std::array::from_fn(|i| {
        (
            s.get_reg(Reg(i as u16)).bits(),
            s.registers.get_generation_epoch(i as u32),
        )
    })
}

#[test]
fn only_taken_methods_charge_the_wire_and_retire_caller_and_callee_slots() {
    let mut fast = warm();
    let mut slow = warm();
    let a = &mut fast.state;
    let b = &mut slow.state;
    let before = snapshot(a);
    let edge = Cycle::method_projection_probe(a, ID, true).unwrap();
    let items = [8, SKIP, 12].map(Value::from_i64);
    let steps = TAKEN * 2 + SKIPPED;
    a.config.max_instructions = steps;
    let body = edge.closed_body(a, 0, Reg(0), INCOMING, &items, 0).unwrap();
    assert_eq!(body.steps(), steps);
    assert_eq!(
        body.written(),
        (1 << 2) | (1 << 3) | (1 << 4) | (1 << 6) | (1 << 7) | (1 << 9)
    );
    assert_eq!(body.frame_increments(), &[6, 4]);
    use crate::interpreter::registers::LoopFrames;
    let frames = LoopFrames {
        transfer: 2,
        width: SLOTS,
        turns: 3,
        step_drop: Some(Reg(0)),
        exit_drop: Some(Reg(0)),
    };
    assert!(body.accepts_slots());
    assert!(
        a.registers
            .can_retire_loop(u32::from(WIDTH), frames, body.frame_increments())
    );
    // The first inactive slot needs 2 + 4 * 3 producer reservations and six
    // method increments. Either reservation in isolation would miss this.
    for spare in [19, 20] {
        use crate::interpreter::{RegisterFile, registers::GEN_MAX};
        let mut copy = RegisterFile::with_capacity(32);
        copy.seed_observer_generation(WIDTH, GEN_MAX - spare);
        copy.push_frame(WIDTH);
        copy.prepare_entry();
        assert_eq!(
            copy.can_retire_loop(u32::from(WIDTH), frames, body.frame_increments()),
            spare == 20
        );
    }
    assert_eq!(snapshot(a), before);
    // Publish just the tested body. Neither VM enters a production owner
    // commit here. The counted reference starts at the same projection Mov.
    let publish = body.seal(LoopFrames {
        width: 0,
        transfer: 0,
        turns: 0,
        step_drop: None,
        exit_drop: None,
    });
    publish(&mut a.registers);
    for item in items {
        wire(b, item);
    }
    assert_eq!(steps, b.global_instruction_count);
    assert_eq!(a.registers.get_generation(4), before[4].1.0 + 2);
    assert!(a.get_reg(Reg(4)).is_unit());
    for r in [0, 1, 5] {
        assert_eq!(a.get_reg(Reg(r)).bits(), before[usize::from(r)].0);
    }
    for r in [2, 3, 4, 6, 7, 8, 9] {
        assert_eq!(a.get_reg(Reg(r)).bits(), b.get_reg(Reg(r)).bits(), "R{r}");
    }
    for s in [&mut *a, &mut *b] {
        s.registers.push_frame(2);
    }
    for slot in 0..u32::from(WIDTH + 2) {
        assert_eq!(
            a.registers.get_generation_epoch(slot),
            b.registers.get_generation_epoch(slot)
        );
    }
}

#[test]
fn rejected_and_accepted_method_links_preserve_physical_observer_capacity() {
    let vm = image(Reg(4));
    Cycle::verify_method_capacity(&vm.state.module, CALLER, ID);
}

#[test]
fn cold_bypass_needs_no_method_and_untaken_root_conflict_is_rejected() {
    for dst in [Reg(4), Reg(5)] {
        let mut vm = image(dst);
        let s = &mut vm.state;
        let before = snapshot(s);
        let edge = Cycle::method_projection_probe(s, ID, dst == Reg(4));
        if dst == Reg(5) {
            assert!(edge.is_none());
            assert_eq!(before, snapshot(s));
            continue;
        }
        let edge = edge.unwrap();
        let body = edge
            .closed_body(s, 0, Reg(0), INCOMING, &[Value::from_i64(SKIP)], 0)
            .unwrap();
        assert_eq!(body.steps(), SKIPPED);
        assert_eq!(body.written(), (1 << 2) | (1 << 6) | (1 << 7));
        // Even a fully skipped turn depends on admission of the cold
        // receiver, destination, owner root and scalar comparison input.
        assert_eq!(body.accessed(), (1 << WIDTH) - 1);
        assert!(body.frame_increments().is_empty());
        assert!(
            edge.closed_body(s, 0, Reg(0), INCOMING, &[Value::from_i64(0)], 0)
                .is_none()
        );
        assert_eq!(before, snapshot(s));
    }
}

#[test]
fn late_method_guard_or_last_missing_opcode_discards_every_turn() {
    let mut vm = warm();
    let s = &mut vm.state;
    let edge = Cycle::method_projection_probe(s, ID, true).unwrap();
    let items = [SKIP, 12].map(Value::from_i64);
    let before = snapshot(s);
    s.config.max_instructions = SKIPPED + TAKEN - 1;
    assert!(
        edge.closed_body(s, 0, Reg(0), INCOMING, &items, 0)
            .is_none()
    );
    assert_eq!(before, snapshot(s));
    s.config.max_instructions += 1;
    assert!(
        edge.closed_body(s, 0, Reg(0), INCOMING, &items, 0)
            .is_some()
    );
    let data = allocate(s, TypeId(42_317), &[Value::from_i64(0), Value::from_i64(2)]);
    let two = Value::from_i64(2);
    let list = allocate(s, TypeId::LIST, &[two, two, data]);
    s.set_reg(Reg(5), list);
    let before = snapshot(s);
    assert!(
        edge.closed_body(s, 0, Reg(0), INCOMING, &items[..1], 0)
            .is_some()
    );
    assert!(
        edge.closed_body(s, 0, Reg(0), INCOMING, &items, 0)
            .is_none()
    );
    assert_eq!(before, snapshot(s));
    assert_eq!(
        (s.pc(), s.global_instruction_count, s.call_stack.depth()),
        (0, 0, 1)
    );
}
