//! High physical slots, a two-arm join and retirement before redefinition.
//! The access set is the union of both arms, regardless of their order.
use super::*;
use crate::{
    bytecode::{decode_instruction, encode_instructions_with_fixup},
    instruction::{CompareOp, Instruction as I},
};

const FRAME: u16 = 320;
const RECEIVER: Reg = Reg(81);
const ROLE: [Reg; 3] = [Reg(77), Reg(78), Reg(52)];
const INDEX: Reg = Reg(82);
const TEST: Reg = Reg(146); // collides with INDEX
const LIST: Reg = Reg(144);
const SCRATCH: Reg = Reg(141); // collides with the producer result

fn fixture(
    count: usize,
    invert: bool,
    other: Reg,
    near_wrap: bool,
) -> (Interpreter, super::super::super::ProjectionEdge, u32) {
    let mut module = VbcModule::new("sparse".into());
    let mut f = FunctionDescriptor::new(module.intern_string("diamond"));
    f.id = FunctionId(0);
    f.register_count = FRAME;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    let mut ops = List::from_iter([
        I::Nop,
        I::Mov {
            dst: INDEX,
            src: ROLE[2],
        },
        I::LoadI {
            dst: TEST,
            value: 0,
        },
        I::CmpI {
            op: CompareOp::Eq,
            dst: TEST,
            a: INDEX,
            b: TEST,
        },
        I::Nop,
        I::GetE {
            dst: SCRATCH,
            arr: LIST,
            idx: INDEX,
        },
    ]);
    // Eight fixed roles above. No individual block exceeds the SSA bound.
    let extras = count - 8;
    let extra = |i: usize| I::LoadI {
        dst: Reg(200 + i as u16),
        value: i as i64,
    };
    ops.extend((0..extras / 2).map(extra));
    let jump = ops.len();
    ops.push(I::Nop);
    let right = ops.len();
    let offset = (right - 4) as i32;
    ops[4] = if invert {
        I::JmpIf { cond: TEST, offset }
    } else {
        I::JmpNot { cond: TEST, offset }
    };
    ops.push(I::LoadI {
        dst: other,
        value: 5,
    });
    ops.extend((extras / 2..extras).map(extra));
    let join = ops.len();
    ops[jump] = I::Jmp {
        offset: (join - jump) as i32,
    };
    ops.push(I::DropTyped {
        src: SCRATCH,
        type_ref: TypeRef::Concrete(TypeId::INT),
    });
    ops.push(I::Mov {
        dst: SCRATCH,
        src: INDEX,
    });
    let close = ops.len();
    ops.push(I::Jmp {
        offset: -(close as i32),
    });
    ops.push(I::Ret { value: SCRATCH });
    f.bytecode_length = encode_instructions_with_fixup(&ops, &mut module.bytecode) as u32;
    let mut pc = 0;
    let pcs = List::from_iter(ops.iter().map(|_| {
        let at = pc;
        decode_instruction(&module.bytecode, &mut pc).unwrap();
        at
    }));
    module.add_function(f);
    module.header.function_table_count = 1;
    let mut vm = InterpreterImage::decode(&serialize_module(&module).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let state = &mut vm.state;
    assert!(!state.transient.enter(0, &state.module));
    state
        .call_stack
        .push_frame(FunctionId(0), FRAME, 0, Reg(0))
        .unwrap();
    if near_wrap {
        // The real frame push below also advances the generation once.
        state
            .registers
            .seed_observer_generation(SCRATCH.0, GEN_MAX - 2);
    }
    state.registers.push_frame(FRAME);
    validate_frame_parameter_convention(state).unwrap();
    state.config.count_instructions = false;
    let data = words(
        state,
        TypeId::UNIT,
        &[Value::from_i64(3), Value::from_i64(4)],
    );
    let two = Value::from_i64(2);
    let list = words(state, TypeId::LIST, &[two, two, data]);
    state.set_reg(LIST, list);
    state.set_reg(Reg(13), Value::from_i64(33));
    let start = pcs[1] as u32;
    let edge = state
        .transient
        .indexed_reads
        .link_projection(
            &state.module,
            FunctionId(0),
            start,
            ROLE[2],
            [ROLE[0], ROLE[1]],
            Some(transient::Cycle {
                receiver: RECEIVER,
                header: 0,
                close: pcs[close],
                leaders: List::from_iter([pcs[5], pcs[right], pcs[join]]),
                exits: Default::default(),
            }),
        )
        .unwrap();
    assert!(edge.graph.is_some());
    (vm, edge, start)
}

#[test]
fn both_branch_orders_match_every_physical_slot_and_generation() {
    for count in [63, 64, 65] {
        for invert in [false, true] {
            for order in [[0, 1], [1, 0]] {
                let (mut vm, edge, start) = fixture(count, invert, SCRATCH, false);
                let s = &mut vm.state;
                let items = order.map(Value::from_i64);
                let mut prefix = FrameSlots::new(FRAME).unwrap();
                let bits = prefix.insert(RECEIVER).unwrap()
                    | prefix.insert(ROLE[0]).unwrap()
                    | prefix.insert(ROLE[1]).unwrap();
                let body = edge.closed_body(s, 0, RECEIVER, ROLE, &items, prefix.set(bits));
                if count > 64 {
                    assert!(body.is_none());
                    assert_eq!((s.pc(), s.global_instruction_count), (0, 0));
                    continue;
                }
                let body = body.unwrap();
                assert_eq!(body.accessed().count_ones() as usize, count);
                let steps = body.steps();
                let mut copy = crate::interpreter::RegisterFile::new();
                copy.push_frame(FRAME);
                for r in 0..FRAME {
                    copy.set(0, Reg(r), s.get_reg(Reg(r)));
                }
                replay(&body, &mut copy).unwrap();
                assert_eq!(
                    copy.get_generation(141),
                    s.registers.get_generation(141) + 2
                );
                assert_eq!(copy.get(0, Reg(13)).as_i64(), 33);
                for item in items {
                    s.set_reg(ROLE[1], Value::from_bool(false));
                    s.set_reg(ROLE[2], item);
                    s.set_pc(start);
                    for _ in 0..64 {
                        let pc = s.pc();
                        let op = s.module.bytecode[pc as usize];
                        s.set_pc(pc + 1);
                        s.global_instruction_count += 1;
                        DISPATCH_TABLE[op as usize](s).unwrap();
                        if s.pc() == 0 {
                            break;
                        }
                    }
                    assert_eq!(s.pc(), 0);
                }
                assert_eq!(s.global_instruction_count, steps);
                for r in 0..FRAME {
                    assert_eq!(copy.get(0, Reg(r)).bits(), s.get_reg(Reg(r)).bits(), "r{r}");
                    assert_eq!(
                        copy.get_generation_epoch(u32::from(r)),
                        s.registers.get_generation_epoch(u32::from(r)),
                        "r{r}"
                    );
                }
            }
        }
    }
}

#[test]
fn unvisited_root_alias_high_prefix_and_exhausted_generation_decline() {
    let items = [Value::from_i64(0); 2];
    for invalid in [LIST, ROLE[0]] {
        let (mut vm, edge, _) = fixture(63, false, invalid, false);
        let s = &mut vm.state;
        assert!(
            edge.closed_body(s, 0, RECEIVER, ROLE, &items, 0u64)
                .is_none()
        );
    }
    let (mut vm, edge, _) = fixture(63, false, SCRATCH, true);
    let s = &mut vm.state;
    let mut prefix = FrameSlots::new(FRAME).unwrap();
    let hidden = prefix.insert(SCRATCH).unwrap();
    assert!(
        edge.closed_body(s, 0, RECEIVER, ROLE, &items, prefix.set(hidden))
            .is_none()
    );
    let body = edge
        .closed_body(s, 0, RECEIVER, ROLE, &items, 0u64)
        .unwrap();
    assert!(!body.accepts_slots());
    assert_eq!(s.registers.get_generation(141), GEN_MAX - 1);
}
