//! Exercise SSA classification and publication through the actual wire graph.
use super::super::{
    FunctionId, MAX_SMALL_INT, MIN_SMALL_INT, TypeId, TypeRef, VbcModule,
    indexed_borrow::{list, wire},
};
use super::{Flow, I, InterpreterState, Maybe, Reg, Value, decode_instruction, run, transient};
use crate::{
    FunctionDescriptor, bytecode::encode_instructions_with_fixup, instruction::BinaryIntOp,
    interpreter::InterpreterError,
};
use std::sync::Arc;

const SLOTS: u16 = 11;
const COST: u64 = 8;
const FACTOR: i64 = (1 << 31) + 13;
const ENTRY: i64 = (1 << 26) + 17;

fn link(factor: i64, after_copy: I) -> Maybe<(VbcModule, Flow, u32)> {
    let ops = [
        I::LoadUnit { dst: Reg(6) },
        I::GetE {
            dst: Reg(2),
            arr: Reg(0),
            idx: Reg(1),
        },
        I::LoadI {
            dst: Reg(3),
            value: factor,
        },
        I::BinaryI {
            op: BinaryIntOp::Mul,
            dst: Reg(4),
            a: Reg(2),
            b: Reg(3),
        },
        I::Mov {
            dst: Reg(5),
            src: Reg(4),
        },
        after_copy,
        I::BinaryI {
            op: BinaryIntOp::Mod,
            dst: Reg(5),
            a: Reg(5),
            b: Reg(7),
        },
        I::CvtIF {
            dst: Reg(5),
            src: Reg(5),
        },
        I::Jmp {
            offset: -(COST as i32),
        },
    ];
    assemble(&ops, &[])
}

fn assemble(ops: &[I], leaders: &[usize]) -> Maybe<(VbcModule, Flow, u32)> {
    let mut m = VbcModule::new("wide_cycle".into());
    let mut f = FunctionDescriptor::new(m.intern_string("body"));
    f.id = FunctionId(0);
    f.register_count = SLOTS;
    encode_instructions_with_fixup(ops, &mut m.bytecode);
    f.bytecode_length = m.bytecode.len() as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    let mut close = 0;
    decode_instruction(&m.bytecode, &mut close).unwrap();
    let start = close;
    let mut targets = verum_common::List::new();
    for i in 1..ops.len() - 1 {
        if leaders.contains(&i) {
            targets.push(close);
        }
        decode_instruction(&m.bytecode, &mut close).unwrap();
    }
    let scope = transient::Cycle {
        header: 0,
        receiver: Reg(9),
        close,
        leaders: targets,
        exits: Default::default(),
    };
    let flow = Flow::link(&m.bytecode, start, SLOTS, scope)?;
    Some((m, flow, start as u32))
}

fn overwrite(dst: u16) -> I {
    I::LoadI {
        dst: Reg(dst),
        value: 1,
    }
}

#[test]
fn linked_literals_and_retirements_respect_tagged_boundaries() {
    for n in [MIN_SMALL_INT, MAX_SMALL_INT] {
        assert!(link(n, overwrite(4)).is_some());
    }
    for n in [MIN_SMALL_INT - 1, MAX_SMALL_INT + 1] {
        assert!(link(n, overwrite(4)).is_none());
    }
    let drop = I::DropTyped {
        src: Reg(4),
        type_ref: TypeRef::Concrete(TypeId::INT),
    };
    let (_, flow, _) = link(FACTOR, drop).unwrap();
    let block = &flow.blocks[0];
    let source = block.drops[0].source.unwrap();
    assert_eq!(block.plan.private_integers & (1u64 << source), 0);
    assert_eq!(block.plan.private_integers.count_ones(), 1);
}

#[test]
fn rebinding_one_flow_moves_colliding_outputs_and_their_retirements() {
    use super::super::ProjectionGraph;
    use crate::interpreter::{
        InterpreterConfig, InterpreterImage, dispatch_table::validate_frame_parameter_convention,
        registers::LoopFrames,
    };
    use crate::serialize::serialize_module;

    const WIDTH: u16 = 70;
    const OWNER: Reg = Reg(9);
    let mut m = VbcModule::new("rebind".into());
    let mut f = FunctionDescriptor::new(m.intern_string("body"));
    f.id = FunctionId(0);
    f.register_count = WIDTH;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    let ops = [
        I::Nop,
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
        I::GetE {
            dst: Reg(69),
            arr: Reg(0),
            idx: Reg(4),
        },
        I::Mov {
            dst: Reg(5),
            src: Reg(69),
        },
        I::DropTyped {
            src: Reg(69),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::Jmp { offset: -5 },
        I::Ret { value: Reg(5) },
    ];
    f.bytecode_length = encode_instructions_with_fixup(&ops, &mut m.bytecode) as u32;
    let mut close = 0;
    decode_instruction(&m.bytecode, &mut close).unwrap();
    let start = close as u32;
    for _ in 1..5 {
        decode_instruction(&m.bytecode, &mut close).unwrap();
    }
    m.add_function(f);
    m.header.function_table_count = 1;
    let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
        .unwrap()
        .instantiate(InterpreterConfig::default())
        .unwrap();
    let s = &mut vm.state;
    assert!(!s.transient.enter(0, &s.module));
    s.call_stack
        .push_frame(FunctionId(0), WIDTH, 0, Reg(0))
        .unwrap();
    s.registers.push_frame(WIDTH);
    validate_frame_parameter_convention(s).unwrap();
    s.config.count_instructions = false;
    let (source, _) = list(s, [17, 41]);
    s.set_reg(Reg(0), source);
    let edge = s
        .transient
        .indexed_reads
        .link_projection(
            &s.module,
            FunctionId(0),
            start,
            Reg(3),
            [Reg(10), Reg(2)],
            Some(transient::Cycle {
                receiver: OWNER,
                header: 0,
                close,
                leaders: Default::default(),
                exits: Default::default(),
            }),
        )
        .unwrap();
    let Some(ProjectionGraph::Ordinary(slot)) = edge.graph else {
        panic!("the linear path cannot exercise rebinding");
    };
    let snapshot = |s: &InterpreterState| {
        verum_common::List::from_iter((0..WIDTH).map(|r| {
            (
                s.get_reg(Reg(r)).bits(),
                s.registers.get_generation_epoch(u32::from(r)),
            )
        }))
    };
    // r66 displaces r2, shifting both r69 and r5 despite their unchanged
    // physical identities. An illegal result r69 must void the previous link.
    let mut original = None;
    for result in [10, 66, 69, 10] {
        for r in 1..WIDTH {
            s.set_reg(Reg(r), Value::from_i64(100 + i64::from(r)));
        }
        let roles = [Reg(result), Reg(2), Reg(3)];
        let before = snapshot(s);
        s.transient.indexed_reads.graphs[usize::from(slot)]
            .bind_projection(
                FunctionId(0),
                [roles[0], roles[1], roles[2], Reg(4)],
                WIDTH,
                None,
            )
            .unwrap();
        let state = &*s;
        let preview = |inputs, items: [i64; 2]| {
            edge.closed_body(state, 0, OWNER, inputs, &items.map(Value::from_i64), 0u64)
        };
        if result == 69 {
            for r in [69, 66] {
                assert!(preview([Reg(r), roles[1], roles[2]], [0, 1]).is_none());
            }
            assert_eq!(snapshot(s), before);
            continue;
        }
        // The first turn has staged both an output and a drop when the
        // second read fails. A new preview must not inherit either.
        assert!(preview(roles, [0, 2]).is_none());
        assert_eq!(snapshot(s), before);
        let body = preview(roles, [0, 1]).expect("closed graph, no dispatch fallback");
        assert_eq!(body.steps(), 10);
        assert!(body.accepts_slots());
        let mask = body.written();
        assert_eq!(mask.count_ones(), 5);
        assert_eq!(mask == *original.get_or_insert(mask), result == 10);
        let frames = LoopFrames {
            transfer: 0,
            width: 0,
            turns: 2,
            step_drop: None,
            exit_drop: None,
        };
        assert!(
            s.registers
                .can_retire_loop(u32::from(WIDTH), frames, body.frame_increments())
        );
        body.seal(frames)(&mut s.registers);
        let mut expected = before;
        expected[2].0 = Value::from_bool(false).bits();
        expected[3].0 = Value::from_i64(1).bits();
        expected[4].0 = Value::from_i64(1).bits();
        expected[5].0 = Value::from_i64(41).bits();
        expected[69].0 = Value::unit().bits();
        expected[69].1.0 += 2;
        assert_eq!(snapshot(s), expected);
        assert_eq!((s.pc(), s.global_instruction_count), (0, 0));
    }
}

#[test]
fn rejected_method_rebind_revokes_the_closed_projection() {
    let ops = [
        I::Nop,
        I::GetE {
            dst: Reg(2),
            arr: Reg(0),
            idx: Reg(1),
        },
        I::CallM {
            dst: Reg(3),
            receiver: Reg(2),
            method_id: 0,
            args: Default::default(),
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
        I::Jmp { offset: -4 },
    ];
    let (module, mut flow, start) = assemble(&ops, &[]).unwrap();
    // Read the expected continuation independently of the graph's split.
    let mut pc = start as usize;
    decode_instruction(&module.bytecode, &mut pc).unwrap();
    decode_instruction(&module.bytecode, &mut pc).unwrap();
    let resume = u16::try_from(pc).unwrap();
    let roles = [Reg(10), Reg(6), Reg(7), Reg(1)];
    for invalid in [Some(([resume + 1, 0], None)), None] {
        flow.bind_projection(FunctionId(0), roles, SLOTS, Some(([resume, 0], None)))
            .unwrap();
        assert_eq!(flow.owner_stores(1), Some(0));
        assert!(
            flow.bind_projection(FunctionId(0), roles, SLOTS, invalid)
                .is_none()
        );
        assert_eq!(flow.owner_stores(1), None);
    }
}

#[test]
fn binding_checks_even_the_last_argument_of_an_aliased_call() {
    let ops = [
        I::Nop,
        I::GetE {
            dst: Reg(5),
            arr: Reg(0),
            idx: Reg(1),
        },
        I::Call {
            dst: Reg(5),
            func_id: 0,
            args: crate::instruction::RegRange::new(Reg(5), 2),
        },
        I::Jmp { offset: -3 },
    ];
    let (_, mut flow, _) = assemble(&ops, &[]).unwrap();
    // No callee is selected here. Every operand, including an input which
    // the selected body might ignore, must exclude both private registers.
    for (result, closed) in [(10, true), (6, false), (5, false), (10, true)] {
        let roles = [Reg(result), Reg(2), Reg(3), Reg(1)];
        flow.bind_projection(FunctionId(0), roles, SLOTS, None)
            .unwrap();
        assert_eq!(flow.owner_stores(1), closed.then_some(0));
    }
}

#[test]
fn exact_rows_include_distinct_input_kinds_drops_and_aliased_call_operands() {
    let ops = [
        I::Nop,
        I::Mov {
            dst: Reg(8),
            src: Reg(1),
        },
        I::GetE {
            dst: Reg(5),
            arr: Reg(0),
            idx: Reg(1),
        },
        I::Call {
            dst: Reg(5),
            func_id: 0,
            args: crate::instruction::RegRange::new(Reg(5), 2),
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(5),
        },
        I::DropTyped {
            src: Reg(4),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::Jmp { offset: -6 },
    ];
    let (_, mut flow, _) = assemble(&ops, &[]).unwrap();
    // Input(1) and IntegerInput(1), two writes, then dst and both arguments.
    // The continuation has one input, a retirement and one final output.
    assert_eq!(flow.blocks[0].positions, 0..7);
    assert_eq!(flow.blocks[1].positions, 7..10);
    let bind = |flow: &mut Flow, width| {
        let roles = [Reg(10), Reg(2), Reg(3), Reg(1)];
        flow.bind_projection(FunctionId(0), roles, width, None)
            .unwrap();
        flow.closed.as_ref().map(|p| p.position_bytes())
    };
    for (width, bytes) in [(64, 0), (65, 10), (320, 10), (SLOTS, 0)] {
        assert_eq!(bind(&mut flow, width), Some(bytes));
    }
    // An omitted operand or an unused byte must invalidate the whole
    // binding. Neither may spill into the successor's row.
    for end in [6, 8] {
        flow.blocks[0].positions.end = end;
        assert_eq!(bind(&mut flow, 65), None);
    }
    flow.blocks[0].positions.end = 7;
    // Both rows still have the right lengths. They must neither overlap
    // nor leave an unbound gap during a fresh physical binding.
    for row in [6..9, 8..11] {
        flow.blocks[1].positions = row;
        assert_eq!(bind(&mut flow, 65), None);
    }
    flow.blocks[1].positions = 7..10;
    assert_eq!(bind(&mut flow, 65), Some(10));
}

#[test]
fn wide_product_is_block_local_or_the_original_handlers_run() {
    for (dst, divisor, budget, publish) in [
        (4, 97, COST, true),
        (4, -97, COST, true),
        (4, 97, COST - 1, false),
        (8, 97, COST, false),
        (4, 0, COST, false),
    ] {
        let execute = |fast: bool| {
            let (m, flow, start) = link(FACTOR, overwrite(dst)).unwrap();
            let plan = &flow.blocks[0].plan;
            assert_eq!(u64::from(plan.steps), COST);
            let expected = if dst == 4 { 2 } else { 1 };
            assert_eq!(plan.private_integers.count_ones(), expected);
            assert_eq!(plan.private_integers & plan.invariant_lanes([Reg(9); 4]), 0);
            let mut s = InterpreterState::new(Arc::new(m));
            s.transient.indexed_reads.graphs.push(flow);
            s.call_stack
                .push_frame(FunctionId(0), SLOTS, 0, Reg(0))
                .unwrap();
            s.registers.push_frame(SLOTS);
            s.registers.prepare_entry();
            s.set_pc(start);
            let (source, _) = list(&mut s, [ENTRY, 0]);
            s.set_reg(Reg(0), source);
            s.set_reg(Reg(1), Value::from_i64(0));
            s.set_reg(Reg(7), Value::from_i64(divisor));
            s.config.max_instructions = budget;
            if fast {
                let snapshot =
                    |s: &InterpreterState| [2, 3, 4, 5, 8].map(|r| s.get_reg(Reg(r)).bits());
                let before = snapshot(&s);
                let base = s.reg_base();
                run(&mut s, base, 0, None);
                if publish {
                    assert_eq!((s.pc(), s.global_instruction_count), (0, COST));
                    assert_eq!(
                        s.get_reg(Reg(5)).bits(),
                        Value::from_f64((ENTRY * FACTOR % divisor) as f64).bits()
                    );
                } else {
                    assert_eq!((s.pc(), s.global_instruction_count), (start, 0));
                    assert_eq!(snapshot(&s), before);
                }
            }
            let result = wire(&mut s);
            if divisor == 0 {
                assert!(matches!(result, Err(InterpreterError::DivisionByZero)));
                assert_eq!(s.global_instruction_count, 6);
                assert_eq!(s.get_reg(Reg(5)).as_i64(), ENTRY * FACTOR);
            } else {
                result.unwrap();
            }
            // Wide tagged values can have different box indices on each run.
            (
                s.pc(),
                s.global_instruction_count,
                s.get_reg(Reg(4)).as_i64(),
                if divisor == 0 {
                    0
                } else {
                    s.get_reg(Reg(5)).bits()
                },
                [2, 3, 8].map(|r| s.get_reg(Reg(r)).bits()),
            )
        };
        assert_eq!(execute(true), execute(false));
    }
}

fn store_state(m: VbcModule, flow: Flow, start: u32, budget: u64) -> InterpreterState {
    let mut s = InterpreterState::new(Arc::new(m));
    s.transient.indexed_reads.graphs.push(flow);
    s.call_stack
        .push_frame(FunctionId(0), SLOTS, 0, Reg(0))
        .unwrap();
    s.registers.push_frame(SLOTS);
    s.registers.prepare_entry();
    s.set_pc(start);
    let (source, _) = list(&mut s, [ENTRY, 0]);
    let (cursor, _) = list(&mut s, [0, 0]);
    s.set_reg(Reg(0), source);
    s.set_reg(Reg(1), Value::from_i64(0));
    s.set_reg(Reg(9), cursor);
    s.config.max_instructions = budget;
    s
}

fn first(s: &InterpreterState) -> i64 {
    super::super::DirectList::borrow(s, s.get_reg(Reg(0)))
        .unwrap()
        .get(0)
        .unwrap()
        .as_i64()
}

#[test]
fn pool_operands_are_checked_before_publishing_indexed_arithmetic() {
    use super::super::Constant;
    use crate::value::ValueTableUsage;

    // The first literal survives through a move while its original slot
    // becomes the divisor. Neither slot may determine the other's kind.
    let ops = [
        I::LoadUnit { dst: Reg(6) },
        I::GetE {
            dst: Reg(2),
            arr: Reg(0),
            idx: Reg(1),
        },
        I::LoadK {
            dst: Reg(3),
            const_id: 0,
        },
        I::Mov {
            dst: Reg(5),
            src: Reg(3),
        },
        I::LoadK {
            dst: Reg(3),
            const_id: 1,
        },
        I::BinaryI {
            op: BinaryIntOp::Mul,
            dst: Reg(4),
            a: Reg(2),
            b: Reg(5),
        },
        I::BinaryI {
            op: BinaryIntOp::Mod,
            dst: Reg(4),
            a: Reg(4),
            b: Reg(3),
        },
        I::SetE {
            arr: Reg(0),
            idx: Reg(1),
            value: Reg(4),
        },
        I::Jmp { offset: -8 },
    ];
    let make = |factor, divisor| {
        let (mut m, flow, pc) = assemble(&ops, &[]).unwrap();
        m.add_constant(factor);
        if let Some(value) = divisor {
            m.add_constant(value);
        }
        (store_state(m, flow, pc, 8), pc)
    };
    for factor in [FACTOR, -FACTOR] {
        let fixture = || make(Constant::Int(factor), Some(Constant::Int(97))).0;
        let mut fast = fixture();
        let mut ordinary = fixture();
        let base = fast.reg_base();
        let before = ValueTableUsage::current_thread();
        run(&mut fast, base, 0, None);
        assert_eq!(ValueTableUsage::current_thread(), before);
        assert_eq!((fast.pc(), fast.global_instruction_count), (0, 8));
        wire(&mut ordinary).unwrap();
        assert_eq!(first(&fast), first(&ordinary));
        assert_eq!(first(&fast), ENTRY * factor % 97);
        for reg in [2, 3, 4, 5] {
            assert_eq!(
                fast.get_reg(Reg(reg)).bits(),
                ordinary.get_reg(Reg(reg)).bits()
            );
        }
    }
    for (factor, divisor, cached) in [
        (Constant::Float(3.0), Some(Constant::Int(97)), false),
        (Constant::Int(FACTOR), Some(Constant::Float(97.0)), false),
        (
            Constant::Int(MAX_SMALL_INT + 1),
            Some(Constant::Int(97)),
            false,
        ),
        (Constant::Int(FACTOR), None, false),
        (Constant::Int(FACTOR), Some(Constant::Int(97)), true),
    ] {
        let (mut vm, start) = make(factor, divisor);
        if cached {
            vm.literal_cache.resize(2, None);
            vm.literal_cache[0] = Some(Value::from_i64(13));
        }
        let base = vm.reg_base();
        let before = ValueTableUsage::current_thread();
        run(&mut vm, base, 0, None);
        assert_eq!(ValueTableUsage::current_thread(), before);
        assert_eq!(
            (vm.pc(), vm.global_instruction_count, first(&vm)),
            (start, 0, ENTRY)
        );
    }
}

#[test]
fn private_add_and_product_can_cancel_before_a_tagged_store() {
    let binary = |op, dst, a, b| I::BinaryI {
        op,
        dst: Reg(dst),
        a: Reg(a),
        b: Reg(b),
    };
    let ops = [
        I::LoadUnit { dst: Reg(6) },
        I::GetE {
            dst: Reg(2),
            arr: Reg(0),
            idx: Reg(1),
        },
        I::LoadI {
            dst: Reg(3),
            value: FACTOR,
        },
        binary(BinaryIntOp::Mul, 4, 2, 3),
        binary(BinaryIntOp::Add, 5, 4, 3),
        binary(BinaryIntOp::Sub, 5, 5, 4),
        I::LoadUnit { dst: Reg(4) },
        I::SetE {
            arr: Reg(0),
            idx: Reg(1),
            value: Reg(5),
        },
        I::Jmp { offset: -8 },
    ];
    for budget in [7, 8] {
        let execute = |fast: bool| {
            let (m, flow, start) = assemble(&ops, &[]).unwrap();
            assert_eq!(flow.blocks[0].plan.private_integers.count_ones(), 2);
            let mut s = store_state(m, flow, start, budget);
            if fast {
                let base = s.reg_base();
                let before = crate::value::ValueTableUsage::current_thread();
                run(&mut s, base, 0, None);
                assert_eq!(crate::value::ValueTableUsage::current_thread(), before);
                if budget == 8 {
                    assert_eq!(
                        (s.pc(), s.global_instruction_count, first(&s)),
                        (0, 8, FACTOR)
                    );
                } else {
                    assert_eq!(
                        (s.pc(), s.global_instruction_count, first(&s)),
                        (start, 0, ENTRY)
                    );
                }
            }
            wire(&mut s).unwrap();
            assert_eq!(first(&s), FACTOR);
            assert!(s.get_reg(Reg(4)).is_unit());
            assert_eq!(s.get_reg(Reg(5)).as_i64(), FACTOR);
            (s.pc(), s.global_instruction_count)
        };
        assert_eq!(execute(true), execute(false));
    }
}

#[test]
fn store_operands_remain_tagged_after_their_register_is_redefined() {
    for (idx, value) in [(Reg(4), Reg(1)), (Reg(1), Reg(4))] {
        let ops = [
            I::LoadUnit { dst: Reg(6) },
            I::BinaryI {
                op: BinaryIntOp::Mul,
                dst: Reg(4),
                a: Reg(2),
                b: Reg(3),
            },
            I::SetE {
                arr: Reg(0),
                idx,
                value,
            },
            I::CvtIF {
                dst: Reg(4),
                src: Reg(4),
            },
            I::Jmp { offset: -4 },
        ];
        let (_, flow, _) = assemble(&ops, &[]).unwrap();
        assert_eq!(flow.blocks[0].plan.private_integers, 0);
    }
}

#[test]
fn staged_store_sees_its_version_and_only_whole_blocks_publish() {
    use crate::instruction::CompareOp;

    const STEPS: u64 = 12;
    for (join, divisor, budget, committed) in [
        (false, 97, STEPS, STEPS),
        (false, 97, STEPS - 1, 0),
        (false, 0, STEPS, 0),
        (true, 97, STEPS, 11),
        (true, 11, STEPS, STEPS),
        (true, 11, 11, 9),
        (true, 0, STEPS, 9),
    ] {
        let execute = |fast: bool| {
            // A pending store is read back before publication. The source
            // register is killed later and never names the saved remainder
            // on the straight path. An optional diamond adds a real join.
            let ops = [
                I::LoadUnit { dst: Reg(6) },
                I::GetE {
                    dst: Reg(2),
                    arr: Reg(0),
                    idx: Reg(1),
                },
                I::LoadI {
                    dst: Reg(3),
                    value: FACTOR,
                },
                I::BinaryI {
                    op: BinaryIntOp::Mul,
                    dst: Reg(4),
                    a: Reg(2),
                    b: Reg(3),
                },
                I::BinaryI {
                    op: BinaryIntOp::Mod,
                    dst: Reg(4),
                    a: Reg(4),
                    b: Reg(7),
                },
                I::SetE {
                    arr: Reg(0),
                    idx: Reg(1),
                    value: Reg(4),
                },
                I::GetE {
                    dst: Reg(5),
                    arr: Reg(0),
                    idx: Reg(1),
                },
                I::CmpI {
                    op: CompareOp::Eq,
                    dst: Reg(6),
                    a: Reg(7),
                    b: Reg(8),
                },
                if join {
                    I::JmpIf {
                        cond: Reg(6),
                        offset: 2,
                    }
                } else {
                    I::LoadUnit { dst: Reg(6) }
                },
                if join {
                    overwrite(4)
                } else {
                    I::LoadUnit { dst: Reg(6) }
                },
                I::BinaryI {
                    op: BinaryIntOp::Mod,
                    dst: Reg(4),
                    a: Reg(4),
                    b: Reg(8),
                },
                I::CvtIF {
                    dst: Reg(4),
                    src: Reg(4),
                },
                I::Jmp {
                    offset: -(STEPS as i32),
                },
            ];
            let leaders: &[usize] = if join { &[9, 10] } else { &[] };
            let (m, mut flow, start) = assemble(&ops, leaders).unwrap();
            let p = &flow.blocks[0].plan;
            assert_eq!(p.private_integers.count_ones(), if join { 1 } else { 2 });
            let resume = match committed {
                0 => start,
                9 => flow.blocks[2].pc,
                _ => 0,
            };
            flow.bind_projection(
                FunctionId(0),
                [Reg(10), Reg(6), Reg(7), Reg(8)],
                SLOTS,
                None,
            )
            .unwrap();
            // Only a straight block has one stable set of list roots.
            assert_eq!(flow.closed.is_none(), join);
            let mut s = store_state(m, flow, start, budget);
            s.set_reg(Reg(7), Value::from_i64(97));
            s.set_reg(Reg(8), Value::from_i64(divisor));
            let saved = ENTRY * FACTOR % 97;
            if fast {
                let base = s.reg_base();
                let usage = crate::value::ValueTableUsage::current_thread();
                run(&mut s, base, 0, None);
                assert_eq!(crate::value::ValueTableUsage::current_thread(), usage);
                assert_eq!((s.pc(), s.global_instruction_count), (resume, committed));
                assert_eq!(first(&s), if committed == 0 { ENTRY } else { saved });
            }
            match wire(&mut s) {
                Err(InterpreterError::DivisionByZero) if divisor == 0 => {
                    assert_eq!(s.global_instruction_count, 10);
                }
                result => {
                    result.unwrap();
                    assert_ne!(divisor, 0);
                }
            }
            assert_eq!(first(&s), saved);
            assert_eq!(s.get_reg(Reg(5)).as_i64(), saved);
            (
                s.pc(),
                s.global_instruction_count,
                [2, 3, 4, 5, 6].map(|r| s.get_reg(Reg(r)).bits()),
            )
        };
        assert_eq!(execute(true), execute(false));
    }
}
