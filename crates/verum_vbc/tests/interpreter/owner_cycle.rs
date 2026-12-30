//! Reach the actual comparison, reject an unterminated schedule, then
//! check both normal cleanup and the untouched unwinding arm.
use super::super::super::super::{Compute, Input};
use super::*;
use crate::{
    bytecode::{encode_instruction, encode_type_ref},
    types::{TypeId, TypeRef},
};

#[test]
fn producer_requires_complete_exit_and_does_not_box_the_last_value() {
    let cursor = Cursor {
        reverse: false,
        relation: Opcode::LtI,
        jump_on: false,
        compute: Compute {
            op: Opcode::AddI,
            dst: Reg(2),
            a: Input::Left,
            b: Input::Literal(1),
        },
        payload: Input::Left,
    };
    let mut out = [Value::unit(); MAX_TURNS];
    let values = |start, end| [Value::from_i64(start), Value::from_i64(end)];
    for n in [1usize, 7, MAX_TURNS] {
        let (xs, inputs, flag) =
            payloads(&cursor, &values(-1, n as i64 - 1), [0, 1], 0, &mut out).unwrap();
        assert_eq!(xs.len(), n);
        assert_eq!(inputs.map(|v| v.try_as_i64()), [Some(n as i64 - 1); 2]);
        assert!(!flag.is_truthy());
        assert!(
            xs.iter()
                .enumerate()
                .all(|(i, v)| v.try_as_i64() == Some(i as i64 - 1))
        );
    }
    assert!(
        payloads(
            &cursor,
            &values(0, MAX_TURNS as i64 + 1),
            [0, 1],
            0,
            &mut out
        )
        .is_none()
    );
    assert!(payloads(&cursor, &values(0, 0), [0, 1], 0, &mut out).is_none());
    assert!(payloads(&cursor, &values(0, 1), [0, 1], 1, &mut out).is_none());
    assert!(payloads(&cursor, &values(0, 1), [0, 2], 0, &mut out).is_none());
    assert!(payloads(&cursor, &values(0, 1), [0, 1], 3, &mut out).is_none());
    let max = crate::value::MAX_SMALL_INT;
    let wide = Cursor {
        compute: Compute {
            b: Input::Literal(2),
            ..cursor.compute
        },
        ..cursor
    };
    assert!(payloads(&wide, &values(max - 1, max), [0, 1], 0, &mut out).is_none());
}

#[test]
fn cleanup_needs_exact_armed_type_slot_and_landing() {
    let ty = TypeRef::Instantiated {
        base: TypeId(751),
        args: [TypeRef::Concrete(TypeId::INT)].into(),
    };
    let mut encoded = Default::default();
    encode_type_ref(&ty, &mut encoded);
    let receiver = Reg(9);
    let condition = Reg(8);
    let mut code = Default::default();
    let retire = I::DropTyped {
        src: receiver,
        type_ref: ty,
    };
    let mut handler = Default::default();
    encode_instruction(&retire, &mut handler);
    encode_instruction(&I::RethrowException, &mut handler);
    encode_instruction(
        &I::JmpIf {
            cond: condition,
            offset: 1,
        },
        &mut code,
    );
    encode_instruction(&I::Nop, &mut code);
    let normal = code.len();
    encode_instruction(&retire, &mut code);
    encode_instruction(&I::TryEnd, &mut code);
    encode_instruction(
        &I::Jmp {
            offset: handler.len() as i32,
        },
        &mut code,
    );
    let landing = code.len();
    code.extend_from_slice(&handler);
    let resume = code.len();
    encode_instruction(&I::Nop, &mut code);
    let accepted = |bytes: &[u8]| cleanup(bytes, 0, condition, receiver, landing as u32, &encoded);
    assert_eq!(accepted(&code), Some(resume as u32));
    for location in [normal + 2, normal + 3, landing + 2, landing + 3, resume - 1] {
        code[location] ^= 1;
        assert!(accepted(&code).is_none());
        code[location] ^= 1;
    }
    for n in 0..code.len() {
        assert!(accepted(&code[..n]).is_none())
    }
    assert!(cleanup(&code, 0, condition, receiver, landing as u32 + 1, &encoded).is_none());
    assert!(cleanup(&code, 0, receiver, condition, landing as u32, &encoded).is_none());
}

// Reuse the checked method of the ordinary private-return tests. The caller
// builds a fresh record, transfers it by value, and consumes all results.
mod scope {
    use super::*;
    use crate::{
        bytecode::encode_instructions_with_fixup,
        instruction::{BinaryFloatOp, RegRange},
        interpreter::{
            Interpreter, InterpreterConfig, InterpreterImage,
            dispatch_table::{DISPATCH_TABLE, DispatchResult, validate_frame_parameter_convention},
        },
        module::{FunctionDescriptor, ParamDescriptor},
        serialize::serialize_module,
    };
    use verum_common::List;

    const CELL: TypeId = TypeId(TypeId::FIRST_USER + 1);
    const OWNER: TypeRef = TypeRef::Concrete(CELL);
    const CALLER: FunctionId = FunctionId(1);
    const PASS: FunctionId = FunctionId(2);
    const SLOTS: u16 = 54;
    const STEPS: u64 = 12 + 4 * 34 + 20;

    fn fixture_with(branch: bool, slots: u16) -> (Interpreter, u32) {
        fixture_body(branch, slots, false)
    }

    const DOUBLE: FunctionId = FunctionId(3);

    fn fixture_body(branch: bool, slots: u16, call: bool) -> (Interpreter, u32) {
        let old = super::super::super::super::super::tests::cycle::terminal::image(false);
        let mut m = (*old.state.module).clone();
        let mov = |dst, src| I::Mov {
            dst: Reg(dst),
            src: Reg(src),
        };
        let field = |field_idx| I::SetF {
            obj: Reg(1),
            field_idx,
            value: Reg(2),
        };
        let add = |dst, a, b| I::BinaryF {
            op: BinaryFloatOp::Add,
            dst: Reg(dst),
            a: Reg(a),
            b: Reg(b),
        };
        let release = || I::DropTyped {
            src: Reg(0),
            type_ref: OWNER,
        };
        let mut ops = [
            I::New {
                dst: Reg(1),
                type_id: CELL.0,
                field_count: 3,
            },
            I::LoadI {
                dst: Reg(2),
                value: 0,
            },
            field(0),
            I::LoadI {
                dst: Reg(2),
                value: 4,
            },
            field(1),
            I::LoadFalse { dst: Reg(2) },
            field(2),
            I::Call {
                dst: Reg(1),
                func_id: PASS.0,
                args: RegRange::new(Reg(1), 1),
            },
            mov(0, 1),
            I::TryBegin {
                handler_offset: 29 - 9,
            },
            I::BindMethodReceiver { type_ref: OWNER },
            I::CallM {
                dst: Reg(1),
                receiver: Reg(0),
                method_id: m.intern_string("dyn:returning.Step.advance").0,
                args: RegRange::default(),
            },
            I::IsVar {
                dst: Reg(2),
                value: Reg(1),
                tag: 0,
            },
            I::JmpIf {
                cond: Reg(2),
                offset: 26 - 13,
            },
            I::GetVariantData {
                dst: Reg(3),
                variant: Reg(1),
                field: 0,
            },
            mov(4, 3),
            I::LoadI {
                dst: Reg(7),
                value: 0,
            },
            I::GetE {
                dst: Reg(8),
                arr: Reg(5),
                idx: Reg(7),
            },
            I::GetE {
                dst: Reg(9),
                arr: Reg(5),
                idx: Reg(4),
            },
            add(10, 8, 9),
            add(6, 10, 6),
            add(10, 6, 9),
            add(6, 10, 8),
            I::DropTyped {
                src: Reg(8),
                type_ref: TypeRef::Concrete(TypeId::FLOAT),
            },
            I::DropTyped {
                src: Reg(9),
                type_ref: TypeRef::Concrete(TypeId::FLOAT),
            },
            I::Jmp { offset: 10 - 25 },
            release(),
            I::TryEnd,
            I::Jmp { offset: 31 - 28 },
            release(),
            I::RethrowException,
            I::LoadUnit { dst: Reg(1) },
            I::Ret { value: Reg(6) },
        ];
        if branch {
            // Keep the actual producer, unwinding edges and terminal return.
            // Arms have distinct costs, live inputs and accumulator slots.
            ops[16] = I::GetF {
                dst: Reg(13),
                obj: Reg(5),
                field_idx: 0,
            };
            ops[17] = I::GetE {
                dst: Reg(8),
                arr: Reg(13),
                idx: Reg(4),
            };
            ops[18] = I::CmpI {
                op: crate::instruction::CompareOp::Eq,
                dst: Reg(7),
                a: Reg(4),
                b: Reg(12),
            };
            ops[19] = I::JmpNot {
                cond: Reg(7),
                offset: 22 - 19,
            };
            ops[20] = add(6, 6, 8);
            ops[21] = I::Jmp { offset: 23 - 21 };
            ops[22] = add(11, 11, 8);
            ops[23] = mov(9, 8);
            ops[24] = I::DropTyped {
                src: Reg(8),
                type_ref: TypeRef::Concrete(TypeId::FLOAT),
            };
        }
        if call {
            ops[20] = I::Call {
                dst: Reg(6),
                func_id: DOUBLE.0,
                args: RegRange::new(Reg(10), 1),
            };
        }
        let start = m.functions[1].bytecode_offset as usize;
        m.bytecode.truncate(start);
        let n = encode_instructions_with_fixup(&ops, &mut m.bytecode);
        // A by-value transfer requires the same parameter convention at
        // both edges of the caller, including the borrowed method.
        for f in m.functions.iter_mut().take(2) {
            f.has_source_body = true;
            f.owned_value_parameters = true;
        }
        m.functions[1].register_count = slots;
        m.functions[1].bytecode_length = n as u32;
        m.functions[1].return_type = TypeRef::Concrete(TypeId::FLOAT);
        let mut next = start;
        for _ in 0..31 {
            decode_instruction(&m.bytecode, &mut next).unwrap();
        }
        let resume = (next - start) as u32;
        let mut f = FunctionDescriptor::new(m.intern_string("transfer"));
        f.id = PASS;
        f.has_source_body = true;
        f.owned_value_parameters = true;
        f.params.push(ParamDescriptor {
            name: m.intern_string("source"),
            type_ref: OWNER,
            ..Default::default()
        });
        f.semantic_params = Some(List::from_iter([Some(OWNER)]));
        f.return_type = OWNER;
        f.semantic_return = Some(OWNER);
        f.register_count = 2;
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length =
            encode_instructions_with_fixup(&[mov(1, 0), I::Ret { value: Reg(1) }], &mut m.bytecode)
                as u32;
        m.add_function(f);
        if call {
            let mut f = FunctionDescriptor::new(m.intern_string("double"));
            f.id = DOUBLE;
            f.has_source_body = true;
            f.owned_value_parameters = true;
            let float = TypeRef::Concrete(TypeId::FLOAT);
            f.params.push(ParamDescriptor {
                name: m.intern_string("input"),
                type_ref: float.clone(),
                ..Default::default()
            });
            f.return_type = float.clone();
            f.register_count = 2;
            f.bytecode_offset = m.bytecode.len() as u32;
            f.bytecode_length = encode_instructions_with_fixup(
                &[
                    add(1, 0, 0),
                    I::DropTyped { src: Reg(0), type_ref: float },
                    I::Ret { value: Reg(1) },
                ],
                &mut m.bytecode,
            ) as u32;
            m.add_function(f);
        }
        m.header.function_table_count = m.functions.len() as u32;
        let mut vm = InterpreterImage::decode(&serialize_module(&m).unwrap())
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap();
        let s = &mut vm.state;
        s.config.count_instructions = false;
        s.config.timeout_ms = 0;
        s.safepoint_next_threshold = 0;
        assert!(!s.transient.enter(0, &s.module));
        for _ in 0..2 {
            s.call_stack.push_frame(CALLER, slots, 0, Reg(0)).unwrap();
            s.registers.push_frame(slots);
            validate_frame_parameter_convention(s).unwrap();
        }
        // Establish independent owner, payload and empty size classes.
        let _empty = s.heap.alloc(TypeId::UNIT, 8).unwrap();
        let _payload = s.heap.alloc(TypeId::UNIT, 16).unwrap();
        let four = Value::from_i64(4);
        let data = words(
            s,
            TypeId::UNIT,
            &[
                Value::from_f64(1.),
                Value::from_f64(2.),
                Value::from_f64(3.),
                Value::from_f64(4.),
            ],
        );
        let list = words(s, TypeId::LIST, &[four, four, data]);
        if branch {
            let holder = words(s, TypeId::TUPLE, &[list]);
            s.registers.set(0, Reg(5), holder);
            s.set_reg(
                Reg(5),
                Value::cbgr_regref(5, s.registers.get_generation(5), false),
            );
        } else {
            s.set_reg(Reg(5), list);
        }
        (vm, resume)
    }

    fn words(s: &mut InterpreterState, ty: TypeId, values: &[Value]) -> Value {
        let o = s
            .heap
            .alloc_with_init(ty, size_of_val(values), |bytes| {
                for (slot, v) in bytes.chunks_exact_mut(size_of::<Value>()).zip(values) {
                    slot.copy_from_slice(&v.bits().to_ne_bytes());
                }
            })
            .unwrap();
        Value::from_ptr(o.as_ptr())
    }

    fn step(s: &mut InterpreterState) {
        validate_frame_parameter_convention(s).unwrap();
        let f = s.call_stack.current().unwrap().function;
        s.global_instruction_count += 1;
        // The ordinary dispatch loop probes the actual frame on entry.
        // A first transfer builds its plan but still executes the body.
        if f == PASS && s.pc() == 0 {
            use crate::interpreter::dispatch_table::handlers::scalar_leaf;
            assert!(scalar_leaf::terminal_return(s, f).is_none());
        }
        if f == DOUBLE && s.pc() == 0 {
            use crate::interpreter::dispatch_table::handlers::scalar_leaf;
            if let Some((_, result)) = scalar_leaf::terminal_return(s, f) {
                assert!(matches!(result.unwrap(), DispatchResult::Continue));
                return;
            }
        }
        if f == FunctionId(0)
            && s.pc() == 0
            && let Some((_, _, result)) = super::super::super::super::super::run(s, f)
        {
            assert!(matches!(result.unwrap(), DispatchResult::Continue));
            return;
        }
        let at = s.module.get_function(f).unwrap().bytecode_offset + s.pc();
        let opcode = s.module.bytecode[at as usize];
        s.set_pc(s.pc() + 1);
        assert!(matches!(
            DISPATCH_TABLE[opcode as usize](s).unwrap(),
            DispatchResult::Continue
        ));
    }

    fn prepare(s: &mut InterpreterState) {
        s.set_pc(0);
        s.global_instruction_count = 160;
        s.set_reg(Reg(6), Value::from_f64(0.));
    }

    fn warm() -> (Interpreter, u32) {
        warm_with(SLOTS)
    }

    const WITH_CALL: u64 = STEPS + 4 * 3;

    fn warm_call() -> (Interpreter, u32) {
        let (mut vm, resume) = fixture_body(false, SLOTS, true);
        let s = &mut vm.state;
        for _ in 0..4 {
            prepare(s);
            for _ in 0..WITH_CALL {
                step(s);
                if s.call_stack.depth() == 2 && s.pc() == resume {
                    break;
                }
            }
            assert_eq!((s.call_stack.depth(), s.pc()), (2, resume));
            assert_eq!(s.global_instruction_count, 160 + WITH_CALL);
            assert_eq!(s.get_reg(Reg(6)).try_as_f64(), Some(15.0));
        }
        prepare(s);
        (vm, resume)
    }

    #[test]
    fn direct_calls_and_iterator_share_one_closed_generation_schedule() {
        let (mut vm, resume) = warm_call();
        let s = &mut vm.state;
        let top = s.registers.top() as u32;
        assert_eq!(s.registers.push_frame(12), top);
        let first = s.registers.get_generation(top);
        let second = s.registers.get_generation(top + 1);
        s.registers.pop_frame(top);
        let before = s.heap.stats().elided_allocs;
        s.config.max_instructions = 160 + WITH_CALL;
        step(s);
        assert_eq!((s.pc(), s.global_instruction_count), (resume, 160 + WITH_CALL));
        assert_eq!(s.get_reg(Reg(6)).try_as_f64(), Some(15.0));
        assert_eq!(s.heap.stats().elided_allocs - before, 6);
        assert_eq!(s.registers.push_frame(12), top);
        // Two sampling edges, six iterator/transfer frames and four calls.
        // The first argument of each call also retires its Float explicitly.
        assert_eq!(s.registers.get_generation(top) - first, 2 + 12 + 4 * 3);
        assert_eq!(s.registers.get_generation(top + 1) - second, 2 + 12 + 4 * 2);
        s.registers.pop_frame(top);
    }

    #[test]
    fn unpublished_calls_reject_short_budget_and_changed_binding() {
        for short in [true, false] {
            let (mut vm, _) = warm_call();
            let s = &mut vm.state;
            if short {
                s.config.max_instructions = 160 + WITH_CALL - 1;
            } else {
                s.intercept_verdicts[DOUBLE.0 as usize] = u8::MAX;
            }
            check_physical_new(s);
        }
    }

    #[test]
    fn fourth_turn_failure_rolls_back_all_three_private_calls() {
        let (mut vm, _) = warm_call();
        let s = &mut vm.state;
        let data = words(s, TypeId::UNIT, &[Value::from_f64(1.); 3]);
        let n = Value::from_i64(3);
        let list = words(s, TypeId::LIST, &[n, n, data]);
        s.set_reg(Reg(5), list);
        let top = s.registers.top() as u32;
        let base = s.reg_base();
        let clock = |s: &InterpreterState, start| {
            [start, start + 1].map(|i| s.registers.get_generation(i))
        };
        let outer = clock(s, base + 8);
        assert_eq!(s.registers.push_frame(2), top);
        let hidden = clock(s, top);
        s.registers.pop_frame(top);
        check_physical_new(s);
        assert_eq!(clock(s, base + 8), outer);
        assert_eq!(s.registers.push_frame(2), top);
        // The only changes are the sampling pop and push.
        assert_eq!(clock(s, top), hidden.map(|v| v + 2));
        s.registers.pop_frame(top);
    }

    #[test]
    fn joint_generation_budget_includes_the_overlapping_call_tail() {
        use crate::interpreter::{RegisterFile, registers::GEN_MAX};
        for (slot, required) in [(0, 18 + 12), (1, 18 + 8), (2, 4)] {
            for short in [false, true] {
                let mut file = RegisterFile::with_capacity(4);
                file.seed_observer_generation(slot, GEN_MAX - required + u32::from(short));
                file.prepare_entry();
                assert!(file.can_repeat_frame(0, 2, 6));
                assert_eq!(
                    file.can_repeat_with_calls(0, 2, 6, &[12, 8, 4]),
                    !short,
                );
                assert_eq!(file.global_epoch(), 0);
            }
        }
    }

    fn warm_with(slots: u16) -> (Interpreter, u32) {
        let (mut vm, resume) = fixture_with(false, slots);
        let s = &mut vm.state;
        for _ in 0..4 {
            prepare(s);
            for _ in 0..STEPS {
                step(s);
                if s.call_stack.depth() == 2 && s.pc() == resume {
                    break;
                }
            }
            assert_eq!((s.call_stack.depth(), s.pc()), (2, resume));
            assert_eq!(s.global_instruction_count, 160 + STEPS);
            assert_eq!(s.get_reg(Reg(6)).bits(), Value::from_f64(28.).bits());
        }
        prepare(s);
        (vm, resume)
    }

    // Nine body instructions on the short path and ten on equality,
    // replacing the original eleven from the rename through the latch.
    const SHORT: u64 = STEPS - 4 * 2;

    fn branched() -> (Interpreter, u32) {
        let (mut vm, resume) = fixture_with(true, SLOTS);
        let s = &mut vm.state;
        for _ in 0..4 {
            prepare(s);
            s.set_reg(Reg(11), Value::from_f64(0.));
            s.set_reg(Reg(12), Value::from_i64(1));
            for _ in 0..STEPS {
                step(s);
                if s.call_stack.depth() == 2 && s.pc() == resume {
                    break;
                }
            }
            assert_eq!((s.call_stack.depth(), s.pc()), (2, resume));
            assert_eq!(s.global_instruction_count, 160 + SHORT + 1);
            assert_eq!(s.get_reg(Reg(6)).bits(), Value::from_f64(2.).bits());
            assert_eq!(s.get_reg(Reg(11)).bits(), Value::from_f64(8.).bits());
        }
        prepare(s);
        s.set_reg(Reg(11), Value::from_f64(0.));
        (vm, resume)
    }

    #[test]
    fn closed_graph_commits_only_taken_arms_and_exact_retirements() {
        for axis in [0, 3, 4] {
            let (mut vm, resume) = branched();
            let s = &mut vm.state;
            s.set_reg(Reg(12), Value::from_i64(axis));
            let list = s.get_reg(Reg(13));
            assert!(list.is_regular_ptr());
            s.set_reg(Reg(13), Value::unit());
            let expected = if axis < 4 { (axis + 1) as f64 } else { 0. };
            let due = 160 + SHORT + u64::from(axis < 4);
            s.config.max_instructions = due;
            let base = s.reg_base();
            let clocks = List::from_iter(
                (0..SLOTS).map(|i| s.registers.get_generation_epoch(base + u32::from(i))),
            );
            let heap = s.heap.stats().clone();
            step(s);
            assert_eq!((s.pc(), s.global_instruction_count), (resume, due));
            assert_eq!(s.heap.stats().elided_allocs - heap.elided_allocs, 6);
            assert_eq!(s.get_reg(Reg(6)).bits(), Value::from_f64(expected).bits());
            assert_eq!(
                s.get_reg(Reg(11)).bits(),
                Value::from_f64(10. - expected).bits()
            );
            assert_eq!(s.get_reg(Reg(7)).bits(), Value::from_bool(axis == 3).bits());
            assert_eq!(s.get_reg(Reg(9)).bits(), Value::from_f64(4.).bits());
            assert!(s.get_reg(Reg(8)).is_unit());
            assert_eq!(s.get_reg(Reg(13)).bits(), list.bits());
            for (i, (generation, epoch)) in clocks.into_iter().enumerate() {
                let delta = match i {
                    0 => 1,
                    8 => 4,
                    _ => 0,
                };
                assert_eq!(
                    s.registers.get_generation_epoch(base + i as u32),
                    (generation + delta, epoch)
                );
            }
        }
    }

    #[test]
    fn closed_graph_keeps_physical_new_on_late_failure_or_changed_loan() {
        for mode in 0..5 {
            let (mut vm, _) = branched();
            let s = &mut vm.state;
            s.set_reg(Reg(12), Value::from_i64(3));
            match mode {
                0 => s.config.max_instructions = 160 + SHORT,
                1 => s.registers.bump_generation(5),
                2 => s.set_reg(
                    Reg(5),
                    Value::cbgr_regref(5, s.registers.get_generation(5), true),
                ),
                3 => s.set_reg(Reg(6), Value::unit()),
                _ => {
                    let n = Value::from_i64(3);
                    let data = words(s, TypeId::UNIT, &[Value::from_f64(1.); 3]);
                    let list = words(s, TypeId::LIST, &[n, n, data]);
                    let holder = words(s, TypeId::TUPLE, &[list]);
                    s.registers.set(0, Reg(5), holder);
                }
            }
            s.set_reg(Reg(13), Value::unit());
            let before = s.registers.get_generation_epoch(s.reg_base() + 8);
            if mode == 3 {
                step(s);
                assert_eq!(s.global_instruction_count, 161);
                assert!(s.get_reg(Reg(1)).is_regular_ptr());
                assert!(s.get_reg(Reg(6)).is_unit());
            } else {
                check_physical_new(s);
            }
            assert_eq!(s.registers.get_generation_epoch(s.reg_base() + 8), before);
            assert_eq!(s.get_reg(Reg(11)).bits(), Value::from_f64(0.).bits());
            assert!(s.get_reg(Reg(13)).is_unit());
        }
    }

    #[cfg(feature = "heap_census")]
    fn closed_counts(s: &InterpreterState) -> [u64; 3] {
        let report = s.heap.census();
        assert_eq!(report.iteration_losses, 0);
        [
            "iteration_closed_owner",
            "iteration_closed_turns",
            "iteration_closed_steps",
        ]
        .map(|reason| {
            report
                .iteration_probes
                .iter()
                .filter(|(p, _)| {
                    p.caller == CALLER && p.target == FunctionId(0) && p.reason == reason
                })
                .map(|(_, count)| *count)
                .sum()
        })
    }

    #[test]
    fn colliding_hints_cannot_substitute_a_different_producer_exit_or_input() {
        let (mut vm, resume) = warm();
        let cache = &mut vm.state.transient.iterations.cleanups;
        let (&key, first) = cache.selected(0).expect("admitted closed transfer");
        assert_eq!(first.resume, resume);
        assert_eq!(first.items.len(), 4);
        let hint = key.caller.0 ^ key.header;
        let mut inputs = key.inputs;
        inputs[1] = Value::from_i64(6).bits();
        for changed in [
            Cleanup {
                producer: PASS,
                ..key
            },
            Cleanup {
                productive_end: key.productive_end + 1,
                ..key
            },
            Cleanup {
                terminal_site: key.terminal_site + 1,
                ..key
            },
            Cleanup {
                after_test: key.after_test + 1,
                ..key
            },
            Cleanup {
                after_new: key.after_new + 1,
                ..key
            },
            Cleanup { inputs, ..key },
        ] {
            let refused = cache.slot(hint, changed, || None).unwrap();
            assert!(cache.selected(refused).is_none());
            let unchanged = cache.slot(hint, key, || panic!("lost original schedule"));
            assert_eq!(unchanged, Some(0));
        }
    }

    #[test]
    fn new_commits_all_registers_generations_and_only_completed_lifetimes() {
        let (mut vm, resume) = warm();
        let s = &mut vm.state;
        let caller = s.reg_base();
        let top = s.registers.top() as u32;
        // Generation access requires a live slot. Sample while live on
        // both sides and include this pop and the next push in the delta.
        assert_eq!(s.registers.push_frame(12), top);
        let before = List::from_iter((caller..top + 12).map(|i| s.registers.get_generation(i)));
        s.registers.pop_frame(top);
        let heap = s.heap.stats().clone();
        s.config.max_instructions = 160 + STEPS;
        #[cfg(feature = "heap_census")]
        let counts = closed_counts(s);
        step(s);
        assert_eq!((s.pc(), s.global_instruction_count), (resume, 160 + STEPS));
        #[cfg(feature = "heap_census")]
        assert_eq!(
            closed_counts(s),
            [counts[0] + 1, counts[1] + 4, counts[2] + STEPS]
        );
        assert_eq!(s.heap.stats().elided_allocs - heap.elided_allocs, 6);
        assert_eq!(s.heap.stats().total_frees - heap.total_frees, 6);
        assert_eq!(s.heap.stats().total_allocs - heap.total_allocs, 6);
        assert!(s.exception_handlers.peek().is_none());
        assert!(s.get_reg(Reg(0)).is_unit() && s.get_reg(Reg(1)).is_unit());
        assert_eq!(s.get_reg(Reg(2)).bits(), Value::from_bool(true).bits());
        assert_eq!(s.get_reg(Reg(3)).try_as_i64(), Some(3));
        assert_eq!(s.get_reg(Reg(6)).bits(), Value::from_f64(28.).bits());
        let receiver = cbgr_helpers::encode_cbgr_ref_mut(caller, before[0]);
        assert_eq!(s.registers.get(top, Reg(0)).bits(), receiver.bits());
        let result = s.registers.get(top, Reg(9));
        assert!(result.is_regular_ptr());
        assert!(!s.heap.contains(result.as_ptr()));
        for r in [1, 5, 8, 11] {
            assert_eq!(s.registers.get(top, Reg(r)).bits(), result.bits());
        }
        assert_eq!(s.registers.push_frame(12), top);
        for i in caller..top + 12 {
            let change = if i < top {
                match i - caller {
                    0 => 1,
                    8 | 9 => 4,
                    _ => 0,
                }
            } else {
                2 + 10
                    + match i - top {
                        0 | 1 => 2,
                        5 => 4,
                        _ => 0,
                    }
            };
            assert_eq!(
                s.registers.get_generation(i),
                before[(i - caller) as usize] + change,
                "slot {i}"
            );
        }
        s.registers.pop_frame(top);
    }

    fn check_physical_new(s: &mut InterpreterState) {
        let heap = s.heap.stats().clone();
        let version = s.registers.get_generation_epoch(s.reg_base());
        let input = s.get_reg(Reg(5));
        let mut next = s.module.get_function(CALLER).unwrap().bytecode_offset as usize;
        let start = next;
        assert!(matches!(
            decode_instruction(&s.module.bytecode, &mut next).unwrap(),
            I::New { .. }
        ));
        #[cfg(feature = "heap_census")]
        let counts = closed_counts(s);
        step(s);
        #[cfg(feature = "heap_census")]
        assert_eq!(closed_counts(s), counts);
        assert_eq!(s.global_instruction_count, 161);
        assert_eq!(s.pc() as usize, next - start);
        assert!(s.get_reg(Reg(1)).is_regular_ptr());
        assert!(s.get_reg(Reg(0)).is_unit());
        assert_eq!(s.get_reg(Reg(5)).bits(), input.bits());
        assert_eq!(s.get_reg(Reg(6)).bits(), Value::from_f64(0.).bits());
        assert_eq!(s.registers.get_generation_epoch(s.reg_base()), version);
        assert_eq!(s.heap.stats().total_allocs, heap.total_allocs + 1);
        assert_eq!(s.heap.stats().elided_allocs, heap.elided_allocs);
        assert!(s.exception_handlers.peek().is_none());
    }

    // Keep the warmed code and allocator but make a genuine new call.
    // The fresh frame has never issued a receiver reference.
    fn fresh(slots: u16) -> (Interpreter, u32) {
        let (mut vm, resume) = warm_with(slots);
        let s = &mut vm.state;
        let list = s.get_reg(Reg(5));
        let frame = s.call_stack.pop_frame().unwrap();
        s.registers.pop_frame(frame.reg_base);
        assert_eq!(
            s.call_stack.push_frame(CALLER, slots, 0, Reg(0)).unwrap(),
            frame.reg_base
        );
        assert_eq!(s.registers.push_frame(slots), frame.reg_base);
        validate_frame_parameter_convention(s).unwrap();
        s.set_reg(Reg(5), list);
        prepare(s);
        assert!(!s.call_stack.current_receiver_may_be_borrowed(Reg(0)));
        (vm, resume)
    }

    #[test]
    fn a_new_frame_grants_the_receiver_exactly_as_ordinary_dispatch_does() {
        let (mut fast, resume) = fresh(12);
        let (mut slow, end) = fresh(12);
        assert_eq!(end, resume);
        let (s, ordinary) = (&mut fast.state, &mut slow.state);
        let before = s.heap.stats().elided_allocs;
        step(s);
        assert_eq!(s.heap.stats().elided_allocs - before, 6);
        assert_eq!((s.pc(), s.global_instruction_count), (resume, 160 + STEPS));
        // Force one ordinary New, then let the original method issue
        // the grant. Both paths must have identical retirement histories.
        ordinary.config.max_instructions = 160 + STEPS - 1;
        check_physical_new(ordinary);
        assert!(!ordinary.call_stack.current_receiver_may_be_borrowed(Reg(0)));
        ordinary.config.max_instructions = 0;
        for _ in 0..STEPS {
            if ordinary.call_stack.depth() == 2 && ordinary.pc() == resume {
                break;
            }
            step(ordinary);
        }
        assert_eq!(
            (ordinary.pc(), ordinary.global_instruction_count),
            (resume, 160 + STEPS)
        );
        assert!(s.call_stack.current_receiver_may_be_borrowed(Reg(0)));
        for i in 0..12 {
            let reg = Reg(i);
            assert_eq!(
                s.call_stack.current_receiver_may_be_borrowed(reg),
                ordinary.call_stack.current_receiver_may_be_borrowed(reg)
            );
            assert_eq!(
                s.registers
                    .get_generation_epoch(s.reg_base() + u32::from(i)),
                ordinary
                    .registers
                    .get_generation_epoch(ordinary.reg_base() + u32::from(i))
            );
            if i != 5 {
                assert_eq!(
                    s.get_reg(reg).bits(),
                    ordinary.get_reg(reg).bits(),
                    "slot {i}"
                );
            }
        }
    }

    #[test]
    fn a_rejected_owner_cannot_mark_a_fresh_or_colliding_receiver() {
        let (mut vm, _) = fresh(SLOTS);
        let s = &mut vm.state;
        // R0 would also mark R24 in the 54-register frame.
        check_physical_new(s);
        assert!(!s.call_stack.current_receiver_may_be_borrowed(Reg(0)));
        assert!(!s.call_stack.current_receiver_may_be_borrowed(Reg(24)));
        let (mut vm, _) = fresh(12);
        let s = &mut vm.state;
        let grant = s.call_stack.stage_nested_receiver(Reg(0)).unwrap();
        drop(grant);
        assert!(!s.call_stack.current_receiver_may_be_borrowed(Reg(0)));
        assert!(s.call_stack.stage_nested_receiver(Reg(12)).is_none());
        s.call_stack.pop_frame().unwrap();
        assert!(s.call_stack.stage_nested_receiver(Reg(0)).is_none());
        assert!(!s.call_stack.current_receiver_may_be_borrowed(Reg(0)));
    }

    #[test]
    fn the_last_rejected_vacancy_does_not_grant_the_receiver() {
        let (mut vm, _) = fresh(12);
        let s = &mut vm.state;
        // The last empty return survives in the inactive window. Reusing
        // its vacancy must fail after staging the grant, before publishing.
        let top = s.registers.top() as u32;
        let last = s.registers.get(top, Reg(9));
        assert!(last.is_regular_ptr());
        assert!(!s.heap.contains(last.as_ptr()));
        let addr = last.as_ptr::<u8>() as usize;
        s.cbgr_mutable_ptrs.insert(addr);
        check_physical_new(s);
        assert!(!s.call_stack.current_receiver_may_be_borrowed(Reg(0)));
        assert!(s.cbgr_mutable_ptrs.remove(&addr));
    }

    #[test]
    fn short_budget_keeps_a_single_paid_new_and_a_physical_owner() {
        let (mut vm, _) = warm();
        vm.state.config.max_instructions = 160 + STEPS - 1;
        check_physical_new(&mut vm.state);
    }

    #[test]
    fn changing_the_last_read_or_poll_policy_preserves_the_whole_scope() {
        for mode in 0..3 {
            let (mut vm, _) = warm();
            let s = &mut vm.state;
            match mode {
                0 => {
                    // Only the final productive iteration is out of bounds.
                    let data = words(s, TypeId::UNIT, &[Value::from_f64(1.); 3]);
                    let n = Value::from_i64(3);
                    let list = words(s, TypeId::LIST, &[n, n, data]);
                    s.set_reg(Reg(5), list);
                }
                1 => s.config.cancel_flag = Some(Default::default()),
                _ => s.safepoint_next_threshold = 1,
            }
            check_physical_new(s);
        }
    }
}
