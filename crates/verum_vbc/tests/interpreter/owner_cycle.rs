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

    mod store_journal {
        include!("owner_store_journal.rs");
    }

    fn frames(m: &crate::VbcModule, slots: u16) -> Interpreter {
        let mut vm = InterpreterImage::decode(&serialize_module(m).unwrap())
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap();
        let s = &mut vm.state;
        s.config.count_instructions = false;
        s.config.timeout_ms = 0;
        assert!(!s.transient.enter(0, &s.module));
        for _ in 0..2 {
            s.call_stack.push_frame(CALLER, slots, 0, Reg(0)).unwrap();
            s.registers.push_frame(slots);
            validate_frame_parameter_convention(s).unwrap();
        }
        // Establish independent owner, payload and empty size classes.
        let _empty = s.heap.alloc(TypeId::UNIT, 8).unwrap();
        let _payload = s.heap.alloc(TypeId::UNIT, 16).unwrap();
        vm
    }

    const DOUBLE: FunctionId = FunctionId(3);

    fn program(
        branch: bool,
        slots: u16,
        call: bool,
        customize: impl FnOnce(&mut crate::VbcModule, &mut List<I>),
    ) -> (crate::VbcModule, u32) {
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
        let mut ops = List::from_iter(ops);
        customize(&mut m, &mut ops);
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
        for _ in 0..ops.len() - 2 {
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
        (m, resume)
    }

    fn fixture_body(branch: bool, slots: u16, call: bool) -> (Interpreter, u32) {
        let (m, resume) = program(branch, slots, call, |_, _| {});
        let mut vm = frames(&m, slots);
        let s = &mut vm.state;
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

    fn unary_list(s: &mut InterpreterState, last: Value) {
        let data = words(
            s,
            TypeId::UNIT,
            &[
                Value::from_f64(-1.),
                Value::from_f64(-4.),
                Value::from_f64(-9.),
                last,
            ],
        );
        let len = Value::from_i64(4);
        let list = words(s, TypeId::LIST, &[len, len, data]);
        s.set_reg(Reg(5), list);
    }

    fn warm_unary() -> (Interpreter, u32) {
        use crate::instruction::UnaryFloatOp::{Abs, Sqrt};
        let (m, resume) = program(false, SLOTS, false, |_, ops| {
            // A load between the unary nodes rules out a contiguous
            // arithmetic suffix. Both overwrites must read the old version.
            ops.swap(17, 18);
            ops.swap(18, 19);
            ops[18] = I::UnaryF {
                op: Abs,
                dst: Reg(9),
                src: Reg(9),
            };
            ops[20] = I::UnaryF {
                op: Sqrt,
                dst: Reg(9),
                src: Reg(9),
            };
            ops[21] = I::BinaryF {
                op: BinaryFloatOp::Add,
                dst: Reg(10),
                a: Reg(9),
                b: Reg(8),
            };
            ops[22] = I::BinaryF {
                op: BinaryFloatOp::Add,
                dst: Reg(6),
                a: Reg(6),
                b: Reg(10),
            };
        });
        let mut vm = frames(&m, SLOTS);
        let s = &mut vm.state;
        unary_list(s, Value::from_f64(-16.));
        for _ in 0..4 {
            prepare(s);
            for _ in 0..STEPS {
                step(s);
                if s.call_stack.depth() == 2 && s.pc() == resume {
                    break;
                }
            }
            assert_eq!(
                (s.call_stack.depth(), s.pc(), s.global_instruction_count),
                (2, resume, 160 + STEPS)
            );
            assert_eq!(s.get_reg(Reg(6)).bits(), Value::from_f64(6.).bits());
        }
        prepare(s);
        (vm, resume)
    }

    #[test]
    fn a_float_tail_ending_before_conversion_keeps_the_complete_owner_graph() {
        let (m, resume) = program(false, SLOTS, false, |_, ops| {
            // Two reads and four AddF operations qualify for a linear
            // continuation. Its first DropTyped is included, but the
            // conversion and the actual backedge still remain on the wire.
            ops[24] = I::CvtIF {
                dst: Reg(9),
                src: Reg(4),
            };
        });
        let mut vm = frames(&m, SLOTS);
        let s = &mut vm.state;
        unary_list(s, Value::from_f64(-16.));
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
            assert_eq!(s.get_reg(Reg(6)).bits(), Value::from_f64(-68.).bits());
        }

        prepare(s);
        let base = s.reg_base();
        let before = [8, 9].map(|i| s.registers.get_generation(base + i));
        let elided = s.heap.stats().elided_allocs;
        s.config.max_instructions = 160 + STEPS;
        step(s);
        assert_eq!((s.pc(), s.global_instruction_count), (resume, 160 + STEPS));
        assert_eq!(s.heap.stats().elided_allocs - elided, 6);
        assert_eq!(s.get_reg(Reg(6)).bits(), Value::from_f64(-68.).bits());
        assert!(s.get_reg(Reg(8)).is_unit());
        assert_eq!(s.get_reg(Reg(9)).bits(), Value::from_f64(3.).bits());
        assert_eq!(s.registers.get_generation(base + 8), before[0] + 4);
        assert_eq!(s.registers.get_generation(base + 9), before[1]);

        prepare(s);
        s.config.max_instructions = 160 + STEPS - 1;
        check_physical_new(s);
    }

    #[test]
    fn one_owner_dispatch_consumes_unary_versions_in_all_turns() {
        let (mut vm, resume) = warm_unary();
        let s = &mut vm.state;
        s.config.max_instructions = 160 + STEPS;
        let before = s.heap.stats().elided_allocs;
        let generations = [8, 9].map(|i| s.registers.get_generation(s.reg_base() + i));
        #[cfg(feature = "heap_census")]
        let counts = closed_counts(s);
        step(s);
        assert_eq!((s.pc(), s.global_instruction_count), (resume, 160 + STEPS));
        #[cfg(feature = "heap_census")]
        assert_eq!(
            closed_counts(s),
            [counts[0] + 1, counts[1] + 4, counts[2] + STEPS]
        );
        assert_eq!(s.heap.stats().elided_allocs - before, 6);
        assert_eq!(s.get_reg(Reg(6)).bits(), Value::from_f64(6.).bits());
        assert_eq!(s.get_reg(Reg(10)).bits(), Value::from_f64(3.).bits());
        for (i, g) in [8, 9].into_iter().zip(generations) {
            assert_eq!(s.registers.get_generation(s.reg_base() + i), g + 4);
            assert!(s.get_reg(Reg(i as u16)).is_unit());
        }
    }

    #[test]
    fn unary_owner_cannot_publish_partial_turns() {
        let (mut vm, _) = warm_unary();
        vm.state.config.max_instructions = 160 + STEPS - 1;
        check_physical_new(&mut vm.state);
        let (mut vm, _) = warm_unary();
        unary_list(&mut vm.state, Value::from_f64(f64::NAN));
        check_physical_new(&mut vm.state);
        let (mut vm, _) = warm_unary();
        vm.state.grad_recording = true;
        check_physical_new(&mut vm.state);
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
    fn closed_calls_keep_positional_inputs_when_the_result_aliases_the_first_argument() {
        // r69 and r70 have the same home positions as the List and accumulator.
        // Their real positions are neither their low bits nor necessarily adjacent.
        const WIDTH: u16 = 72;
        const COST: u64 = STEPS + 4 * 4;
        let (mut m, resume) = program(false, WIDTH, true, |_, ops| {
            ops[20] = I::Call {
                dst: Reg(69),
                func_id: DOUBLE.0,
                args: RegRange::new(Reg(69), 2),
            };
            ops[21] = I::BinaryF {
                op: BinaryFloatOp::Add,
                dst: Reg(10),
                a: Reg(69),
                b: Reg(9),
            };
        });
        // Reverse the inputs and reuse the first argument. The result is the
        // next turn's input: x = 7 - x - x produces 3, 1, 5, -3.
        let other = m.intern_string("other");
        let f = &mut m.functions[DOUBLE.0 as usize];
        let float = TypeRef::Concrete(TypeId::FLOAT);
        f.params.push(ParamDescriptor {
            name: other,
            type_ref: float.clone(),
            ..Default::default()
        });
        f.register_count = 3;
        let sub = |a| I::BinaryF {
            op: BinaryFloatOp::Sub,
            dst: Reg(2),
            a: Reg(a),
            b: Reg(0),
        };
        m.bytecode.truncate(f.bytecode_offset as usize);
        f.bytecode_length = encode_instructions_with_fixup(
            &[
                sub(1),
                sub(2),
                I::DropTyped {
                    src: Reg(0),
                    type_ref: float,
                },
                I::Ret { value: Reg(2) },
            ],
            &mut m.bytecode,
        ) as u32;
        let run = |short| {
            let mut vm = frames(&m, WIDTH);
            let s = &mut vm.state;
            let data = words(s, TypeId::UNIT, &[1., 2., 3., 4.].map(Value::from_f64));
            let n = Value::from_i64(4);
            let list = words(s, TypeId::LIST, &[n, n, data]);
            s.set_reg(Reg(5), list);
            let reset = |s: &mut InterpreterState| {
                prepare(s);
                s.set_reg(Reg(69), Value::from_f64(2.));
                s.set_reg(Reg(70), Value::from_f64(7.));
            };
            let finish = |s: &mut InterpreterState| {
                for _ in 0..COST {
                    if s.call_stack.depth() == 2 && s.pc() == resume {
                        break;
                    }
                    step(s);
                }
                assert_eq!((s.pc(), s.global_instruction_count), (resume, 160 + COST));
                assert_eq!(s.get_reg(Reg(69)).try_as_f64(), Some(-3.));
                assert_eq!(s.get_reg(Reg(70)).try_as_f64(), Some(7.));
                assert_eq!(s.get_reg(Reg(6)).try_as_f64(), Some(2.));
            };
            for _ in 0..4 {
                reset(s);
                finish(s);
            }
            reset(s);
            if short {
                s.config.max_instructions = 160 + COST - 1;
                check_physical_new(s);
                assert_eq!(s.get_reg(Reg(69)).try_as_f64(), Some(2.));
                s.config.max_instructions = 0;
            } else {
                let before = s.heap.stats().elided_allocs;
                s.config.max_instructions = 160 + COST;
                step(s);
                assert_eq!(s.pc(), resume);
                assert_eq!(s.heap.stats().elided_allocs - before, 6);
            }
            finish(s);
            let slot = |s: &InterpreterState, r: u16| {
                let id = s.reg_base() + u32::from(r);
                (
                    (r != 5).then(|| s.get_reg(Reg(r)).bits()),
                    s.registers.get_generation_epoch(id),
                )
            };
            let published = List::from_iter((0..WIDTH).map(|r| slot(s, r)));

            // The graph remains linked. Reject a changed selection or an
            // invalid second input before the first alias can be published.
            reset(s);
            s.config.max_instructions = 0;
            if short {
                s.intercept_verdicts[DOUBLE.0 as usize] = u8::MAX;
            } else {
                s.set_reg(Reg(70), Value::unit());
            }
            let before = [69, 70].map(|r| slot(s, r));
            check_physical_new(s);
            assert_eq!([69, 70].map(|r| slot(s, r)), before);
            published
        };
        assert_eq!(run(false), run(true));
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
        #[cfg(feature = "heap_census")]
        let visits = terminal_visits(s);
        check_physical_new(s);
        #[cfg(feature = "heap_census")]
        assert_eq!(terminal_visits(s), visits);
        assert_eq!(clock(s, base + 8), outer);
        assert_eq!(s.registers.push_frame(2), top);
        // The only changes are the sampling pop and push.
        assert_eq!(clock(s, top), hidden.map(|v| v + 2));
        s.registers.pop_frame(top);
    }

    #[test]
    fn joint_generation_budget_includes_the_overlapping_call_tail() {
        use crate::interpreter::{RegisterFile, registers::{GEN_MAX, LoopFrames}};
        let frames = LoopFrames {
            transfer: 1,
            width: 2,
            turns: 4,
            step_drop: Some(Reg(0)),
            exit_drop: Some(Reg(0)),
        };
        for (slot, required) in [(0, 2 + 15 + 12), (1, 10 + 8), (2, 4)] {
            for short in [false, true] {
                let mut file = RegisterFile::with_capacity(4);
                file.seed_observer_generation(slot, GEN_MAX - required + u32::from(short));
                file.prepare_entry();
                assert_eq!(file.can_retire_loop(0, frames, &[12, 8, 4]), !short);
                if !short {
                    file.retire_loop(frames, &[12, 8, 4]);
                    assert_eq!(file.inactive_generation_epochs::<3>(0)[usize::from(slot)].0, GEN_MAX);
                }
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
    fn terminal_visits(s: &InterpreterState) -> [u64; 2] {
        let report = s.heap.census();
        assert_eq!(report.iteration_losses, 0);
        let base = s.module.get_function(CALLER).unwrap().bytecode_offset as usize;
        let mut counts = [0; 2];
        for (probe, count) in &report.iteration_probes {
            if probe.caller != CALLER || probe.target != DOUBLE {
                continue;
            }
            let mut pc = base + probe.header as usize;
            match probe.reason {
                "terminal_owner_call" => {
                    assert!(matches!(
                        decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
                        I::Call { func_id, .. } if func_id == DOUBLE.0
                    ));
                    counts[0] += *count;
                }
                "terminal_owner_method" => {
                    assert!(matches!(
                        decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
                        I::CallM { .. }
                    ));
                    counts[1] += *count;
                }
                _ => {}
            }
        }
        counts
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

    // A real caller creates the required depth. Warm the method bindings,
    // size classes and proofs only by dispatching the same public entry.
    #[cfg(feature = "heap_census")]
    mod method_entry {
        use super::*;
        use crate::{
            instruction::CompareOp,
            interpreter::{InterpreterError, InterpreterResult},
            module::Constant,
        };

        const ENTRY: FunctionId = FunctionId(4);
        const PRESENT: FunctionId = FunctionId(5);
        const INNER: FunctionId = FunctionId(5);
        const NESTED_COST: u64 = WITH_CALL + 4 * 4;
        const OUTER: Reg = Reg(13);
        const BEFORE: u64 = 1 + 3; // wrapper Call and three caller initializers
        const AFTER: u64 = 2 + 1; // caller LoadUnit and Ret, then wrapper Ret

        #[derive(Clone, Copy, Debug)]
        enum Body {
            Direct,
            DirectStore,
            NestedStore,
            ConditionalStore { generic_slots: u16 },
            Pair,
            DeferredPair,
            Guarded { rejoin: bool, jump_if: bool },
            Bypass,
        }

        impl Body {
            fn expected(self) -> (f64, u64) {
                match self {
                    Self::Direct => (15., WITH_CALL),
                    // Each call returns twice the sum of the first and current
                    // entry, then overwrites the first entry (4, 12, 30, 68).
                    Self::DirectStore => (68., WITH_CALL),
                    Self::NestedStore => (68., NESTED_COST),
                    // The caller reads its prior SetE. The sums 2, 4, 7, 18
                    // take the short arm twice and the nested arm twice.
                    Self::ConditionalStore { .. } => (36., STEPS + 2 * 6 + 2 * 14),
                    // Four times (first + current), plus current.
                    Self::Pair | Self::DeferredPair => (24., STEPS + 4 * 2 * 3),
                    Self::Guarded { .. } => (24., STEPS + 4 * 2 * (3 + 4)),
                    // Each non-skipped x adds (2 * (x + x)) + x.
                    // The turn at index one skips seven caller opcodes.
                    Self::Bypass => (40., STEPS + 3 * 3 - 7),
                }
            }
        }

        const EXTRA: Reg = Reg(15);
        const OUTER_PREFIX: u64 = 6;

        // Build a second, real owner and handler around the inner New. Each
        // method can return early through both regular cleanup sequences.
        fn guarded(m: &mut crate::VbcModule, ops: &mut List<I>, rejoin: bool, jump_if: bool) {
            let release = |src| I::DropTyped {
                src,
                type_ref: OWNER,
            };
            let mut guard = |value, limit| {
                [
                    I::LoadK {
                        dst: Reg(14),
                        const_id: m.add_constant(Constant::Float(limit)).0,
                    },
                    I::CmpF {
                        op: if jump_if { CompareOp::Le } else { CompareOp::Gt },
                        dst: Reg(7),
                        a: value,
                        b: Reg(14),
                    },
                    I::DropTyped {
                        src: Reg(14),
                        type_ref: TypeRef::Concrete(TypeId::FLOAT),
                    },
                    if jump_if {
                        I::JmpIf { cond: Reg(7), offset: 6 }
                    } else {
                        I::JmpNot { cond: Reg(7), offset: 6 }
                    },
                    release(Reg(0)),
                    release(EXTRA),
                    I::TryEnd,
                    I::TryEnd,
                    I::Ret { value },
                ]
            };
            let mut first = guard(Reg(11), 11.);
            if rejoin {
                // A forward jump back onto the continuing path cannot be
                // mistaken for a terminal return, even with a Ret nearby.
                first[4] = I::Jmp { offset: 5 };
            }
            let second = guard(Reg(6), 20.5);
            let added = (first.len() + second.len()) as i32;
            ops[9] = I::TryBegin {
                handler_offset: 29 - 9 + added,
            };
            ops[13] = I::JmpIf {
                cond: Reg(2),
                offset: 26 - 13 + added,
            };
            ops[25] = I::Jmp {
                offset: 10 - 25 - added,
            };
            drop(ops.splice(22..22, second));
            drop(ops.splice(21..21, first));
            let ret = ops.pop().unwrap();
            ops.extend([
                release(EXTRA),
                I::TryEnd,
                ret,
                release(EXTRA),
                I::RethrowException,
            ]);
            let handler_offset = ops.len() as i32 - 2 + 1;
            drop(ops.splice(
                0..0,
                [
                    I::New {
                        dst: EXTRA,
                        type_id: CELL.0,
                        field_count: 3,
                    },
                    I::SetF {
                        obj: EXTRA,
                        field_idx: 0,
                        value: Reg(12),
                    },
                    I::SetF {
                        obj: EXTRA,
                        field_idx: 1,
                        value: Reg(12),
                    },
                    I::LoadFalse { dst: Reg(14) },
                    I::SetF {
                        obj: EXTRA,
                        field_idx: 2,
                        value: Reg(14),
                    },
                    I::TryBegin { handler_offset },
                ],
            ));
        }

        fn machine(body: Body, counted: bool, bad_cleanup: bool) -> Interpreter {
            let (mut m, _) = program(false, 16, true, |m, ops| {
                let method_id = m.intern_string("Float.scale").0;
                let method = |dst, receiver| I::CallM {
                    dst: Reg(dst),
                    receiver: Reg(receiver),
                    method_id,
                    args: RegRange::default(),
                };
                let add = |dst, a, b| I::BinaryF {
                    op: BinaryFloatOp::Add,
                    dst: Reg(dst),
                    a: Reg(a),
                    b: Reg(b),
                };
                match body {
                    Body::Direct => {}
                    Body::DirectStore | Body::NestedStore | Body::ConditionalStore { .. } => {
                        ops[21] = I::SetE {
                            arr: Reg(5),
                            idx: Reg(7),
                            value: Reg(6),
                        };
                        ops[22] = I::Mov { dst: Reg(10), src: Reg(6) };
                    }
                    Body::Pair | Body::DeferredPair | Body::Guarded { .. } => {
                        ops[20] = method(11, 10);
                        ops[21] = method(6, 11);
                        ops[22] = add(6, 6, 9);
                    }
                    Body::Bypass => {
                        ops[16] = I::CmpI {
                            op: CompareOp::Eq,
                            dst: Reg(7),
                            a: Reg(4),
                            b: Reg(12),
                        };
                        ops[17] = I::JmpIf {
                            cond: Reg(7),
                            offset: 25 - 17,
                        };
                        ops[18] = I::GetE {
                            dst: Reg(8),
                            arr: Reg(5),
                            idx: Reg(4),
                        };
                        ops[19] = add(10, 8, 8);
                        ops[20] = method(9, 10);
                        ops[21] = add(6, 6, 9);
                        ops[22] = add(6, 6, 8);
                    }
                }
                if bad_cleanup {
                    // Same successful result. The active landing pad now
                    // observes the sum instead of retiring its producer.
                    ops[29] = I::DropTyped {
                        src: Reg(1),
                        type_ref: TypeRef::Concrete(TypeId(TypeId::FIRST_USER)),
                    };
                }
                if let Body::Guarded { rejoin, jump_if } = body {
                    guarded(m, ops, rejoin, jump_if);
                }
                if matches!(body, Body::DeferredPair | Body::Guarded { .. }) {
                    // The outer projection precedes the transfer and its nested
                    // loop. Neither the two observations nor either cleanup may
                    // discharge the enclosing result before the caller returns.
                    let absent = ops
                        .iter()
                        .rposition(|op| matches!(op, I::Ret { .. }))
                        .unwrap() as i32
                        + 4
                        - 2;
                    drop(ops.splice(
                        0..0,
                        [
                            I::Call {
                                dst: OUTER,
                                func_id: PRESENT.0,
                                args: RegRange::new(Reg(12), 1),
                            },
                            I::IsVar {
                                dst: Reg(14),
                                value: OUTER,
                                tag: 0,
                            },
                            I::JmpIf {
                                cond: Reg(14),
                                offset: absent,
                            },
                            I::GetVariantData {
                                dst: Reg(15),
                                variant: OUTER,
                                field: 0,
                            },
                        ],
                    ));
                }
                drop(ops.splice(
                    0..0,
                    [
                        I::Mov {
                            dst: Reg(5),
                            src: Reg(0),
                        },
                        I::LoadK {
                            dst: Reg(6),
                            const_id: m.add_constant(Constant::Float(0.)).0,
                        },
                        I::LoadI {
                            dst: Reg(12),
                            value: 1,
                        },
                    ],
                ));
            });
            if matches!(body, Body::ConditionalStore { .. }) {
                let limit = m.add_constant(Constant::Float(4.));
                let selector = m.intern_string("Float.scale");
                let f = &mut m.functions[DOUBLE.0 as usize];
                m.bytecode.truncate(f.bytecode_offset as usize);
                f.register_count = 4;
                f.bytecode_length = encode_instructions_with_fixup(
                    &[
                        I::LoadK { dst: Reg(1), const_id: limit.0 },
                        I::CmpF { op: CompareOp::Gt, dst: Reg(2), a: Reg(0), b: Reg(1) },
                        I::DropTyped { src: Reg(1), type_ref: TypeRef::Concrete(TypeId::FLOAT) },
                        I::JmpNot { cond: Reg(2), offset: 3 },
                        I::CallM {
                            dst: Reg(3),
                            receiver: Reg(0),
                            method_id: selector.0,
                            args: RegRange::default(),
                        },
                        I::Jmp { offset: 2 },
                        I::Mov { dst: Reg(3), src: Reg(0) },
                        I::Ret { value: Reg(3) },
                    ],
                    &mut m.bytecode,
                ) as u32;
            } else if !matches!(body, Body::Direct | Body::DirectStore | Body::NestedStore) {
                let selector = m.intern_string("Float.scale");
                let receiver = m.intern_string("self");
                let f = &mut m.functions[DOUBLE.0 as usize];
                f.name = selector;
                f.params[0].name = receiver;
            }
            if matches!(body, Body::NestedStore) {
                let f = &mut m.functions[DOUBLE.0 as usize];
                m.bytecode.truncate(f.bytecode_offset as usize);
                f.register_count = 24;
                f.bytecode_length = encode_instructions_with_fixup(
                    &[
                        I::Mov { dst: Reg(23), src: Reg(0) },
                        I::Call {
                            dst: Reg(23),
                            func_id: INNER.0,
                            args: RegRange::new(Reg(23), 1),
                        },
                        I::DropTyped { src: Reg(0), type_ref: TypeRef::Concrete(TypeId::FLOAT) },
                        I::Ret { value: Reg(23) },
                    ],
                    &mut m.bytecode,
                ) as u32;
            }
            let items = ParamDescriptor {
                name: m.intern_string("items"),
                type_ref: TypeRef::Instantiated {
                    base: TypeId::LIST,
                    args: [TypeRef::Concrete(TypeId::FLOAT)].into(),
                },
                ..Default::default()
            };
            m.functions[CALLER.0 as usize].params.push(items.clone());
            let mut entry = FunctionDescriptor::new(m.intern_string("entry"));
            entry.id = ENTRY;
            entry.register_count = 2;
            entry.has_source_body = true;
            entry.owned_value_parameters = true;
            entry.params.push(items);
            entry.return_type = TypeRef::Concrete(TypeId::FLOAT);
            entry.bytecode_offset = m.bytecode.len() as u32;
            entry.bytecode_length = encode_instructions_with_fixup(
                &[
                    I::Call {
                        dst: Reg(1),
                        func_id: CALLER.0,
                        args: RegRange::new(Reg(0), 1),
                    },
                    I::Ret { value: Reg(1) },
                ],
                &mut m.bytecode,
            ) as u32;
            assert_eq!(m.add_function(entry), ENTRY);
            if let Body::ConditionalStore { generic_slots } = body {
                use crate::types::{TypeParamDescriptor, TypeParamId};
                const GENERIC: FunctionId = FunctionId(6);

                // A real method binding and a concrete generic edge. All
                // three declarations use the existing caller's convention.
                let mut method = m.functions[DOUBLE.0 as usize].clone();
                method.id = INNER;
                method.name = m.intern_string("Float.scale");
                method.params[0].name = m.intern_string("self");
                method.bytecode_offset = m.bytecode.len() as u32;
                method.bytecode_length = encode_instructions_with_fixup(
                    &[
                        I::Mov { dst: Reg(1), src: Reg(0) },
                        I::CallG {
                            dst: Reg(2),
                            func_id: GENERIC.0,
                            type_args: vec![TypeRef::Concrete(TypeId::FLOAT)],
                            args: RegRange::new(Reg(1), 1),
                        },
                        I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(3), a: Reg(2), b: Reg(2) },
                        I::Ret { value: Reg(3) },
                    ],
                    &mut m.bytecode,
                ) as u32;
                assert_eq!(m.add_function(method), INNER);

                let mut child = m.functions[DOUBLE.0 as usize].clone();
                child.id = GENERIC;
                child.name = m.intern_string("identity");
                child.is_generic = true;
                child.type_params.push(TypeParamDescriptor {
                    name: m.intern_string("T"),
                    ..Default::default()
                });
                child.params[0].type_ref = TypeRef::Generic(TypeParamId(0));
                child.return_type = TypeRef::Generic(TypeParamId(0));
                child.register_count = generic_slots;
                child.bytecode_offset = m.bytecode.len() as u32;
                child.bytecode_length = encode_instructions_with_fixup(
                    &[
                        I::Mov { dst: Reg(1), src: Reg(0) },
                        I::DropTyped { src: Reg(0), type_ref: TypeRef::Generic(TypeParamId(0)) },
                        I::Ret { value: Reg(1) },
                    ],
                    &mut m.bytecode,
                ) as u32;
                assert_eq!(m.add_function(child), GENERIC);
            }
            if matches!(body, Body::NestedStore) {
                let mut child = m.functions[DOUBLE.0 as usize].clone();
                child.id = INNER;
                child.name = m.intern_string("inner_double");
                child.bytecode_offset = m.bytecode.len() as u32;
                child.bytecode_length = encode_instructions_with_fixup(
                    &[
                        I::BinaryF { op: BinaryFloatOp::Add, dst: Reg(23), a: Reg(0), b: Reg(0) },
                        I::DropTyped { src: Reg(0), type_ref: TypeRef::Concrete(TypeId::FLOAT) },
                        I::Ret { value: Reg(23) },
                    ],
                    &mut m.bytecode,
                ) as u32;
                assert_eq!(m.add_function(child), INNER);
            }
            if matches!(body, Body::DeferredPair | Body::Guarded { .. }) {
                let mut f = FunctionDescriptor::new(m.intern_string("present"));
                f.id = PRESENT;
                f.has_source_body = true;
                f.owned_value_parameters = true;
                f.register_count = 3;
                f.return_type = TypeRef::Concrete(TypeId(TypeId::FIRST_USER));
                f.params.push(ParamDescriptor {
                    name: m.intern_string("value"),
                    type_ref: TypeRef::Concrete(TypeId::INT),
                    ..Default::default()
                });
                f.bytecode_offset = m.bytecode.len() as u32;
                f.bytecode_length = encode_instructions_with_fixup(
                    &[
                        I::MakeVariantTyped {
                            dst: Reg(1),
                            type_id: TypeId::FIRST_USER,
                            tag: 1,
                            field_count: 1,
                        },
                        I::SetVariantData {
                            variant: Reg(1),
                            field: 0,
                            value: Reg(0),
                        },
                        I::Mov {
                            dst: Reg(2),
                            src: Reg(1),
                        },
                        I::Ret { value: Reg(2) },
                    ],
                    &mut m.bytecode,
                ) as u32;
                assert_eq!(m.add_function(f), PRESENT);
            }
            m.finalize_header();
            InterpreterImage::decode(&serialize_module(&m).unwrap())
                .unwrap()
                .instantiate(InterpreterConfig {
                    timeout_ms: 0,
                    count_instructions: counted,
                    ..Default::default()
                })
                .unwrap()
        }

        fn inputs(s: &mut InterpreterState, last: f64) -> Value {
            let values = [1., 2., 3., last].map(Value::from_f64);
            let data = words(s, TypeId::UNIT, &values);
            let four = Value::from_i64(4);
            words(s, TypeId::LIST, &[four, four, data])
        }

        fn invoke(vm: &mut Interpreter) -> InterpreterResult<Value> {
            let items = inputs(&mut vm.state, 4.);
            vm.execute_function_with_args(ENTRY, &[items])
        }

        fn run(body: Body, counted: bool, bad_cleanup: bool) -> (Interpreter, [u64; 3]) {
            let (value, steps) = body.expected();
            let mut vm = machine(body, counted, bad_cleanup);
            let mut delta = [0; 3];
            for _ in 0..6 {
                let before = vm.state.global_instruction_count;
                let start = closed_counts(&vm.state);
                assert_eq!(
                    invoke(&mut vm).unwrap().try_as_f64(),
                    Some(value),
                    "{body:?}"
                );
                assert_eq!(vm.state.call_stack.depth(), 0);
                assert_eq!(
                    vm.state.global_instruction_count - before,
                    BEFORE + steps + AFTER,
                    "{body:?}",
                );
                let end = closed_counts(&vm.state);
                delta = std::array::from_fn(|i| end[i] - start[i]);
                if counted || bad_cleanup {
                    assert_eq!(delta, [0; 3], "{body:?}");
                }
            }
            (vm, delta)
        }

        #[test]
        fn closed_flow_counts_only_committed_graphs_at_the_same_header() {
            let (mut linear, resume) = warm();
            let before = closed_counts(&linear.state);
            step(&mut linear.state);
            assert_eq!(linear.state.pc(), resume);
            assert_eq!(
                closed_counts(&linear.state),
                [before[0] + 1, before[1] + 4, before[2] + STEPS]
            );
            assert_eq!(flow_counts(&linear.state), [0; 3]);

            let vm = machine(Body::Pair, false, false);
            let empty = serde_json::to_value(vm.state.heap.census()).unwrap();
            assert_eq!(empty["closed_flow_version"], 1);
            assert_eq!(flow_counts(&vm.state), [0; 3]);
            for body in [Body::DirectStore, Body::Pair] {
                let (mut vm, accepted) = run(body, false, false);
                assert_eq!(accepted, [1, 4, body.expected().1]);
                let before = flow_counts(&vm.state);
                assert_eq!(before, closed_counts(&vm.state));
                vm.state.config.max_instructions =
                    vm.state.global_instruction_count + BEFORE + body.expected().1 - 1;
                assert!(matches!(
                    invoke(&mut vm),
                    Err(InterpreterError::InstructionLimitExceeded { .. })
                ));
                assert_eq!(flow_counts(&vm.state), before);
                assert_eq!(closed_counts(&vm.state), before);
            }
        }

        fn flow_counts(s: &InterpreterState) -> [u64; 3] {
            let report = s.heap.census();
            assert_eq!(report.iteration_losses, 0);
            let rows = &report.iteration_probes;
            [
                ("iteration_closed_flow_owner", "iteration_closed_owner"),
                ("iteration_closed_flow_turns", "iteration_closed_turns"),
                ("iteration_closed_flow_steps", "iteration_closed_steps"),
            ]
            .map(|(flow, total)| {
                rows.iter()
                    .filter(|(p, _)| p.reason == flow)
                    .map(|(p, n)| {
                        assert!(*n > 0);
                        assert!(rows.iter().any(|(q, m)| {
                            q.reason == total
                                && m >= n
                                && p.caller == q.caller
                                && p.header == q.header
                                && p.target == q.target
                        }));
                        *n
                    })
                    .sum()
            })
        }

        #[test]
        fn terminal_probes_charge_only_taken_calls_at_the_closed_commit() {
            for (body, expected) in [
                (Body::Direct, [4, 0]),
                (Body::DirectStore, [4, 0]),
                (Body::NestedStore, [4, 0]),
                (Body::Pair, [0, 8]),
                (Body::Bypass, [0, 3]),
            ] {
                let (mut vm, _) = run(body, false, false);
                let before = terminal_visits(&vm.state);
                let owners = closed_counts(&vm.state);
                assert_eq!(invoke(&mut vm).unwrap().try_as_f64(), Some(body.expected().0));
                let after = terminal_visits(&vm.state);
                assert_eq!(closed_counts(&vm.state)[0], owners[0] + 1);
                assert_eq!(
                    [after[0] - before[0], after[1] - before[1]],
                    expected, "{body:?}"
                );
            }
        }

        #[test]
        fn direct_call_reaches_the_original_closed_route_from_the_public_entry() {
            assert_eq!(run(Body::Direct, false, false).1, [1, 4, WITH_CALL]);
        }

        #[test]
        fn scalar_call_store_budget_never_publishes_the_next_instruction() {
            use crate::interpreter::dispatch_table::handlers::list_storage::DirectList;

            // Before the fourth Call. The transfer costs 12, each complete
            // turn 37, then producer + projection 23 and five caller ops.
            const BEFORE_CALL: u64 = BEFORE + 12 + 3 * 37 + 23 + 5;
            for counted in [true, false] {
                for paid in 0..=5 {
                    let (mut vm, accepted) = run(Body::DirectStore, counted, false);
                    if !counted {
                        assert_eq!(accepted, [1, 4, WITH_CALL]);
                    }
                    let counts = closed_counts(&vm.state);
                    let visits = terminal_visits(&vm.state);
                    let limit = vm.state.global_instruction_count + BEFORE_CALL + paid;
                    let items = inputs(&mut vm.state, 4.);
                    vm.state.config.max_instructions = limit;
                    assert!(matches!(
                        vm.execute_function_with_args(ENTRY, &[items]),
                        Err(InterpreterError::InstructionLimitExceeded { count, .. })
                            if count == limit + 1
                    ));
                    assert_eq!(closed_counts(&vm.state), counts);
                    assert_eq!(terminal_visits(&vm.state), visits);
                    // Call, AddF, DropTyped, Ret and finally SetE. The first
                    // three stores remain visible even if the callee traps.
                    let data = DirectList::borrow(&vm.state, items).unwrap();
                    let expected = if paid < 5 { 30. } else { 68. };
                    for (i, value) in [expected, 2., 3., 4.].into_iter().enumerate() {
                        assert_eq!(
                            data.get(i as i64).unwrap().try_as_f64(),
                            Some(value),
                            "counted={counted} paid={paid} slot={i}"
                        );
                    }
                }
            }
        }

        #[test]
        fn nested_call_store_replays_each_budget_edge_with_its_physical_frame() {
            use crate::interpreter::dispatch_table::handlers::list_storage::DirectList;

            // Fourth Call. Each complete turn adds the four-op wrapper to
            // DirectStore. The nested Call aliases its only argument in r23.
            const EDGE: u64 = BEFORE + 12 + 3 * 41 + 23 + 5;
            for paid in 0..=9 {
                let (mut fast, accepted) = run(Body::NestedStore, false, false);
                assert_eq!(accepted, [1, 4, NESTED_COST]);
                let (mut counted, _) = run(Body::NestedStore, true, false);
                for vm in [&mut fast, &mut counted] {
                    let counts = closed_counts(&vm.state);
                    let visits = terminal_visits(&vm.state);
                    let limit = vm.state.global_instruction_count + EDGE + paid;
                    vm.state.config.max_instructions = limit;
                    let items = inputs(&mut vm.state, 4.);
                    assert!(matches!(
                        vm.execute_function_with_args(ENTRY, &[items]),
                        Err(InterpreterError::InstructionLimitExceeded { count, .. })
                            if count == limit + 1
                    ));
                    assert_eq!(closed_counts(&vm.state), counts);
                    assert_eq!(terminal_visits(&vm.state), visits);
                    // Call, Mov, Call, AddF, Drop, Ret, Drop, Ret, SetE.
                    let (depth, target) = match paid {
                        1 | 2 | 6 | 7 => (3, DOUBLE),
                        3..=5 => (4, INNER),
                        _ => (2, CALLER),
                    };
                    let stack = &vm.state.call_stack;
                    assert_eq!(stack.depth(), depth, "paid={paid}");
                    assert_eq!(stack.current().unwrap().function, target, "paid={paid}");
                    let data = DirectList::borrow(&vm.state, items).unwrap();
                    let expected = if paid < 9 { 30. } else { 68. };
                    assert_eq!(data.get(0).unwrap().try_as_f64(), Some(expected));
                    if matches!(paid, 2 | 4..=7) {
                        let value = if paid == 2 { 34. } else { 68. };
                        assert_eq!(vm.state.get_reg(Reg(23)).try_as_f64(), Some(value));
                    }
                }
                let (a, b) = (&fast.state, &counted.state);
                assert_eq!(a.pc(), b.pc());
                assert_eq!(a.call_stack.stack_trace(), b.call_stack.stack_trace());
                for (f, g) in a.call_stack.iter().zip(b.call_stack.iter()) {
                    assert_eq!((f.reg_base, f.reg_count), (g.reg_base, g.reg_count));
                    assert_eq!(
                        (f.return_pc, f.return_reg, f.caller_base),
                        (g.return_pc, g.return_reg, g.caller_base)
                    );
                }
                let handler = |s: &InterpreterState| {
                    s.exception_handlers.peek().map(|h| {
                        (h.func_id, h.stack_depth, h.reg_base, h.handler_pc)
                    })
                };
                assert_eq!(handler(a), handler(b));
                assert_eq!(a.registers.top(), b.registers.top());
                for i in 0..a.registers.top() as u32 {
                    assert_eq!(
                        a.registers.get_generation_epoch(i),
                        b.registers.get_generation_epoch(i),
                        "paid={paid} slot={i}"
                    );
                }
            }
        }

        #[test]
        fn conditional_method_store_closes_both_arms_and_replays_the_last_nested_call() {
            use crate::interpreter::dispatch_table::handlers::list_storage::DirectList;

            let body = Body::ConditionalStore { generic_slots: 2 };
            let (value, steps) = body.expected();
            // Before the fourth Call, two 40-step turns and one 48-step turn.
            // The last turn pays Call, LoadK, CmpF, Drop, JmpNot, CallM,
            // Mov, CallG, Mov, Drop, Ret, AddF, Ret, Jmp, Ret and SetE.
            const EDGE: u64 = BEFORE + 12 + 2 * 40 + 48 + 23 + 5;
            let seal = BEFORE + steps;
            let full = seal + AFTER;
            for budget in (EDGE..=EDGE + 16).chain([seal - 1, seal, full]) {
                let (mut fast, accepted) = run(body, false, false);
                let (mut counted, _) = run(body, true, false);
                assert_eq!(accepted, [1, 4, steps]);
                for vm in [&mut fast, &mut counted] {
                    let owners = closed_counts(&vm.state);
                    let visits = terminal_visits(&vm.state);
                    let limit = vm.state.global_instruction_count + budget;
                    vm.state.config.max_instructions = limit;
                    let items = inputs(&mut vm.state, 4.);
                    let result = vm.execute_function_with_args(ENTRY, &[items]);
                    if budget == full {
                        assert_eq!(result.unwrap().try_as_f64(), Some(value));
                        assert_eq!(vm.state.global_instruction_count, limit);
                    } else {
                        assert!(matches!(
                            result,
                            Err(InterpreterError::InstructionLimitExceeded { count, .. })
                                if count == limit + 1
                        ), "budget={budget}");
                    }
                    let sealed = !vm.state.config.count_instructions && budget >= seal;
                    let end = closed_counts(&vm.state);
                    let delta: [u64; 3] = std::array::from_fn(|i| end[i] - owners[i]);
                    assert_eq!(delta, if sealed { accepted } else { [0; 3] }, "budget={budget}");
                    assert_eq!(
                        terminal_visits(&vm.state),
                        [visits[0] + if sealed { 4 } else { 0 }, visits[1]]
                    );
                    let data = DirectList::borrow(&vm.state, items).unwrap();
                    let first = if budget < EDGE + 16 { 14. } else { value };
                    for (i, x) in [first, 2., 3., 4.].into_iter().enumerate() {
                        assert_eq!(data.get(i as i64).unwrap().try_as_f64(), Some(x), "budget={budget}");
                    }
                }
                let (a, b) = (&fast.state, &counted.state);
                assert_eq!(a.call_stack.stack_trace(), b.call_stack.stack_trace(), "budget={budget}");
                if budget < full {
                    assert_eq!(a.pc(), b.pc(), "budget={budget}");
                }
                assert_eq!(a.registers.top(), b.registers.top());
                for slot in 0..a.registers.top() as u32 {
                    assert_eq!(
                        a.registers.get_generation_epoch(slot),
                        b.registers.get_generation_epoch(slot),
                        "budget={budget} slot={slot}"
                    );
                }
            }
        }

        #[test]
        fn conditional_store_shares_the_producer_window_and_reserves_only_the_taken_tail() {
            use crate::interpreter::{
                dispatch_table::handlers::list_storage::DirectList, registers::GEN_MAX,
            };

            const BASE: usize = 2 + 16; // ENTRY and CALLER stay live.
            let observe = |s: &InterpreterState| s.registers.inactive_generation_epochs::<14>(BASE);
            let refusals = |s: &InterpreterState, reason: &str| {
                s.heap
                    .census()
                    .iteration_probes
                    .iter()
                    .filter(|(p, _)| {
                        p.caller == CALLER && p.target == FunctionId(0) && p.reason == reason
                    })
                    .map(|(_, count)| *count)
                    .sum::<u64>()
            };
            for generic_slots in [2, 6] {
                let body = Body::ConditionalStore { generic_slots };
                let (value, steps) = body.expected();
                // Only the generic declaration's width changes. Two turns
                // call the wrapper alone, two visit all 4 + 4 + N slots.
                // Transfer: 2 slots once. Producer: 12 slots five times,
                // with four drops at +5. Wrapper drops +1, generic drops +8.
                let mut expected = [20, 24, 18, 18, 14, 18, 14, 14, 16, 14, 10, 10, 0, 0];
                if generic_slots == 6 {
                    expected[10..].copy_from_slice(&[14, 14, 4, 4]);
                }
                // Establish the physical reference with the public entry.
                let (mut counted, _) = run(body, true, false);
                let initial = observe(&counted.state);
                let start = counted.state.global_instruction_count;
                assert_eq!(invoke(&mut counted).unwrap().try_as_f64(), Some(value));
                assert_eq!(
                    counted.state.global_instruction_count - start,
                    BEFORE + steps + AFTER
                );
                let physical = observe(&counted.state);
                for i in 0..expected.len() {
                    assert_eq!(
                        physical[i],
                        (initial[i].0 + expected[i], initial[i].1),
                        "slot {i}"
                    );
                }

                // The overlapping slot +8 receives ten producer and six
                // callee increments. The wide call alone reaches +13.
                for (offset, spare, short_fuel, commit) in [
                    (8, 16, false, true),
                    (8, 15, false, false),
                    (10, expected[10], false, true),
                    (10, expected[10] - 1, false, false),
                    (13, 4, false, true),
                    (13, 3, false, generic_slots == 2),
                    (8, 16, true, false),
                ] {
                    let (mut vm, warm) = run(body, false, false);
                    assert_eq!(warm, [1, 4, steps]);
                    let s = &mut vm.state;
                    s.registers
                        .seed_observer_generation((BASE + offset) as u16, GEN_MAX - spare);
                    let items = inputs(s, 4.);
                    assert!(!s.transient.enter(0, &s.module));
                    s.call_stack.push_frame(ENTRY, 2, 0, Reg(0)).unwrap();
                    s.registers.push_frame(2);
                    s.set_reg(Reg(0), items);
                    let start = s.global_instruction_count;
                    let seal = start + BEFORE + steps;
                    s.config.max_instructions = seal - u64::from(short_fuel);
                    for _ in 0..BEFORE {
                        step(s);
                    }
                    assert_eq!(s.call_stack.current().unwrap().function, CALLER);
                    assert_eq!(s.registers.top(), BASE);
                    // These slots are reached only by the wide virtual call.
                    // Neither publication nor refusal may clear their physical bits.
                    for r in [12, 13] {
                        s.registers.set(BASE as u32, Reg(r), Value::from_i64(i64::from(r)));
                    }
                    let before = observe(s);
                    let epoch = s.registers.global_epoch();
                    let owner = |s: &InterpreterState| {
                        (
                            s.registers.get_generation_epoch(s.reg_base()),
                            s.call_stack.current_receiver_may_be_borrowed(Reg(0)),
                        )
                    };
                    let receiver = owner(s);
                    let owners = closed_counts(s);
                    let visits = terminal_visits(s);
                    let reason = if short_fuel {
                        "closed_refuse_budget"
                    } else {
                        "closed_refuse_generation"
                    };
                    let rejected = refusals(s, reason);
                    let allocs = s.heap.stats().total_allocs;
                    step(s); // Real New handler. Inspect before any fallback transfer.
                    let after = observe(s);
                    for r in [12, 13] {
                        let marker = s.registers.get(BASE as u32, Reg(r));
                        assert_eq!(marker.bits(), Value::from_i64(i64::from(r)).bits());
                    }
                    assert_eq!(s.registers.global_epoch(), epoch);
                    assert_eq!(s.registers.top(), BASE);
                    assert_eq!(s.call_stack.depth(), 2);
                    assert!(s.exception_handlers.is_empty());
                    let first = DirectList::borrow(s, items)
                        .unwrap()
                        .get(0)
                        .unwrap()
                        .try_as_f64();
                    if !commit {
                        assert_eq!(s.global_instruction_count, start + BEFORE + 1);
                        assert_eq!(refusals(s, reason), rejected + 1);
                        assert_eq!(after, before);
                        assert_eq!(owner(s), receiver);
                        assert_eq!(closed_counts(s), owners);
                        assert_eq!(terminal_visits(s), visits);
                        assert_eq!(s.heap.stats().total_allocs, allocs + 1);
                        assert!(s.get_reg(Reg(1)).is_regular_ptr());
                        assert_eq!(first, Some(1.));
                        continue;
                    }
                    assert_eq!(refusals(s, reason), rejected);
                    assert_eq!(s.global_instruction_count, seal);
                    let counts = closed_counts(s);
                    assert_eq!(std::array::from_fn(|i| counts[i] - owners[i]), warm);
                    assert_eq!(terminal_visits(s), [visits[0] + 4, visits[1]]);
                    assert_eq!(first, Some(value));
                    for i in 0..after.len() {
                        assert_eq!(
                            after[i],
                            (before[i].0 + expected[i], before[i].1),
                            "width={generic_slots} offset={offset} spare={spare} slot={i}"
                        );
                    }
                }
            }
        }

        #[test]
        fn nested_call_store_reserves_both_frames_and_the_last_generation() {
            use crate::interpreter::{CallStack, registers::GEN_MAX};
            use crate::interpreter::dispatch_table::handlers::list_storage::DirectList;

            for depth in [3, 4] {
                for spare in [7, 8] {
                    let (mut vm, accepted) = run(Body::NestedStore, false, false);
                    assert_eq!(accepted, [1, 4, NESTED_COST]);
                    vm.state.call_stack = CallStack::with_max_depth(depth);
                    let counts = closed_counts(&vm.state);
                    let visits = terminal_visits(&vm.state);
                    // Entry + caller + wrapper + inner slot 23. Four nested
                    // push/pop pairs retire this slot exactly eight times.
                    vm.state.registers.seed_observer_generation(2 + 16 + 24 + 23, GEN_MAX - spare);
                    let end = vm.state.global_instruction_count + BEFORE + NESTED_COST + AFTER;
                    vm.state.config.max_instructions = end;
                    let items = inputs(&mut vm.state, 4.);
                    let result = vm.execute_function_with_args(ENTRY, &[items]);
                    let after = closed_counts(&vm.state);
                    let delta: [u64; 3] = std::array::from_fn(|i| after[i] - counts[i]);
                    let allowed = depth == 4 && spare == 8;
                    assert_eq!(delta, if allowed { accepted } else { [0; 3] });
                    let paid = if allowed { 4 } else { 0 };
                    assert_eq!(terminal_visits(&vm.state), [visits[0] + paid, visits[1]]);
                    let data = DirectList::borrow(&vm.state, items).unwrap();
                    if depth == 3 {
                        assert!(matches!(
                            result,
                            Err(InterpreterError::StackOverflow { depth: 3, max_depth: 3 })
                        ));
                        assert_eq!(data.get(0).unwrap().try_as_f64(), Some(1.));
                    } else {
                        assert_eq!(result.unwrap().try_as_f64(), Some(68.));
                        assert_eq!(data.get(0).unwrap().try_as_f64(), Some(68.));
                        assert_eq!(vm.state.global_instruction_count, end);
                        assert_eq!(vm.state.call_stack.depth(), 0);
                        assert_eq!(vm.state.registers.top(), 0);
                        assert!(vm.state.exception_handlers.is_empty());
                    }
                }
            }
        }

        #[test]
        fn both_shapes_match_counted_execution_and_refuse_live_handlers_and_short_fuel() {
            for body in [Body::Pair, Body::Bypass] {
                let _ = run(body, true, false);
                let _ = run(body, false, true);
                let (mut vm, _) = run(body, false, false);
                let before = closed_counts(&vm.state);
                let limit = vm.state.global_instruction_count + BEFORE + body.expected().1 - 1;
                vm.state.config.max_instructions = limit;
                assert!(matches!(invoke(&mut vm),
                    Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1
                ));
                assert_eq!(closed_counts(&vm.state), before, "{body:?}");
            }
        }

        #[test]
        fn two_method_obligations_close_in_one_owner_commit() {
            let body = Body::Pair;
            assert_eq!(run(body, false, false).1, [1, 4, body.expected().1]);
        }

        #[test]
        fn deferred_projection_survives_short_fuel_and_exact_owner_commit() {
            check_commit(Body::DeferredPair, 4., false);
        }

        #[test]
        fn guarded_methods_keep_cleanup_in_the_vm_on_either_late_return() {
            check_guarded_returns(false);
        }

        #[test]
        fn guarded_methods_jump_if_continues_on_equality_and_preserves_both_exits() {
            check_guarded_returns(true);
        }

        fn check_guarded_returns(jump_if: bool) {
            let body = Body::Guarded { rejoin: false, jump_if };
            let mut scalar = machine(body, true, false);
            let mut fast = machine(body, false, false);
            for _ in 0..6 {
                assert_eq!(invoke(&mut fast).unwrap().try_as_f64(), Some(24.));
            }
            // Both exits happen only on turn four. Reusing the same image
            // between them must not cache a comparison or lose a handler.
            // All operands are finite. At 4.5 the first comparison is
            // exactly 11, at 4.125 the second is exactly 20.5.
            for (last, expected, closes) in [
                (4., 24., true),
                (5., 12., false),
                (4.5, 22., false),
                (4.125, 24.625, true),
                (4.25, 21., false),
                (4., 24., true),
            ] {
                let execute = |vm: &mut Interpreter| {
                    let items = inputs(&mut vm.state, last);
                    let start = vm.state.global_instruction_count;
                    let result = vm.execute_function_with_args(ENTRY, &[items]).unwrap();
                    assert_eq!(result.try_as_f64(), Some(expected));
                    assert_eq!(vm.state.call_stack.depth(), 0);
                    assert!(vm.state.exception_handlers.is_empty());
                    vm.state.global_instruction_count - start
                };
                let before = closed_counts(&fast.state);
                assert_eq!(execute(&mut fast), execute(&mut scalar));
                let after = closed_counts(&fast.state);
                let delta = std::array::from_fn(|i| after[i] - before[i]);
                assert_eq!(
                    delta,
                    if closes {
                        [1, 4, body.expected().1]
                    } else {
                        [0; 3]
                    }
                );
            }
            check_commit(body, 4., false);
            check_commit(body, 5., true);
            check_commit(body, 4.25, true);
        }

        #[test]
        fn guarded_methods_reject_rejoining_side_paths_and_wrong_unwind_owner() {
            for rejoin in [false, true] {
                let body = Body::Guarded { rejoin, jump_if: false };
                let mut vm = machine(body, false, !rejoin);
                for _ in 0..6 {
                    assert_eq!(invoke(&mut vm).unwrap().try_as_f64(), Some(24.));
                    assert_eq!(closed_counts(&vm.state), [0; 3]);
                }
            }
        }

        fn check_commit(body: Body, last: f64, side_exit: bool) {
            use crate::interpreter::dispatch_table::handlers::scalar_leaf::execute_owner;

            let (value, steps) = body.expected();
            let mut vm = machine(body, false, false);
            for _ in 0..6 {
                assert_eq!(invoke(&mut vm).unwrap().try_as_f64(), Some(value));
            }
            let s = &mut vm.state;
            let items = inputs(s, last);
            assert!(!s.transient.enter(0, &s.module));
            s.call_stack.push_frame(ENTRY, 2, 0, Reg(0)).unwrap();
            s.registers.push_frame(2);
            s.set_reg(Reg(0), items);
            // The real producer and tag guard create the only receipt.
            let guarded = matches!(body, Body::Guarded { .. });
            let stop = s.global_instruction_count
                + BEFORE
                + 1
                + 4
                + 3
                + if guarded { OUTER_PREFIX } else { 0 };
            s.config.max_instructions = stop;
            while s.global_instruction_count < stop {
                step(s);
            }
            assert_eq!(s.global_instruction_count, stop);
            assert_eq!(s.call_stack.current().unwrap().function, CALLER);
            let start = s.module.get_function(CALLER).unwrap().bytecode_offset as usize;
            let mut pc = start + s.pc() as usize;
            let I::New {
                dst,
                type_id,
                field_count,
            } = decode_instruction(&s.module.bytecode, &mut pc).unwrap()
            else {
                panic!("expected New")
            };
            // Match handle_new after decoding and paying for New. Inspect
            // the refusal before ordinary allocation can overwrite dst.
            let paid_pc = (pc - start) as u32;
            s.set_pc(paid_pc);
            s.global_instruction_count += 1;
            let attempt = |s: &mut InterpreterState| {
                execute_owner(s, dst, TypeId(type_id), field_count as usize)
            };
            let registers = |s: &InterpreterState| {
                std::array::from_fn::<_, 16, _>(|i| {
                    (
                        s.get_reg(Reg(i as u16)).bits(),
                        s.registers.get_generation_epoch(s.reg_base() + i as u32),
                    )
                })
            };
            let initial = registers(s);
            let outer = s.get_reg(OUTER);
            let handler = s.exception_handlers.peek().map(|h| h.handler_pc);
            assert_eq!(handler.is_some(), guarded);
            let check_live = |s: &InterpreterState| {
                let deferred = &s.transient.local_lists.deferred;
                assert_eq!(deferred.depth, 2);
                assert!(deferred.permits_closed_owner(s, 0));
                assert!(!deferred.permits_closed_owner(s, 1 << OUTER.0));
                assert_eq!(registers(s)[13], initial[13]);
                assert_eq!(s.exception_handlers.peek().map(|h| h.handler_pc), handler);
                if guarded {
                    let extra = s.get_reg(EXTRA);
                    assert!(extra.is_regular_ptr() && s.heap.contains(extra.as_ptr()));
                    assert_eq!(registers(s)[15], initial[15]);
                }
                assert!(outer.is_regular_ptr() && s.heap.contains(outer.as_ptr()));
            };
            check_live(s);
            let before = closed_counts(s);
            let frees = s.heap.stats().total_frees;
            let visits = terminal_visits(s);
            let end = stop + steps;
            s.config.max_instructions = if side_exit { 0 } else { end - 1 };
            assert!(!attempt(s));
            assert_eq!((s.global_instruction_count, s.pc()), (stop + 1, paid_pc));
            assert_eq!(registers(s), initial);
            assert_eq!(closed_counts(s), before);
            assert_eq!(s.heap.stats().total_frees, frees);
            assert_eq!(terminal_visits(s), visits);
            check_live(s);
            if side_exit {
                return;
            }

            s.config.max_instructions = end;
            assert!(attempt(s));
            let after = closed_counts(s);
            assert_eq!(std::array::from_fn(|i| after[i] - before[i]), [1, 4, steps]);
            assert_eq!(terminal_visits(s), [visits[0], visits[1] + 8]);
            assert_eq!(s.global_instruction_count, end);
            assert_eq!(s.get_reg(Reg(6)).try_as_f64(), Some(value));
            check_live(s);
            s.config.max_instructions = 0;
            step(s); // LoadUnit
            if guarded {
                let extra = s.get_reg(EXTRA);
                step(s); // DropTyped
                assert!(!s.heap.contains(extra.as_ptr()));
                step(s); // TryEnd
                assert!(s.exception_handlers.is_empty());
            }
            step(s); // Ret to entry releases the enclosing receipt.
            assert_eq!(s.call_stack.depth(), 1);
            assert_eq!(s.transient.local_lists.deferred.depth, 0);
            assert!(!s.heap.contains(outer.as_ptr()));
        }

        #[test]
        fn bypass_uses_the_current_payload_on_every_turn_of_one_owner_commit() {
            let body = Body::Bypass;
            assert_eq!(run(body, false, false).1, [1, 4, body.expected().1]);
        }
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
    fn root_owner_requires_the_exact_prior_loan_and_replays_its_generation() {
        fn at_root() -> (Interpreter, u32) {
            let (mut vm, resume) = warm();
            let s = &mut vm.state;
            let list = s.get_reg(Reg(5));
            let nested = s.call_stack.pop_frame().unwrap();
            s.registers.pop_frame(nested.reg_base);
            s.set_reg(Reg(5), list);
            assert_eq!(s.call_stack.depth(), 1);
            // A nested lifetime has prepared both return edges. Even with
            // a matching bucket, a first root loan must follow dispatch.
            s.call_stack.borrow_receiver(Reg(24)).unwrap();
            assert!(s.call_stack.current().unwrap().receiver_may_be_borrowed(Reg(0)));
            assert!(!s.call_stack.current_receiver_may_be_borrowed(Reg(0)));
            prepare(s);
            check_physical_new(s);
            assert!(!s.call_stack.current_receiver_may_be_borrowed(Reg(0)));
            finish(s, resume);
            assert!(s.call_stack.current_receiver_may_be_borrowed(Reg(0)));
            prepare(s);
            (vm, resume)
        }

        fn finish(s: &mut InterpreterState, resume: u32) {
            for _ in 0..STEPS {
                if s.call_stack.depth() == 1 && s.pc() == resume {
                    break;
                }
                step(s);
            }
            assert_eq!((s.call_stack.depth(), s.pc()), (1, resume));
            assert_eq!(s.global_instruction_count, 160 + STEPS);
            assert_eq!(s.get_reg(Reg(6)).try_as_f64(), Some(28.));
            assert!(s.exception_handlers.peek().is_none());
        }

        let (mut fast, resume) = at_root();
        let (mut reference, _) = at_root();
        let s = &mut fast.state;
        let before = s.heap.stats().elided_allocs;
        s.config.max_instructions = 160 + STEPS;
        step(s);
        assert_eq!(s.heap.stats().elided_allocs - before, 6);
        assert_eq!(s.pc(), resume);
        finish(s, resume);

        let ordinary = &mut reference.state;
        ordinary.config.max_instructions = 160 + STEPS - 1;
        check_physical_new(ordinary);
        ordinary.config.max_instructions = 0;
        finish(ordinary, resume);
        for i in 0..SLOTS {
            let reg = Reg(i);
            assert_eq!(s.call_stack.current_receiver_may_be_borrowed(reg),
                ordinary.call_stack.current_receiver_may_be_borrowed(reg));
            assert_eq!(s.registers.get_generation_epoch(u32::from(i)),
                ordinary.registers.get_generation_epoch(u32::from(i)));
            if i != 5 {
                assert_eq!(s.get_reg(reg).bits(), ordinary.get_reg(reg).bits(), "r{i}");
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
        let grant = s.call_stack.stage_owner_receiver(Reg(0)).unwrap();
        drop(grant);
        assert!(!s.call_stack.current_receiver_may_be_borrowed(Reg(0)));
        assert!(s.call_stack.stage_owner_receiver(Reg(12)).is_none());
        s.call_stack.pop_frame().unwrap();
        assert!(s.call_stack.stage_owner_receiver(Reg(0)).is_none());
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
        #[cfg(feature = "heap_census")]
        let before = refusals(s, "closed_refuse_heap");
        check_physical_new(s);
        #[cfg(feature = "heap_census")]
        assert_eq!(refusals(s, "closed_refuse_heap"), before.map(|n| n + 1));
        assert!(!s.call_stack.current_receiver_may_be_borrowed(Reg(0)));
        assert!(s.cbgr_mutable_ptrs.remove(&addr));
    }

    #[cfg(feature = "heap_census")]
    fn refusals(s: &InterpreterState, reason: &str) -> [u64; 2] {
        let report = s.heap.census();
        assert_eq!(report.iteration_losses, 0);
        let start = s.module.get_function(CALLER).unwrap().bytecode_offset as usize;
        let mut pc = start;
        for _ in 0..10 {
            decode_instruction(&s.module.bytecode, &mut pc).unwrap();
        }
        let header = (pc - start) as u32;
        assert!(matches!(
            decode_instruction(&s.module.bytecode, &mut pc).unwrap(),
            I::BindMethodReceiver { .. }
        ));
        let mut counts = [0, 0];
        for (p, count) in &report.iteration_probes {
            if p.caller == CALLER && p.target == FunctionId(0)
                && p.reason.starts_with("closed_refuse_")
            {
                counts[0] += *count;
                if p.header == header && p.reason == reason {
                    counts[1] += *count;
                }
            }
        }
        counts
    }

    #[test]
    fn short_budget_keeps_a_single_paid_new_and_a_physical_owner() {
        let (mut vm, _) = warm();
        vm.state.config.max_instructions = 160 + STEPS - 1;
        #[cfg(feature = "heap_census")]
        let before = refusals(&vm.state, "closed_refuse_budget");
        check_physical_new(&mut vm.state);
        #[cfg(feature = "heap_census")]
        assert_eq!(refusals(&vm.state, "closed_refuse_budget"), before.map(|n| n + 1));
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
                _ => s.dispatch_deadline = Some(std::time::Instant::now()),
            }
            check_physical_new(s);
        }
    }
}
