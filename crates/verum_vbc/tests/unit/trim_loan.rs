//! Differential wire tests. Only the verified image can borrow across Trim.
use super::{BorrowedBytes, Value};
use crate::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, TextSubOpcode},
    interpreter::{
        Interpreter, InterpreterConfig, InterpreterImage,
        dispatch_table::handlers::text_storage::split_checked,
    },
    module::{Constant, ParamDescriptor},
    serialize::serialize_module,
};

const TEXT: TypeRef = TypeRef::Concrete(TypeId::TEXT);

fn machine(verified: bool, live_root: bool) -> Interpreter {
    fixture(verified, live_root, |_, _| {})
}

fn fixture(
    verified: bool,
    live_root: bool,
    prepare: impl FnOnce(&mut VbcModule, &mut [I]),
) -> Interpreter {
    let mut m = VbcModule::new("trim_reader".into());
    let mut f = FunctionDescriptor::new(m.intern_string("consumer"));
    f.id = FunctionId(0);
    f.register_count = 11;
    f.has_source_body = true;
    f.return_type = TypeRef::Concrete(TypeId::BOOL);
    f.semantic_return = Some(f.return_type.clone());
    for (name, type_ref) in [
        (
            "parts",
            TypeRef::Instantiated {
                base: TypeId::LIST,
                args: vec![TEXT],
            },
        ),
        ("index", TypeRef::Concrete(TypeId::INT)),
        ("prefix", TEXT),
    ] {
        f.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref,
            ..Default::default()
        });
    }
    f.semantic_params = Some(f.params.iter().map(|p| Some(p.type_ref.clone())).collect());
    let empty = m.intern_string("");
    let k = m.add_constant(Constant::String(empty)).0;
    let mut code = [
        I::LoadK {
            dst: Reg(7),
            const_id: k,
        },
        I::GetE {
            dst: Reg(3),
            arr: Reg(0),
            idx: Reg(1),
        },
        I::TextExtended {
            sub_op: TextSubOpcode::Trim as u8,
            operands: vec![4, 3, 1],
        },
        I::Mov {
            dst: Reg(5),
            src: Reg(4),
        },
        I::TryBegin { handler_offset: 15 }, // 4 -> 19
        I::LoadI {
            dst: Reg(3),
            value: 1,
        },
        I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(8),
            a: Reg(1),
            b: Reg(3),
        },
        I::LoadK {
            dst: Reg(9),
            const_id: k,
        },
        I::CmpG {
            eq: true,
            protocol_id: 0,
            dst: Reg(6),
            a: Reg(7),
            b: Reg(9),
        },
        I::Not {
            dst: Reg(10),
            src: Reg(6),
        },
        I::DropTyped {
            src: Reg(9),
            type_ref: TEXT,
        },
        I::TextExtended {
            sub_op: TextSubOpcode::HasPrefix as u8,
            operands: vec![6, 5, 2],
        },
        I::JmpNot {
            cond: Reg(6),
            offset: 3,
        }, // 12 -> 15
        I::CloneTyped {
            dst: Reg(9),
            src: Reg(5),
            type_ref: TEXT,
        },
        I::DropTyped {
            src: Reg(9),
            type_ref: TEXT,
        },
        I::DropTyped {
            src: Reg(5),
            type_ref: TEXT,
        },
        I::TryEnd,
        // A stale producer word may never be substituted if used after Drop.
        I::Mov {
            dst: Reg(3),
            src: if live_root { Reg(4) } else { Reg(8) },
        },
        I::Ret { value: Reg(6) },
        I::DropTyped {
            src: Reg(5),
            type_ref: TEXT,
        },
        I::RethrowException,
    ];
    prepare(&mut m, &mut code);
    f.bytecode_length = encode_instructions_with_fixup(&code, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    m.header.constant_pool_count = m.constants.len() as u32;
    let mut vm = if verified {
        let mut image = InterpreterImage::decode(&serialize_module(&m).unwrap()).unwrap();
        image.prepare_dispatch();
        image.instantiate(InterpreterConfig::default()).unwrap()
    } else {
        Interpreter::try_new(m.into()).unwrap()
    };
    vm.state.config.count_instructions = true;
    vm.run_global_ctors().unwrap();
    vm
}

fn parts(vm: &mut Interpreter, bytes: &[u8]) -> (Value, Value) {
    let obj = vm.state.heap.alloc_text(bytes).unwrap();
    let list = split_checked(
        &mut vm.state,
        Value::from_ptr(obj.as_ptr()),
        Value::from_small_string("/").unwrap(),
    )
    .unwrap();
    (list, vm.state.list_elements(list).unwrap()[0])
}

#[test]
fn trim_consumes_the_selected_path_only_and_preserves_the_split_owner() {
    for (input, prefix, live_root, eligible) in [
        (b"   abc\0defgh  /next part".as_slice(), "z", false, true),
        (b"abcdefgh/next part", "z", false, true),
        (b"abcdefgh/next part", "ab", false, false),
        (b" ab\0 /tail", "ab", false, false),
        (b" \xff /tail", "z", false, true),
        (b"abcdefgh/next part", "z", true, false),
        (b"   abc   /next part", "z", false, false),
    ] {
        let run = |verified| {
            let mut vm = machine(verified, live_root);
            let (list, first) = parts(&mut vm, input);
            let before = vm.state.heap.stats().clone();
            let objects = vm.state.heap.object_count();
            let mut result = false;
            for _ in 0..2 {
                result = vm
                    .execute_function_with_args(
                        FunctionId(0),
                        &[
                            list,
                            Value::from_i64(0),
                            Value::from_small_string(prefix).unwrap(),
                        ],
                    )
                    .unwrap()
                    .as_bool();
                assert_eq!(result, prefix == "ab");
                assert_eq!(vm.state.heap.object_count(), objects);
                assert_eq!(
                    vm.state.list_elements(list).unwrap()[0].to_bits(),
                    first.to_bits()
                );
                assert_eq!(
                    BorrowedBytes::from_text(&vm.state, first).unwrap().bytes(),
                    input.split(|&b| b == b'/').next().unwrap()
                );
            }
            let after = vm.state.heap.stats();
            assert_eq!(
                after.elided_allocs - before.elided_allocs,
                if verified && eligible { 2 } else { 0 }
            );
            (
                result,
                vm.state.global_instruction_count,
                vm.state.stats.instructions,
                after.total_allocs - before.total_allocs,
                after.total_frees - before.total_frees,
                after.total_bytes - before.total_bytes,
                after.peak_bytes,
            )
        };
        assert_eq!(run(true), run(false));
    }
}

#[test]
fn trim_retires_the_binding_and_literal_before_the_next_observable_step() {
    let run = |verified| {
        let mut vm = machine(verified, false);
        let (list, _) = parts(&mut vm, b"abcdefgh/item two");
        // The false edge skips two instructions. Stop immediately before TryEnd.
        vm.state.config.max_instructions = 14;
        let err = vm
            .execute_function_with_args(
                FunctionId(0),
                &[
                    list,
                    Value::from_i64(0),
                    Value::from_small_string("z").unwrap(),
                ],
            )
            .unwrap_err();
        assert!(vm.state.get_reg(Reg(5)).is_unit());
        assert!(vm.state.get_reg(Reg(9)).is_unit());
        assert_eq!(vm.state.heap.stats().elided_allocs, u64::from(verified));
        (
            format!("{err:?}"),
            vm.state.pc(),
            vm.state.global_instruction_count,
            vm.state.registers.get_generation_epoch(5),
            vm.state.registers.get_generation_epoch(9),
            vm.state.exception_handlers.len(),
        )
    };
    assert_eq!(run(true), run(false));
}

#[test]
fn trim_on_interruption_exposes_the_actual_owner_and_precise_wire_state() {
    for (limit, no_drop) in [(4, false), (10, false), (13, false), (0, true)] {
        let run = |verified| {
            let mut vm = machine(verified, false);
            let (list, first) = parts(&mut vm, b"  intact source   /another");
            vm.state.config.max_instructions = limit;
            if no_drop {
                vm.state.config.typed_copy_limits.max_work = 0;
            }
            let before = vm.state.heap.object_count();
            let err = vm
                .execute_function_with_args(
                    FunctionId(0),
                    &[
                        list,
                        Value::from_i64(0),
                        Value::from_small_string("z").unwrap(),
                    ],
                )
                .unwrap_err();
            assert_eq!(vm.state.heap.stats().elided_allocs, 0);
            assert_eq!(vm.state.heap.object_count(), before + 1);
            let original = vm.state.get_reg(Reg(4));
            assert_eq!(vm.state.get_reg(Reg(5)).to_bits(), original.to_bits());
            assert_ne!(first.to_bits(), original.to_bits());
            assert_eq!(
                BorrowedBytes::from_text(&vm.state, original)
                    .unwrap()
                    .bytes(),
                b"intact source"
            );
            (
                format!("{err:?}"),
                vm.state.pc(),
                vm.state.global_instruction_count,
                vm.state.registers.get_generation_epoch(5),
            )
        };
        assert_eq!(run(true), run(false));
    }
}

#[test]
fn trim_keeps_actual_comparison_words_across_not_and_drop() {
    use crate::{bytecode::decode_instruction, interpreter::dispatch_table::dispatch_loop_table};

    // The public entry consumes the diagnostic on exit. Inspect the charged
    // table boundary directly, while the faulted frame is still live.
    for (alias, borrowed) in [(false, false), (true, false), (false, true)] {
        let run = |verified| {
            let mut vm = fixture(verified, false, |_, code| {
                if alias {
                    let I::CmpG { b, .. } = &mut code[8] else {
                        unreachable!()
                    };
                    *b = Reg(5);
                }
            });
            let (list, _) = parts(&mut vm, b"abcdefgh/item two");
            let state = &mut vm.state;
            let width = state
                .module
                .get_function(FunctionId(0))
                .unwrap()
                .register_count;
            state
                .call_stack
                .push_frame(FunctionId(0), width, 0, Reg(0))
                .unwrap();
            state.registers.push_frame(width);
            state.set_reg(Reg(0), list);
            state.set_reg(Reg(1), Value::from_i64(0));
            state.set_reg(Reg(2), Value::from_small_string("z").unwrap());
            if borrowed {
                let generation = state.registers.get_generation(5);
                state.set_reg(Reg(10), Value::cbgr_regref(5, generation, false));
            }
            state.config.max_instructions = 14;
            let err = dispatch_loop_table(state).unwrap_err();
            let (dst, left, right, pc) = state.last_generic_eq.expect("EqG diagnostic");
            let mut after_not = 0;
            for _ in 0..10 {
                decode_instruction(&state.module.bytecode, &mut after_not).unwrap();
            }
            assert_eq!((dst, pc as usize), (Reg(10), after_not));
            assert_eq!(state.get_reg(Reg(10)).try_as_bool(), Some(alias));
            assert_eq!(left.to_bits(), state.get_reg(Reg(7)).to_bits());
            assert!(state.get_reg(Reg(5)).is_unit() && state.get_reg(Reg(9)).is_unit());
            if alias {
                // Only compare the retired bits. Never dereference a dead owner.
                assert_eq!(right.to_bits(), state.get_reg(Reg(4)).to_bits());
                assert!(right.is_regular_ptr() && !state.heap.contains(right.as_ptr()));
            } else {
                assert_eq!(right.to_bits(), left.to_bits());
            }
            assert_eq!(
                state.heap.stats().elided_allocs,
                u64::from(verified && !alias && !borrowed)
            );
            let handler = state.exception_handlers.peek().expect("ordinary TryBegin");
            (format!("{err:?}"), state.pc(), handler.handler_pc, dst, pc)
        };
        assert_eq!(run(true), run(false));
    }
}

#[test]
fn trim_replays_a_cold_heap_literal_and_uses_the_verified_warm_owner() {
    let run = |verified| {
        let mut vm = fixture(verified, false, |module, code| {
            let name = module.intern_string("long prefix");
            let id = module.add_constant(Constant::String(name));
            code[7] = I::LoadK {
                dst: Reg(9),
                const_id: id.0,
            };
            code[8] = I::Mov {
                dst: Reg(7),
                src: Reg(9),
            };
            code[9] = I::TextExtended {
                sub_op: TextSubOpcode::HasSuffix as u8,
                operands: vec![10, 5, 9],
            };
            code[11] = I::TextExtended {
                sub_op: TextSubOpcode::HasPrefix as u8,
                operands: vec![6, 5, 7],
            };
        });
        let (list, _) = parts(&mut vm, b"abcdefgh/item two");
        let before = vm.state.heap.object_count();
        assert!(vm.state.literal_cache.get(1).copied().flatten().is_none());
        let mut previous = None;
        for warm in [false, true] {
            let result = vm
                .execute_function_with_args(
                    FunctionId(0),
                    &[
                        list,
                        Value::from_i64(0),
                        Value::from_small_string("z").unwrap(),
                    ],
                )
                .unwrap();
            assert_eq!(result.try_as_bool(), Some(false));
            let literal = vm.state.literal_cache[1].unwrap();
            assert_eq!(
                BorrowedBytes::from_text(&vm.state, literal)
                    .unwrap()
                    .bytes(),
                b"long prefix"
            );
            assert_eq!(
                *previous.get_or_insert(literal.to_bits()),
                literal.to_bits()
            );
            assert_eq!(vm.state.heap.object_count(), before + 1);
            assert_eq!(
                vm.state.heap.stats().elided_allocs,
                u64::from(verified && warm)
            );
        }
        let stats = vm.state.heap.stats();
        (
            vm.state.global_instruction_count,
            stats.total_allocs,
            stats.total_frees,
            stats.total_bytes,
        )
    };
    assert_eq!(run(true), run(false));
}

#[test]
fn trim_a_literal_receipt_does_not_follow_a_register_overwrite() {
    let mut vm = fixture(true, false, |module, code| {
        let name = module.intern_string("long prefix");
        let id = module.add_constant(Constant::String(name));
        code[7] = I::LoadK {
            dst: Reg(9),
            const_id: id.0,
        };
        code[8] = I::TextExtended {
            sub_op: TextSubOpcode::HasPrefix as u8,
            operands: vec![10, 5, 9],
        };
        // Same bytes and register as the previously validated literal.
        // This owner is independently allocated and must actually die.
        code[9] = I::Mov {
            dst: Reg(9),
            src: Reg(2),
        };
        code[11] = I::Mov {
            dst: Reg(6),
            src: Reg(10),
        };
    });
    let (list, _) = parts(&mut vm, b"abcdefgh/item two");
    let before = vm.state.heap.object_count();
    for _ in 0..2 {
        let owner = vm.alloc_string("long prefix").unwrap();
        let result = vm
            .execute_function_with_args(FunctionId(0), &[list, Value::from_i64(0), owner])
            .unwrap();
        assert_eq!(result.try_as_bool(), Some(false));
        let literal = vm.state.literal_cache[1].unwrap();
        assert_ne!(owner.to_bits(), literal.to_bits());
        assert!(!vm.state.heap.contains(owner.as_ptr()));
        assert!(vm.state.heap.contains(literal.as_ptr()));
        assert_eq!(vm.state.heap.object_count(), before + 1);
        assert_eq!(vm.state.heap.stats().elided_allocs, 0);
    }
}

#[test]
fn trim_throw_reaches_the_same_handler_before_or_after_commit() {
    for (prefix, after_drop) in [("ab", false), ("z", true)] {
        let run = |verified| {
            let mut vm = fixture(verified, false, |_, code| {
                // The selected branch throws either while the result is
                // live or at the first instruction following its drop.
                code[13] = I::Throw { error: Reg(6) };
                code[16] = I::Throw { error: Reg(6) };
            });
            let (list, first) = parts(&mut vm, b"abcdefgh/item two");
            let before = vm.state.heap.object_count();
            let err = vm
                .execute_function_with_args(
                    FunctionId(0),
                    &[
                        list,
                        Value::from_i64(0),
                        Value::from_small_string(prefix).unwrap(),
                    ],
                )
                .unwrap_err();
            let message = format!("{err:?}");
            assert!(message.contains("unhandled exception"), "{message}");
            assert!(vm.state.exception_handlers.is_empty());
            assert_eq!(vm.state.heap.object_count(), before);
            assert_eq!(
                vm.state.list_elements(list).unwrap()[0].to_bits(),
                first.to_bits()
            );
            assert_eq!(
                vm.state.heap.stats().elided_allocs,
                u64::from(verified && after_drop)
            );
            (
                message,
                vm.state.pc(),
                vm.state.global_instruction_count,
                vm.state.heap.stats().total_frees,
            )
        };
        assert_eq!(run(true), run(false));
    }
}

fn resume_fixture(verified: bool, formatting: bool) -> (Interpreter, Value) {
    let vm = fixture(verified, false, |_, code| {
        if formatting {
            code[5] = I::LoadI { dst: Reg(3), value: 1_000_000 };
            code[13] = I::TextExtended {
                sub_op: TextSubOpcode::IntToText as u8,
                operands: vec![9, 3],
            };
        }
    });
    resume_frame(vm)
}

fn resume_frame(mut vm: Interpreter) -> (Interpreter, Value) {
    let (list, first) = parts(&mut vm, b"  abcdefgh  /next part");
    let state = &mut vm.state;
    let width = state.module.get_function(FunctionId(0)).unwrap().register_count;
    state.call_stack.push_frame(FunctionId(0), width, 0, Reg(0)).unwrap();
    state.registers.push_frame(width);
    state.set_reg(Reg(0), list);
    state.set_reg(Reg(1), Value::from_i64(0));
    state.set_reg(Reg(2), Value::from_small_string("ab").unwrap());
    (vm, first)
}

fn wire_pc(vm: &Interpreter, index: usize) -> u32 {
    let mut pc = 0;
    for _ in 0..index {
        crate::bytecode::decode_instruction(&vm.state.module.bytecode, &mut pc).unwrap();
    }
    pc as u32
}

#[test]
fn trim_resumes_before_the_charged_clone_or_numeric_conversion() {
    use crate::interpreter::dispatch_table::dispatch_loop_table;

    for formatting in [false, true] {
        for limit in [12, 13, 14] {
            let run = |verified| {
                let (mut vm, first) = resume_fixture(verified, formatting);
                let expected_pc = wire_pc(&vm, limit as usize);
                let state = &mut vm.state;
                let before = state.heap.object_count();
                state.config.max_instructions = limit;
                let error = dispatch_loop_table(state).unwrap_err();
                assert_eq!(state.pc(), expected_pc);
                let word = state.get_reg(Reg(5));
                assert_ne!(word.to_bits(), first.to_bits());
                assert_eq!(state.get_reg(Reg(4)).to_bits(), word.to_bits());
                assert_eq!(BorrowedBytes::from_text(state, word).unwrap().bytes(), b"abcdefgh");
                let next = state.get_reg(Reg(9));
                if limit == 14 {
                    let expected = if formatting { &b"1000000"[..] } else { &b"abcdefgh"[..] };
                    assert_ne!(word.to_bits(), next.to_bits());
                    assert_eq!(BorrowedBytes::from_text(state, next).unwrap().bytes(), expected);
                } else {
                    assert!(next.is_unit());
                }
                assert_eq!(state.heap.object_count(), before + 1 + usize::from(limit == 14));
                assert_eq!(state.heap.stats().elided_allocs, 0);
                (
                    format!("{error:?}"),
                    state.global_instruction_count,
                    state.stats.instructions,
                    state.stats.allocations,
                    state.exception_handlers.len(),
                    state.registers.get_generation_epoch(5),
                    state.registers.get_generation_epoch(9),
                    state.call_stack.current().unwrap().operand_end,
                )
            };
            assert_eq!(run(true), run(false));
        }
    }
}

fn enter_trim(vm: &mut Interpreter) {
    use crate::interpreter::dispatch_table::dispatch_loop_table;

    vm.state.config.max_instructions = 2;
    dispatch_loop_table(&mut vm.state).unwrap_err();
    // Fuel stops just after charging the next step, before reading its opcode.
    assert_eq!(vm.state.global_instruction_count, 3);
    assert_eq!(vm.state.pc(), wire_pc(vm, 2));
    // The failed table call left its dispatch scope. Open the ordinary
    // top-level scope before invoking the charged Trim handler directly.
    let state = &mut vm.state;
    assert!(!state.transient.enter(0, &state.module));
    super::Locals::begin_dispatch(state);
    state.config.max_instructions = 13;
    state.set_pc(state.pc() + 1);
    state.record_instruction();
}

#[test]
fn trim_really_commits_the_prefix_and_requires_source_read_access() {
    for formatting in [false, true] {
        let (mut vm, first) = resume_fixture(true, formatting);
        enter_trim(&mut vm);
        let pc = vm.state.pc();
        let mut header = vm.state.heap.get_live_header(first.as_ptr::<u8>().addr()).unwrap();
        // SAFETY: the split owner is live and the machine is stopped before Trim.
        let saved = unsafe { header.as_ref().capabilities };
        // SAFETY: no reader or guest execution during this exclusive mutation.
        unsafe { header.as_mut().set_capabilities(crate::value::Capabilities::WRITE) };
        assert!(!super::Locals::execute_trim(&mut vm.state).unwrap());
        assert_eq!(vm.state.pc(), pc);
        // SAFETY: the refused attempt left the same live object in the list.
        unsafe { header.as_mut().set_capabilities(saved) };
        vm.state.config.max_instructions = 12;
        assert!(!super::Locals::execute_trim(&mut vm.state).unwrap());
        assert_eq!(vm.state.pc(), pc);
        vm.state.config.max_instructions = 13;
        assert!(super::Locals::execute_trim(&mut vm.state).unwrap());
        assert_eq!(vm.state.pc(), wire_pc(&vm, 13));
        assert_eq!(vm.state.global_instruction_count, 13);
        assert_eq!(vm.state.exception_handlers.len(), 1);
        assert_eq!(vm.state.get_reg(Reg(5)).to_bits(), vm.state.get_reg(Reg(4)).to_bits());
        assert_ne!(vm.state.get_reg(Reg(5)).to_bits(), first.to_bits());
    }
}

#[test]
fn trim_allocation_failure_belongs_to_the_producer_before_the_inner_handler() {
    use crate::interpreter::{InterpreterError, heap::MAX_ALLOCATION_SIZE};

    let (mut vm, first) = resume_fixture(true, false);
    enter_trim(&mut vm);
    let after_trim = wire_pc(&vm, 3);
    let state = &mut vm.state;
    let before = (state.heap.object_count(), state.stats.allocations, state.stats.instructions);
    let generation = state.registers.get_generation_epoch(9);
    let pending = super::prepare(state).expect("accepted prefix with a live owner");
    let err = pending.commit(state, |state, receiver, range| {
        assert_eq!(receiver.to_bits(), first.to_bits());
        assert_eq!(range, 2..10);
        assert_eq!(state.call_stack.current().unwrap().operand_end, after_trim);
        // Force the allocator's size refusal without allocating a large input.
        state.heap.alloc(TypeId::TEXT, MAX_ALLOCATION_SIZE + 1)?;
        unreachable!("oversized allocations must fail")
    }).unwrap_err();
    assert!(matches!(err, InterpreterError::OutOfMemory { .. }));
    assert_eq!(state.pc(), after_trim);
    assert_eq!(state.call_stack.current().unwrap().operand_end, u32::MAX);
    assert_eq!(state.global_instruction_count, 3);
    assert_eq!(state.get_reg(Reg(3)).to_bits(), first.to_bits());
    assert_eq!(state.registers.get_generation_epoch(9), generation);
    assert_eq!((state.heap.object_count(), state.stats.allocations, state.stats.instructions), before);
    assert!(state.exception_handlers.is_empty());
    assert!(state.last_generic_eq.is_none());
}

#[test]
fn trim_publishes_from_the_original_slot_even_when_a_result_overwrites_it() {
    for source in [4u8, 5] {
        let vm = fixture(true, false, |_, code| {
            code[1] = I::GetE { dst: Reg(u16::from(source)), arr: Reg(0), idx: Reg(1) };
            code[2] = I::TextExtended {
                sub_op: TextSubOpcode::Trim as u8,
                operands: vec![4, source, 1],
            };
        });
        let (mut vm, first) = resume_frame(vm);
        enter_trim(&mut vm);
        let s = &mut vm.state;
        let slot = u32::from(source);
        let generation = s.registers.get_generation_epoch(slot);
        for issued in [generation.0, generation.0 + 1] {
            // A live or stale reference in a later overwritten register
            // prevents committing any write to its target.
            s.set_reg(Reg(10), Value::cbgr_regref(slot, issued, false));
            assert!(!super::Locals::execute_trim(s).unwrap());
            assert_eq!(s.get_reg(Reg(u16::from(source))).to_bits(), first.to_bits());
            assert!(s.exception_handlers.is_empty());
        }
        s.set_reg(Reg(10), Value::unit());
        assert!(super::Locals::execute_trim(s).unwrap());
        assert_eq!(s.registers.get_generation_epoch(slot), generation);
        let result = s.get_reg(Reg(5));
        assert_eq!(s.get_reg(Reg(4)).to_bits(), result.to_bits());
        assert_ne!(result.to_bits(), first.to_bits());
        assert_eq!(BorrowedBytes::from_text(s, result).unwrap().bytes(), b"abcdefgh");
        assert_eq!(BorrowedBytes::from_text(s, first).unwrap().bytes(), b"  abcdefgh  ");
    }
}

#[test]
fn trim_stops_before_slot_or_heap_epoch_rollover() {
    use verum_common::cbgr::GEN_MAX;

    for (spare, heap_rolls) in [(0, false), (1, true), (1, false)] {
        let mut vm = machine(true, false);
        // One generation on frame entry and one more for the literal drop.
        vm.state.registers.seed_observer_generation(9, GEN_MAX - spare - 1);
        let (mut vm, first) = resume_frame(vm);
        enter_trim(&mut vm);
        let s = &mut vm.state;
        if heap_rolls {
            s.heap.seed_before_epoch_rollover();
        }
        let generation = s.registers.get_generation_epoch(9);
        assert_eq!(generation.0, GEN_MAX - spare);
        let epoch = s.heap.epoch();
        let allocations = s.heap.stats().total_allocs;
        let committed = spare == 1 && !heap_rolls;
        assert_eq!(super::Locals::execute_trim(s).unwrap(), committed);
        assert_eq!(s.heap.epoch(), epoch);
        assert_eq!(s.heap.stats().total_allocs, allocations + u64::from(committed));
        assert_eq!(s.registers.get_generation_epoch(9), (generation.0 + u32::from(committed), generation.1));
        if !committed {
            assert_eq!(s.get_reg(Reg(3)).to_bits(), first.to_bits());
            assert!(s.exception_handlers.is_empty());
        }
    }
}

#[test]
fn trim_does_not_cross_the_last_live_poll_before_a_consumer() {
    use crate::interpreter::dispatch_table::{dispatch_loop_table, live_jit_poll_window};
    use std::{sync::{Arc, atomic::AtomicBool}, time::{Duration, Instant}};

    let (mut vm, _) = resume_fixture(true, true);
    enter_trim(&mut vm);
    let resume = wire_pc(&vm, 13);
    let s = &mut vm.state;
    s.config.max_instructions = 0;
    s.dispatch_deadline = Some(Instant::now() + Duration::from_secs(60));
    let poll = s.global_instruction_count + live_jit_poll_window(s).unwrap();
    // Ten steps follow the already charged Trim. Even an unexpired
    // deadline cannot be sampled early across an actual allocation.
    s.global_instruction_count = poll - 10;
    assert!(!super::Locals::execute_trim(s).unwrap());
    s.dispatch_deadline = None;
    s.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
    assert!(!super::Locals::execute_trim(s).unwrap());
    s.global_instruction_count -= 1;
    assert!(super::Locals::execute_trim(s).unwrap());
    assert_eq!((s.pc(), s.global_instruction_count), (resume, poll - 1));
    s.transient.leave(false);
    assert!(matches!(
        dispatch_loop_table(s),
        Err(crate::interpreter::InterpreterError::InstructionLimitExceeded { count, limit: 0 })
            if count == poll
    ));
    assert_eq!(s.pc(), resume);
    assert!(s.get_reg(Reg(9)).is_unit());
}

#[test]
fn trim_keeps_ordinary_dispatch_for_an_unrelated_clone() {
    let vm = fixture(true, false, |_, code| {
        code[13] = I::CloneTyped { dst: Reg(9), src: Reg(2), type_ref: TEXT };
    });
    let (mut vm, _) = resume_frame(vm);
    enter_trim(&mut vm);
    let before = vm.state.heap.stats().total_allocs;
    assert!(!super::Locals::execute_trim(&mut vm.state).unwrap());
    assert_eq!(vm.state.heap.stats().total_allocs, before);
    assert_eq!(vm.state.global_instruction_count, 3);
}

#[test]
fn checked_equal_and_extent_preserve_the_source_and_end_the_loan_at_drop() {
    use crate::instruction::CompareOp;
    for (input, equal, eight) in [
        (b"abc\0defg/tail".as_slice(), true, true),
        (b"  abc\0defg  /tail", false, true),
        (b"longer input/tail", true, false),
        (b"a\0b/tail", true, false),
        (b" \xff /tail", false, false),
    ] {
        for (query, reverse) in [
            (TextSubOpcode::Eq, false),
            (TextSubOpcode::Eq, true),
            (TextSubOpcode::ByteLen, false),
        ] {
            for live_root in [false, true] {
                let run = |verified| {
                    let mut vm = fixture(verified, live_root, |_, ops| {
                        let length = query == TextSubOpcode::ByteLen;
                        ops[11] = I::TextExtended {
                            sub_op: query as u8,
                            operands: if length {
                                vec![8, 5]
                            } else if reverse {
                                vec![6, 2, 5]
                            } else {
                                vec![6, 5, 2]
                            },
                        };
                        ops[12] = I::DropTyped {
                            src: Reg(5),
                            type_ref: TEXT,
                        };
                        ops[13] = I::LoadI {
                            dst: Reg(10),
                            value: 8,
                        };
                        ops[14] = if length {
                            I::CmpI {
                                op: CompareOp::Eq,
                                dst: Reg(6),
                                a: Reg(8),
                                b: Reg(10),
                            }
                        } else {
                            I::Nop
                        };
                        ops[15] = I::Nop;
                    });
                    let (list, first) = parts(&mut vm, input);
                    let count = vm.state.heap.object_count();
                    let before = vm.state.heap.stats().clone();
                    // The padded input is the only one whose trimmed length
                    // first requires a new exact-size page. The allocator must
                    // issue that cold slot normally. Check both warm calls too.
                    let cold_page = input == b"  abc\0defg  /tail";
                    for trial in 0..3 {
                        let elided = vm.state.heap.stats().elided_allocs;
                        let result = vm
                            .execute_function_with_args(
                                FunctionId(0),
                                &[list, Value::from_i64(0), first],
                            )
                            .unwrap();
                        assert_eq!(
                            result.as_bool(),
                            if query == TextSubOpcode::Eq {
                                equal
                            } else {
                                eight
                            }
                        );
                        assert_eq!(vm.state.heap.object_count(), count);
                        assert_eq!(
                            BorrowedBytes::from_text(&vm.state, first).unwrap().bytes(),
                            input.split(|&b| b == b'/').next().unwrap()
                        );
                        let expected = verified && !live_root && (trial > 0 || !cold_page);
                        assert_eq!(
                            vm.state.heap.stats().elided_allocs - elided,
                            u64::from(expected),
                            "input {input:?}, op {query:?}, reverse {reverse}, root {live_root}, verified {verified}, trial {trial}"
                        );
                    }
                    let after = vm.state.heap.stats();
                    (
                        vm.state.global_instruction_count,
                        vm.state.stats.instructions,
                        after.total_allocs - before.total_allocs,
                        after.total_frees - before.total_frees,
                        after.total_bytes - before.total_bytes,
                    )
                };
                assert_eq!(run(true), run(false));
            }
        }
    }
}

#[test]
fn short_binary_trim_preserves_exact_length_and_distinct_spellings() {
    for (input, peer, len) in [
        (b" a\0b /tail".as_slice(), "a", 3),
        (b" \xff /tail", "\u{fffd}", 1),
    ] {
        let run = |verified| {
            let mut vm = fixture(verified, false, |_, ops| {
                ops[11] = I::TextExtended {
                    sub_op: TextSubOpcode::ByteLen as u8,
                    operands: vec![8, 5],
                };
                ops[12] = I::TextExtended {
                    sub_op: TextSubOpcode::Eq as u8,
                    operands: vec![6, 5, 2],
                };
                ops[13] = I::Not { dst: Reg(6), src: Reg(6) };
                ops[14] = I::DropTyped { src: Reg(5), type_ref: TEXT };
                ops[15] = I::Nop;
            });
            let (list, first) = parts(&mut vm, input);
            let peer = Value::from_small_string(peer).unwrap();
            // Stop just after Drop, before any further register writes.
            vm.state.config.max_instructions = 15;
            let err = vm
                .execute_function_with_args(FunctionId(0), &[list, Value::from_i64(0), peer])
                .unwrap_err();
            assert_eq!(vm.state.get_reg(Reg(8)).try_as_i64(), Some(len));
            assert_eq!(vm.state.get_reg(Reg(6)).try_as_bool(), Some(true));
            assert!(vm.state.get_reg(Reg(5)).is_unit());
            assert_eq!(vm.state.heap.stats().elided_allocs, u64::from(verified));
            assert_eq!(vm.state.list_elements(list).unwrap()[0].to_bits(), first.to_bits());
            (format!("{err:?}"), vm.state.pc(), vm.state.global_instruction_count)
        };
        assert_eq!(run(true), run(false));
    }
}

#[test]
fn trim_equality_between_two_aliases_replays_without_a_partial_commit() {
    // r4 is the producer, r5 its Mov alias. No operand supplies an
    // independent reader. Exercise both orders and an identical slot.
    for [left, right] in [[4, 5], [5, 4], [5, 5]] {
        let run = |verified| {
            let mut vm = fixture(verified, false, |_, code| {
                code[11] = I::TextExtended {
                    sub_op: TextSubOpcode::Eq as u8,
                    operands: vec![6, left, right],
                };
                code[12] = I::DropTyped {
                    src: Reg(5),
                    type_ref: TEXT,
                };
                code[13..16].fill(I::Nop);
            });
            let (list, first) = parts(&mut vm, b"  abc\0defg  /tail");
            let before = vm.state.heap.stats().clone();
            let objects = vm.state.heap.object_count();
            for _ in 0..2 {
                let answer = vm
                    .execute_function_with_args(
                        FunctionId(0),
                        &[
                            list,
                            Value::from_i64(0),
                            Value::from_small_string("x").unwrap(),
                        ],
                    )
                    .unwrap();
                assert!(answer.as_bool());
                assert_eq!(vm.state.heap.object_count(), objects);
                assert_eq!(
                    vm.state.list_elements(list).unwrap()[0].to_bits(),
                    first.to_bits()
                );
                assert_eq!(
                    BorrowedBytes::from_text(&vm.state, first).unwrap().bytes(),
                    b"  abc\0defg  "
                );
            }
            let after = vm.state.heap.stats();
            assert_eq!(after.elided_allocs, before.elided_allocs);
            assert_eq!(after.total_allocs - before.total_allocs, 2);
            assert_eq!(after.total_frees - before.total_frees, 2);
            (
                vm.state.global_instruction_count,
                vm.state.stats.instructions,
                after.total_bytes - before.total_bytes,
                after.peak_bytes,
            )
        };
        assert_eq!(run(true), run(false), "Eq r{left}, r{right}");
    }
}

#[test]
fn bounded_trim_capture_checks_borrows_beyond_the_retained_window() {
    use super::Groups;
    for (later, eligible) in [(Reg(0), true), (Reg(4), false)] {
        let mut m = VbcModule::new("bounded_reader".into());
        let mut f = FunctionDescriptor::new(m.intern_string("read"));
        f.id = FunctionId(0);
        f.register_count = 7;
        let mut code = verum_common::List::new();
        code.push(I::TextExtended {
            sub_op: TextSubOpcode::Trim as u8,
            operands: vec![4, 0, 1],
        });
        code.push(I::TextExtended {
            sub_op: TextSubOpcode::ByteLen as u8,
            operands: vec![5, 4],
        });
        code.push(I::DropTyped {
            src: Reg(4),
            type_ref: TEXT,
        });
        for _ in 0..160 {
            code.push(I::Nop);
        }
        code.push(I::Ref {
            dst: Reg(6),
            src: later,
        });
        code.push(I::Ret { value: Reg(5) });
        f.bytecode_length = encode_instructions_with_fixup(code.as_slice(), &mut m.bytecode) as u32;
        let id = m.add_function(f);
        let mut cache = Groups::default();
        assert_eq!(lookup(&mut cache, &m, id, 1).is_some(), eligible);
        // A byte inside the envelope is never an alternate entry.
        assert!(lookup(&mut cache, &m, id, 2).is_none());
    }
}

fn lookup<'a>(
    cache: &'a mut super::Groups,
    m: &VbcModule,
    id: FunctionId,
    pc: u32,
) -> Option<&'a super::Program> {
    let slot = cache.ensure(m, id, pc)?;
    cache.selected(slot, pc)
}

fn paired_trims(second: u8, borrowed: Option<Reg>) -> Interpreter {
    fixture(true, false, |_, code| {
        if let Some(src) = borrowed {
            // Keep the borrow beyond both reads. A barrier inside either
            // prefix would reject that site independently of slot identity.
            code[17] = I::Ref { dst: Reg(10), src };
        }
        code[11] = I::TextExtended {
            sub_op: TextSubOpcode::ByteLen as u8,
            operands: vec![8, 5],
        };
        code[12] = I::DropTyped {
            src: Reg(5),
            type_ref: TEXT,
        };
        code[13] = I::TryEnd;
        code[14] = I::TextExtended {
            sub_op: TextSubOpcode::Trim as u8,
            operands: vec![second, 2, 1],
        };
        code[15] = I::TextExtended {
            sub_op: TextSubOpcode::ByteLen as u8,
            operands: vec![9, second],
        };
        code[16] = I::DropTyped {
            src: Reg(u16::from(second)),
            type_ref: TEXT,
        };
    })
}

fn trim_operands(module: &VbcModule) -> [u32; 2] {
    let f = module.get_function(FunctionId(0)).unwrap();
    let start = f.bytecode_offset as usize;
    let wire = &module.bytecode[start..start + f.bytecode_length as usize];
    let mut pc = 0;
    let mut found = verum_common::List::new();
    while pc < wire.len() {
        let operand = pc as u32 + 1;
        if matches!(crate::bytecode::decode_instruction(wire, &mut pc).unwrap(),
            I::TextExtended { sub_op, .. } if sub_op == TextSubOpcode::Trim as u8)
        {
            found.push(operand);
        }
    }
    found.as_slice().try_into().unwrap()
}

#[test]
fn one_decode_links_both_trim_entries_and_keeps_their_exact_operands() {
    let mut vm = paired_trims(7, None);
    let id = FunctionId(0);
    let [first, second] = trim_operands(&vm.state.module);
    let mut cache = super::Groups::default();
    let p = lookup(&mut cache, &vm.state.module, id, second).unwrap();
    assert_eq!((p.dst, p.text), (Reg(7), Reg(2)));
    assert_eq!(p.steps.len(), 2);
    // The first entry is already in that same group before its first lookup.
    let (_, group) = cache.functions.selected(0).unwrap();
    let p = group.at(first).unwrap();
    assert_eq!((p.dst, p.text), (Reg(4), Reg(3)));
    assert_eq!(p.steps.len(), 10);
    assert!(lookup(&mut cache, &vm.state.module, id, first + 1).is_none());
    assert!(lookup(&mut cache, &vm.state.module, id, first).is_some());
    assert_eq!(cache.planned, 2);
    assert!(cache.functions.selected(1).is_none());
    let (list, input) = parts(&mut vm, b"  abcdefgh  /next");
    let objects = vm.state.heap.object_count();
    for _ in 0..3 {
        let result = vm
            .execute_function_with_args(id, &[list, Value::from_i64(0), input])
            .unwrap();
        assert!(result.as_bool());
        assert_eq!(vm.state.heap.object_count(), objects);
        assert_eq!(
            vm.state.list_elements(list).unwrap()[0].to_bits(),
            input.to_bits()
        );
        let stored = vm.state.transient.local_lists.trims.as_ref().unwrap();
        assert_eq!(stored.planned, 2);
        assert_eq!(stored.functions.selected(0).unwrap().1.len(), 2);
    }
}

#[test]
fn missed_trim_does_not_poison_its_sibling_and_a_late_entry_wins_the_last_slot() {
    let vm = paired_trims(7, Some(Reg(4)));
    let m = &vm.state.module;
    let id = FunctionId(0);
    let [first, second] = trim_operands(m);
    let mut cache = super::Groups::default();
    for _ in 0..2 {
        assert!(lookup(&mut cache, m, id, first).is_none());
        assert_eq!(lookup(&mut cache, m, id, second).unwrap().dst, Reg(7));
        assert_eq!(cache.planned, 1);
    }
    let vm = paired_trims(7, None);
    let m = &vm.state.module;
    let [first, second] = trim_operands(m);
    let mut cache = super::Groups::default();
    cache.planned = super::SITES - 1;
    assert_eq!(lookup(&mut cache, m, id, second).unwrap().dst, Reg(7));
    assert!(lookup(&mut cache, m, id, first).is_none());
    assert_eq!(cache.planned, super::SITES);
}

#[test]
fn changing_the_image_discards_both_positive_and_negative_trim_facts() {
    let mut vm = paired_trims(7, Some(Reg(4)));
    let next = paired_trims(10, Some(Reg(7)));
    let id = FunctionId(0);
    let [first, second] = trim_operands(&vm.state.module);
    assert_eq!(trim_operands(&next.state.module), [first, second]);
    let state = &mut vm.state;
    let cache = state
        .transient
        .local_lists
        .trims
        .get_or_insert_with(Default::default);
    assert!(lookup(cache, &state.module, id, first).is_none());
    assert_eq!(
        lookup(cache, &state.module, id, second).unwrap().dst,
        Reg(7)
    );
    state.module = next.state.module.clone();
    state.bind_image();
    assert!(state.transient.local_lists.trims.is_none());
    let cache = state
        .transient
        .local_lists
        .trims
        .get_or_insert_with(Default::default);
    assert_eq!(lookup(cache, &state.module, id, first).unwrap().dst, Reg(4));
    assert_eq!(
        lookup(cache, &state.module, id, second).unwrap().dst,
        Reg(10)
    );
}

#[test]
fn a_function_without_trim_never_creates_the_group_table() {
    let mut vm = fixture(true, false, |_, code| {
        code[2] = I::CloneTyped {
            dst: Reg(4),
            src: Reg(3),
            type_ref: TEXT,
        };
    });
    let (list, _) = parts(&mut vm, b"abcdefgh/next");
    assert!(vm.state.transient.local_lists.trims.is_none());
    let answer = vm
        .execute_function_with_args(
            FunctionId(0),
            &[
                list,
                Value::from_i64(0),
                Value::from_small_string("z").unwrap(),
            ],
        )
        .unwrap();
    assert!(!answer.as_bool());
    assert!(vm.state.transient.local_lists.trims.is_none());
}

fn window_body(padding: usize, skip_drop: bool) -> VbcModule {
    let mut m = VbcModule::new("window_limit".into());
    let mut code = verum_common::List::new();
    code.push(I::TextExtended {
        sub_op: TextSubOpcode::Trim as u8,
        operands: vec![4, 0, 1],
    });
    code.push(I::TextExtended {
        sub_op: TextSubOpcode::ByteLen as u8,
        operands: vec![5, 4],
    });
    for _ in 0..padding {
        code.push(I::LoadUnit { dst: Reg(6) });
    }
    if skip_drop {
        code.push(I::Jmp { offset: 2 });
    }
    code.push(I::DropTyped {
        src: Reg(4),
        type_ref: TEXT,
    });
    code.push(I::Ret { value: Reg(5) });
    let mut f = FunctionDescriptor::new(m.intern_string("consumer"));
    f.id = FunctionId(0);
    f.register_count = 7;
    f.bytecode_length = encode_instructions_with_fixup(code.as_slice(), &mut m.bytecode) as u32;
    m.add_function(f);
    m
}

#[test]
fn an_unreachable_or_out_of_window_drop_allocates_no_site_plan() {
    for m in [window_body(0, true), window_body(127, false)] {
        let mut cache = super::Groups::default();
        for _ in 0..2 {
            assert!(lookup(&mut cache, &m, FunctionId(0), 1).is_none());
            assert_eq!(cache.planned, 0);
        }
    }
}

#[test]
fn retained_trim_payload_is_bounded_across_the_entire_image() {
    use crate::interpreter::transient::trim::{LIMIT, SITES};
    use std::mem::size_of;
    assert_eq!((SITES, LIMIT), (32, 128));
    // These include padding. Allocator and table metadata are separate.
    assert!(size_of::<(super::Op, u16)>() <= 24);
    assert!(size_of::<(u32, super::Program)>() <= 32);
    let mut m = window_body(LIMIT - 2, false);
    let original = m.get_function(FunctionId(0)).unwrap().clone();
    let bytes = m.bytecode.clone();
    for index in 1..=SITES {
        let mut f = original.clone();
        f.id = FunctionId(index as u32);
        f.name = m.intern_string(&format!("consumer_{index}"));
        f.bytecode_offset = m.bytecode.len() as u32;
        m.bytecode.extend_from_slice(&bytes);
        m.add_function(f);
    }
    let mut cache = super::Groups::default();
    let mut retained = 0;
    for index in 0..SITES {
        let p = lookup(&mut cache, &m, FunctionId(index as u32), 1).unwrap();
        retained += p.steps.len();
        assert_eq!(p.steps.len(), LIMIT);
    }
    assert_eq!(cache.planned, SITES);
    assert_eq!(retained, SITES * LIMIT);
    assert!(lookup(&mut cache, &m, FunctionId(SITES as u32), 1).is_none());
    assert_eq!(
        lookup(&mut cache, &m, FunctionId(0), 1)
            .unwrap()
            .steps
            .len(),
        LIMIT
    );
}

#[test]
fn overlapping_trim_sites_keep_only_their_reachable_consumer() {
    let mut m = VbcModule::new("overlap".into());
    let mut code = verum_common::List::new();
    for _ in 0..=super::SITES {
        code.push(I::TextExtended {
            sub_op: TextSubOpcode::Trim as u8,
            operands: vec![4, 0, 1],
        });
        code.push(I::TextExtended {
            sub_op: TextSubOpcode::ByteLen as u8,
            operands: vec![5, 4],
        });
        code.push(I::DropTyped {
            src: Reg(4),
            type_ref: TEXT,
        });
    }
    code.push(I::Ret { value: Reg(5) });
    let mut f = FunctionDescriptor::new(m.intern_string("many"));
    f.id = FunctionId(0);
    f.register_count = 7;
    f.bytecode_length = encode_instructions_with_fixup(code.as_slice(), &mut m.bytecode) as u32;
    let id = m.add_function(f);
    let mut pc = 0;
    let mut entries = verum_common::List::new();
    while pc < m.bytecode.len() {
        let operand = pc as u32 + 1;
        if matches!(crate::bytecode::decode_instruction(&m.bytecode, &mut pc).unwrap(),
            I::TextExtended { sub_op, .. } if sub_op == TextSubOpcode::Trim as u8)
        {
            entries.push(operand);
        }
    }
    let mut cache = super::Groups::default();
    assert_eq!(entries.len(), super::SITES + 1);
    // Visit the final producer first, after exceeding the candidate budget.
    let last = entries[super::SITES];
    assert_eq!(lookup(&mut cache, &m, id, last).unwrap().steps.len(), 2);
    assert_eq!(cache.planned, super::SITES);
    let mut retained = 0;
    for (index, pc) in entries.into_iter().enumerate() {
        let p = lookup(&mut cache, &m, id, pc);
        assert_eq!(p.is_some(), index != super::SITES - 1);
        if let Some(p) = p {
            assert_eq!(p.steps.len(), 2);
            retained += p.steps.len();
        }
    }
    assert_eq!(retained, 64);
}

#[test]
fn trim_inline_commits_only_at_the_exact_clone_or_drop_budget() {
    for (input, expected) in [
        ("  ab /tail", "ab"),
        ("   ab4567   /tail", "ab4567"),
        ("    /tail", ""),
        (" aβ界\u{2003}/tail", "aβ界"),
    ] {
        for (prefix, taken) in [("", true), ("z", false)] {
            let mut vm = machine(true, false);
            let (list, first) = parts(&mut vm, input.as_bytes());
            let width = vm
                .state
                .module
                .get_function(FunctionId(0))
                .unwrap()
                .register_count;
            vm.state
                .call_stack
                .push_frame(FunctionId(0), width, 0, Reg(0))
                .unwrap();
            vm.state.registers.push_frame(width);
            vm.state.set_reg(Reg(0), list);
            vm.state.set_reg(Reg(1), Value::from_i64(0));
            vm.state
                .set_reg(Reg(2), Value::from_small_string(prefix).unwrap());
            enter_trim(&mut vm);
            let (cost, next) = if taken { (13, 13) } else { (14, 16) };
            let resume = wire_pc(&vm, next);
            let s = &mut vm.state;
            let before = (
                s.global_instruction_count,
                s.pc(),
                s.stats.instructions,
                s.stats.allocations,
            );
            let traffic = (
                s.heap.stats().total_allocs,
                s.heap.stats().total_frees,
                s.heap.stats().elided_allocs,
            );
            let generation = s.registers.get_generation(5);
            s.config.max_instructions = cost - 1;
            assert!(!super::Locals::execute_trim(s).unwrap());
            assert_eq!(
                (
                    s.global_instruction_count,
                    s.pc(),
                    s.stats.instructions,
                    s.stats.allocations
                ),
                before
            );
            assert_eq!(s.registers.get_generation(5), generation);
            assert_eq!(s.exception_handlers.len(), 0);
            s.config.max_instructions = cost;
            let pending = super::prepare(s).expect("selected prefix fits");
            assert!(
                pending
                    .commit(s, |_, _, _| panic!(
                        "inline trim cannot materialize a heap owner"
                    ))
                    .unwrap()
            );
            assert_eq!((s.global_instruction_count, s.pc()), (cost, resume));
            assert_eq!(s.stats.instructions, before.2 + cost - before.0);
            assert_eq!(s.stats.allocations, before.3);
            assert_eq!(s.exception_handlers.len(), 1);
            assert_eq!(
                (
                    s.heap.stats().total_allocs,
                    s.heap.stats().total_frees,
                    s.heap.stats().elided_allocs
                ),
                traffic
            );
            let word = Value::from_small_string(expected).unwrap();
            assert_eq!(s.get_reg(Reg(4)).to_bits(), word.to_bits());
            assert_eq!(
                s.get_reg(Reg(5)).to_bits(),
                if taken { word } else { Value::unit() }.to_bits()
            );
            assert_eq!(
                s.registers.get_generation(5),
                generation + u32::from(!taken)
            );
            assert_eq!(s.list_elements(list).unwrap()[0].to_bits(), first.to_bits());
        }
    }
}

#[test]
fn trim_refuses_short_binary_before_drop_budget_and_protects_register_aliases() {
    for input in [b" a\0b /tail".as_slice(), b" \xff /tail", b" ab /tail"] {
        let mut vm = machine(true, false);
        let (list, _) = parts(&mut vm, input);
        let width = vm
            .state
            .module
            .get_function(FunctionId(0))
            .unwrap()
            .register_count;
        vm.state
            .call_stack
            .push_frame(FunctionId(0), width, 0, Reg(0))
            .unwrap();
        vm.state.registers.push_frame(width);
        vm.state.set_reg(Reg(0), list);
        vm.state.set_reg(Reg(1), Value::from_i64(0));
        vm.state
            .set_reg(Reg(2), Value::from_small_string("ab").unwrap());
        enter_trim(&mut vm);
        let s = &mut vm.state;
        if input == b" ab /tail" {
            let loan = Value::cbgr_regref(5, s.registers.get_generation(5), false);
            s.set_reg(Reg(10), loan);
        }
        let before = (
            s.pc(),
            s.global_instruction_count,
            s.heap.object_count(),
            s.get_reg(Reg(3)).to_bits(),
        );
        assert!(!super::Locals::execute_trim(s).unwrap());
        assert_eq!(
            (
                s.pc(),
                s.global_instruction_count,
                s.heap.object_count(),
                s.get_reg(Reg(3)).to_bits()
            ),
            before
        );
        assert_eq!(s.exception_handlers.len(), 0);
        if input != b" ab /tail" {
            // The binary fields miss the prefix, so only instruction 14
            // retires their length-bearing result. A 13-step budget above
            // must leave the producer untouched.
            let before = s.heap.stats().clone();
            s.config.max_instructions = 14;
            assert!(super::Locals::execute_trim(s).unwrap());
            assert_eq!(s.global_instruction_count, 14);
            assert!(s.get_reg(Reg(5)).is_unit());
            assert_eq!(s.heap.stats().elided_allocs - before.elided_allocs, 1);
            assert_eq!(s.heap.stats().total_allocs - before.total_allocs, 1);
            assert_eq!(s.heap.stats().total_frees - before.total_frees, 1);
        }
    }
}

fn independent_gate(
    verified: bool,
    reverse: bool,
    format: bool,
    observe: bool,
) -> (Interpreter, Value) {
    let vm = fixture(verified, false, |_, code| {
        // The gate reads two pending writes, overwriting one of its inputs.
        // r3 still holds the original source in the physical frame.
        code[5] = I::Mov {
            dst: Reg(3),
            src: Reg(2),
        };
        code[6] = if observe {
            I::TextExtended {
                sub_op: TextSubOpcode::ByteLen as u8,
                operands: vec![8, 5],
            }
        } else {
            I::LoadI {
                dst: Reg(8),
                value: 8,
            }
        };
        code[8] = I::TextExtended {
            sub_op: TextSubOpcode::Eq as u8,
            operands: if reverse {
                vec![3, 9, 3]
            } else {
                vec![3, 3, 9]
            },
        };
        code[9] = I::Not {
            dst: Reg(6),
            src: Reg(3),
        };
        code[11] = I::Mov {
            dst: Reg(10),
            src: Reg(6),
        };
        if format {
            code[13] = I::TextExtended {
                sub_op: TextSubOpcode::IntToText as u8,
                operands: vec![9, 8],
            };
        }
    });
    resume_frame(vm)
}

#[test]
fn trim_independent_gate_commits_through_drop_or_stops_before_the_real_consumer() {
    use crate::interpreter::dispatch_table::dispatch_loop_table;
    for reverse in [false, true] {
        for format in [false, true] {
            for case in 0..3 {
                let publish = case != 0;
                let effect = if publish { 13 } else { 16 };
                let budget = if publish { 13 } else { 14 };
                let run = |verified| {
                    let (mut vm, first) = independent_gate(verified, reverse, format, true);
                    // Warm the exact output size. A NUL byte needs a real
                    // length-bearing descriptor and is unequal to empty.
                    let field = vm.state.heap.alloc_text(b"\0payload").unwrap();
                    let condition = match case {
                        0 => Value::from_small_string("").unwrap(),
                        1 => Value::from_small_string("λ").unwrap(),
                        _ => Value::from_ptr(field.as_ptr()),
                    };
                    vm.state.set_reg(Reg(2), condition);
                    let resume = wire_pc(&vm, effect);
                    let handler = wire_pc(&vm, 19);
                    let next = wire_pc(&vm, effect + 1);
                    if verified {
                        enter_trim(&mut vm);
                    }
                    let s = &mut vm.state;
                    if verified {
                        s.config.max_instructions = budget - 1;
                        let before = (
                            s.pc(),
                            s.global_instruction_count,
                            s.heap.stats().total_allocs,
                        );
                        assert!(!super::Locals::execute_trim(s).unwrap());
                        assert_eq!(
                            (
                                s.pc(),
                                s.global_instruction_count,
                                s.heap.stats().total_allocs
                            ),
                            before
                        );
                        assert!(s.exception_handlers.is_empty());
                        s.config.max_instructions = budget;
                        assert!(super::Locals::execute_trim(s).unwrap());
                        assert_eq!(s.global_instruction_count, budget);
                        s.transient.leave(false);
                    } else {
                        s.config.max_instructions = budget;
                        dispatch_loop_table(s).unwrap_err();
                        // Restore the speculative over-limit charge only.
                        assert_eq!(s.global_instruction_count, budget + 1);
                        s.global_instruction_count -= 1;
                    }
                    assert_eq!(s.pc(), resume);
                    assert_eq!(
                        s.exception_handlers.peek().unwrap().handler_pc,
                        handler as usize
                    );
                    assert_eq!(s.get_reg(Reg(3)).try_as_bool(), Some(!publish));
                    assert_eq!(s.get_reg(Reg(6)).try_as_bool(), Some(publish));
                    assert_eq!(s.get_reg(Reg(10)).try_as_bool(), Some(publish));
                    assert!(s.last_generic_eq.is_none());
                    assert_eq!(s.get_reg(Reg(8)).as_i64(), 8);
                    assert!(s.get_reg(Reg(9)).is_unit());
                    assert_eq!(s.get_reg(Reg(2)).to_bits(), condition.to_bits());
                    assert_eq!(
                        s.heap.stats().elided_allocs,
                        u64::from(verified && !publish)
                    );
                    if publish {
                        let owner = s.get_reg(Reg(5));
                        assert_ne!(owner.to_bits(), first.to_bits());
                        assert_eq!(s.get_reg(Reg(4)).to_bits(), owner.to_bits());
                        assert_eq!(s.read_text(owner).as_deref(), Some("abcdefgh"));
                    } else {
                        assert!(s.get_reg(Reg(5)).is_unit());
                    }
                    // Run the first instruction outside the selected path once.
                    s.config.max_instructions = budget + 1;
                    dispatch_loop_table(s).unwrap_err();
                    assert_eq!(s.pc(), next);
                    if publish {
                        let dst = s.get_reg(Reg(9));
                        assert_ne!(dst.to_bits(), s.get_reg(Reg(5)).to_bits());
                        assert_eq!(
                            s.read_text(dst).as_deref(),
                            Some(if format { "8" } else { "abcdefgh" })
                        );
                    }
                    assert_eq!(s.read_text(first).as_deref(), Some("  abcdefgh  "));
                    (
                        s.pc(),
                        s.global_instruction_count,
                        s.stats.instructions,
                        s.stats.allocations,
                        s.registers.get_generation_epoch(5),
                        s.registers.get_generation_epoch(9),
                        s.exception_handlers.len(),
                        s.heap.object_count(),
                    )
                };
                assert_eq!(run(true), run(false));
            }
        }
    }
}

#[test]
fn trim_independent_gate_cannot_publish_an_unread_result_or_follow_a_register_reference() {
    for observe in [false, true] {
        let (mut vm, _) = independent_gate(true, false, false, observe);
        enter_trim(&mut vm);
        let s = &mut vm.state;
        s.config.max_instructions = 14;
        // Allow the drop path to reserve the exact output size too.
        let _warm = s.heap.alloc_text(b"abcdefgh").unwrap();
        if observe {
            // This reference names a live slot outside the pending writes.
            let loan = Value::cbgr_regref(7, s.registers.get_generation(7), false);
            s.set_reg(Reg(2), loan);
        }
        let before = (
            s.pc(),
            s.global_instruction_count,
            s.heap.stats().total_allocs,
            s.get_reg(Reg(3)).to_bits(),
        );
        assert!(!super::Locals::execute_trim(s).unwrap());
        assert_eq!(
            (
                s.pc(),
                s.global_instruction_count,
                s.heap.stats().total_allocs,
                s.get_reg(Reg(3)).to_bits()
            ),
            before
        );
        assert!(s.exception_handlers.is_empty());
    }
}

#[test]
fn trim_independent_gate_fault_stays_at_the_checked_text_instruction() {
    use crate::interpreter::dispatch_table::{DISPATCH_TABLE, DispatchResult};
    for reverse in [false, true] {
        let run = |verified| {
            let (mut vm, first) = independent_gate(verified, reverse, false, true);
            let fault = wire_pc(&vm, 8);
            let end = wire_pc(&vm, 9);
            enter_trim(&mut vm);
            let s = &mut vm.state;
            // The next opcode is still Trim. An invalid later operand
            // cannot surface its error before publishing the producer.
            s.set_reg(Reg(2), Value::from_i64(42));
            let before = s.heap.stats().total_allocs;
            assert!(!super::Locals::execute_trim(s).unwrap());
            assert_eq!(s.global_instruction_count, 3);
            assert_eq!(s.get_reg(Reg(3)).to_bits(), first.to_bits());
            assert!(s.exception_handlers.is_empty());
            assert_eq!(s.heap.stats().total_allocs, before);
            for index in 2..=8 {
                if index != 2 {
                    s.global_instruction_count += 1;
                    s.record_instruction();
                    s.set_pc(s.pc() + 1);
                }
                let pc = s.pc() - 1;
                let op = s.module.bytecode[pc as usize];
                let result = DISPATCH_TABLE[usize::from(op)](s);
                if index == 8 {
                    assert_eq!(pc, fault);
                    let Err(error) = result else {
                        panic!("invalid Text accepted")
                    };
                    assert_eq!(s.pc(), end);
                    assert_eq!(s.call_stack.current().unwrap().operand_end, u32::MAX);
                    assert_eq!(s.get_reg(Reg(3)).as_i64(), 42);
                    assert_eq!(s.read_text(s.get_reg(Reg(5))).as_deref(), Some("abcdefgh"));
                    assert_eq!(s.heap.stats().total_allocs, before + 1);
                    assert_eq!(s.exception_handlers.len(), 1);
                    return (
                        format!("{error:?}"),
                        s.pc(),
                        s.global_instruction_count,
                        s.stats.instructions,
                    );
                }
                assert!(matches!(result, Ok(DispatchResult::Continue)));
            }
            unreachable!()
        };
        assert_eq!(run(true), run(false));
    }
}
