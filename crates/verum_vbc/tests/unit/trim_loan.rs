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
