//! The ordinary interpreter is the observation oracle for a verified image.
//! Check the behaviour of real callers as well as both sides of a side exit.
use super::{byte_span_loans::spans, *};
use verum_vbc::instruction::RegRange;
use verum_vbc::interpreter::{InterpreterError, dispatch_loop_table};

fn slot_clocks(vm: &mut Interpreter) -> [(u32, u16); 10] {
    let slots = &mut vm.state.registers;
    let base = slots.try_push_frame(10).unwrap();
    let clocks = std::array::from_fn(|i| slots.get_generation_epoch(base + i as u32));
    slots.pop_frame(base);
    clocks
}

#[test]
fn private_ranges_preserve_clock_accounting_and_fresh_inputs() {
    // Both views survive to the last read. The first source is replaced
    // after its view is issued. Its original inline bytes must stay stable.
    for suffix in [false, true] {
        let mut code = spans(false, false);
        code.truncate(7);
        code.extend([
            I::Mov {
                dst: Reg(0),
                src: Reg(1),
            },
            if suffix {
                I::BinaryI {
                    op: BinaryIntOp::Sub,
                    dst: Reg(2),
                    a: Reg(2),
                    b: Reg(3),
                }
            } else {
                I::Mov {
                    dst: Reg(2),
                    src: Reg(8),
                }
            },
            I::MemExtended {
                sub_op: verum_vbc::instruction::MemSubOpcode::BytesCmp.to_byte(),
                operands: vec![9, 5, 2, 3, 7, 8, 3],
            },
            I::CmpI {
                op: CompareOp::Eq,
                dst: Reg(2),
                a: Reg(9),
                b: Reg(8),
            },
            I::DropTyped {
                src: Reg(9),
                type_ref: INT,
            },
            I::DropTyped {
                src: Reg(7),
                type_ref: borrowed(),
            },
            I::DropTyped {
                src: Reg(5),
                type_ref: borrowed(),
            },
            I::Ret { value: Reg(2) },
        ]);
        let ty = TypeRef::Concrete(TypeId::BOOL);
        let mut a = machine(&code, ty.clone(), false);
        let mut b = machine(&code, ty, true);
        for (count, left, right) in [
            (true, "a\0b", "b"),
            (false, "/β", "/"),
            (true, "shared long string", "long string"),
            (true, "shared long string", "shared"),
            (false, "", ""),
        ] {
            let expected = if suffix {
                left.ends_with(right)
            } else {
                left.starts_with(right)
            };
            let mut reference = None;
            for (vm, checked) in [(&mut a, false), (&mut b, true)] {
                vm.state.config.count_instructions = count;
                // Neither the epoch nor any input may be cached with the plan.
                vm.state.heap.advance_epoch();
                let args = [arg(vm, left), arg(vm, right)];
                let stats = vm.state.heap.stats().clone();
                let live = vm.state.heap.object_count();
                let before = vm.state.heap.allocated();
                let value = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
                assert!(value.is_bool() && value.as_bool() == expected);
                assert_eq!(vm.state.read_text(args[0]).as_deref(), Some(left));
                let after = vm.state.heap.stats();
                assert_eq!(after.total_allocs - stats.total_allocs, 2);
                assert_eq!(
                    after.elided_allocs - stats.elided_allocs,
                    if checked { 2 } else { 0 }
                );
                if checked {
                    assert_eq!(vm.state.heap.object_count(), live);
                    assert_eq!(vm.state.heap.allocated(), before);
                }
                let charged = after.total_bytes - stats.total_bytes;
                assert_eq!(
                    after.peak_bytes,
                    stats.peak_bytes.max(before + charged as usize)
                );
                let actual = (
                    vm.state.global_instruction_count,
                    vm.state.stats.instructions,
                    vm.state.stats.allocations,
                    charged,
                    vm.state.heap.epoch(),
                    vm.state.heap.next_generation(),
                    slot_clocks(vm),
                );
                assert_eq!(*reference.get_or_insert(actual), actual);
            }
        }
    }
}

// Compare the point at which an observer can first see the registers. Include
// the last possible stop, after both typed drops but before the real return.
#[test]
fn every_fuel_and_poll_boundary_preserves_the_view_graph() {
    use std::sync::{Arc, atomic::AtomicBool};
    let code = spans(false, false);
    for stop in 3..code.len() as u64 {
        for poll in [false, true] {
            let run = |checked| {
                let mut vm = machine(&code, INT, checked);
                let args = [arg(&mut vm, "a"), arg(&mut vm, "b")];
                if poll {
                    vm.state.global_instruction_count = 255 - stop;
                    vm.state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
                } else {
                    vm.state.config.max_instructions = stop;
                }
                let error = vm
                    .execute_function_with_args(FunctionId(0), &args)
                    .unwrap_err();
                assert!(matches!(
                    error,
                    InterpreterError::InstructionLimitExceeded { .. }
                ));
                let pc = vm.state.pc();
                let snapshot = vm.state.global_instruction_count;
                let charged = vm.state.heap.stats().total_bytes;
                let x = vm.state.get_reg(Reg(4));
                let y = vm.state.get_reg(Reg(6));
                assert_eq!(vm.state.read_text(x).as_deref(), Some("a"));
                if stop >= 5 {
                    assert_ne!(x.to_bits(), y.to_bits());
                    assert_eq!(vm.state.read_text(y).as_deref(), Some("b"));
                }
                // At the last stop before the read, let the host change an
                // alias. A cached suffix must not replay over this update.
                if stop == 7 {
                    vm.state.set_reg(Reg(5), y);
                }
                vm.state.config.max_instructions = 0;
                vm.state.config.cancel_flag = None;
                let value = dispatch_loop_table(&mut vm.state).unwrap();
                assert_eq!(value.try_as_i64(), Some(if stop == 7 { 0 } else { -1 }));
                assert_eq!(vm.state.heap.stats().elided_allocs, 0);
                assert_eq!(vm.state.heap.stats().total_frees, 0);
                assert_eq!(vm.state.read_text(x).as_deref(), Some("a"));
                (
                    format!("{error:?}"),
                    pc,
                    snapshot,
                    charged,
                    vm.state.global_instruction_count,
                    slot_clocks(&mut vm),
                )
            };
            assert_eq!(run(true), run(false), "poll={poll}, stop={stop}");
        }
    }
}

#[test]
fn late_drop_failure_and_truncated_backings_preserve_published_views() {
    for drop_failure in [false, true] {
        let run = |checked| {
            let mut code = spans(false, false);
            // First consume a view alias. The following failure must leave
            // that alias retired while its origin remains a real object.
            code.insert(
                9,
                I::DropTyped {
                    src: Reg(2),
                    type_ref: INT,
                },
            );
            let mut vm = machine(&code, INT, checked);
            let left = arg(&mut vm, "abc");
            let right = if drop_failure {
                vm.state.config.typed_copy_limits.max_work = 0;
                arg(&mut vm, "abc")
            } else {
                // The declared range fits the descriptor but crosses the
                // allocation by one byte. No invalid byte may be read.
                let bytes = vm.state.heap.alloc_byte_literal(b"abc").unwrap();
                let short = vm
                    .state
                    .heap
                    .alloc_byte_slice(bytes.data_ptr().wrapping_add(17), 3)
                    .unwrap();
                Value::from_ptr(short.as_ptr())
            };
            let before = vm.state.heap.stats().clone();
            let error = vm
                .execute_function_with_args(FunctionId(0), &[left, right])
                .unwrap_err();
            let stats = vm.state.heap.stats();
            assert_eq!(stats.total_allocs - before.total_allocs, 2);
            assert_eq!(stats.elided_allocs, before.elided_allocs);
            assert_eq!(stats.total_frees, before.total_frees);
            assert_eq!(vm.state.get_reg(Reg(7)).is_unit(), drop_failure);
            for r in [4, 5, 6] {
                let v = vm.state.get_reg(Reg(r));
                assert!(v.is_regular_ptr() && vm.state.heap.contains(v.as_ptr()));
            }
            (
                format!("{error:?}"),
                vm.state.pc(),
                vm.state.global_instruction_count,
                vm.state.registers.get_generation_epoch(7),
            )
        };
        assert_eq!(run(true), run(false));
    }
}

#[test]
fn observer_or_mutating_and_capturing_cold_edges_block_elision() {
    for observer in [
        I::RefLocal {
            dst: Reg(3),
            src: Reg(5),
        },
        I::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: Reg(5),
        },
        I::SetE {
            arr: Reg(7),
            idx: Reg(8),
            value: Reg(9),
        },
        I::Call {
            dst: Reg(9),
            func_id: 0,
            args: RegRange::new(Reg(5), 2),
        },
    ] {
        let mut code = spans(false, false);
        code.insert(8, I::LoadTrue { dst: Reg(2) });
        code.insert(
            9,
            I::JmpIf {
                cond: Reg(2),
                offset: 2,
            },
        );
        code.insert(10, observer);
        let mut vm = machine(&code, INT, true);
        let args = [arg(&mut vm, "x"), arg(&mut vm, "y")];
        let before = vm.state.heap.stats().clone();
        assert_eq!(
            vm.execute_function_with_args(FunctionId(0), &args)
                .unwrap()
                .try_as_i64(),
            Some(-1)
        );
        let after = vm.state.heap.stats();
        assert_eq!(after.total_allocs - before.total_allocs, 2);
        assert_eq!(after.total_frees, before.total_frees);
        assert_eq!(after.elided_allocs, before.elided_allocs);
    }
}

fn forwarded(checked: bool) -> Interpreter {
    let by_ref = |t| TypeRef::Reference {
        tier: CbgrTier::Tier0,
        mutability: Mutability::Immutable,
        inner: Box::new(t),
    };
    let mut m = VbcModule::new("forward".into());
    let mut add = |name: &str, params: &[TypeRef], code: &[I]| {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = FunctionId(m.functions.len() as u32);
        f.register_count = 10;
        f.has_source_body = true;
        f.return_type = INT;
        f.semantic_return = Some(INT);
        for (i, t) in params.iter().enumerate() {
            f.params.push(ParamDescriptor {
                name: m.intern_string(["x", "y", "expire"][i]),
                type_ref: t.clone(),
                ..Default::default()
            });
        }
        f.semantic_params = Some(params.iter().cloned().map(Some).collect());
        f.bytecode_offset = m.bytecode.len() as u32;
        encode_instructions_with_fixup(code, &mut m.bytecode);
        f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
        m.add_function(f);
    };
    add(
        "caller",
        &[TEXT, TEXT, TypeRef::Concrete(TypeId::BOOL)],
        &[
            I::Ref {
                dst: Reg(3),
                src: Reg(0),
            },
            I::Ref {
                dst: Reg(4),
                src: Reg(3),
            },
            I::Mov {
                dst: Reg(5),
                src: Reg(1),
            },
            I::JmpNot {
                cond: Reg(2),
                offset: 2,
            },
            I::DropTyped {
                src: Reg(3),
                type_ref: by_ref(TEXT),
            },
            I::Call {
                dst: Reg(6),
                func_id: 1,
                args: RegRange::new(Reg(4), 2),
            },
            I::Ret { value: Reg(6) },
        ],
    );
    // The first read through the chain must happen at AsBytes itself.
    let mut code = spans(false, false);
    code[0] = I::LoadI {
        dst: Reg(2),
        value: 3,
    };
    add("consumer", &[by_ref(by_ref(TEXT)), TEXT], &code);
    m.header.function_table_count = 2;
    let mut vm = if checked {
        let mut image = InterpreterImage::decode(&serialize_module(&m).unwrap()).unwrap();
        image.prepare_dispatch();
        image.instantiate(InterpreterConfig::default()).unwrap()
    } else {
        Interpreter::try_new(m.into()).unwrap()
    };
    vm.run_global_ctors().unwrap();
    vm
}

#[test]
fn cached_reader_rechecks_every_hop_of_a_forwarded_reference() {
    let run = |checked| {
        let mut vm = forwarded(checked);
        for (text, expected) in [("abc", 0), ("abd long", 1), ("abc long", 0)] {
            let args = [
                arg(&mut vm, text),
                arg(&mut vm, "abc"),
                Value::from_bool(false),
            ];
            let before = vm.state.heap.stats().elided_allocs;
            let result = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
            assert_eq!(result.try_as_i64(), Some(expected));
            assert_eq!(
                vm.state.heap.stats().elided_allocs - before,
                if checked { 2 } else { 0 }
            );
            assert_eq!(vm.state.read_text(args[0]).as_deref(), Some(text));
        }
        let args = [
            arg(&mut vm, "abc long"),
            arg(&mut vm, "abc"),
            Value::from_bool(true),
        ];
        let old = vm.state.heap.stats().clone();
        let err = vm
            .execute_function_with_args(FunctionId(0), &args)
            .unwrap_err();
        let message = format!("{err:?}");
        assert!(message.contains("GenerationMismatch"), "{message}");
        assert_eq!(vm.state.heap.stats().total_allocs, old.total_allocs);
        (message, vm.state.pc(), vm.state.global_instruction_count)
    };
    assert_eq!(run(true), run(false));
}

// One real LoadK owns the right operand. Unlike two fresh host arguments,
// the same constant survives unrelated writes between VM entries.
fn literal_reader(checked: bool) -> Interpreter {
    use verum_vbc::module::Constant;

    let mut m = VbcModule::new("literal_reader".into());
    let text = m.intern_string("seventh");
    let literal = m.add_constant(Constant::String(text));
    let mut reader = FunctionDescriptor::new(m.intern_string("reader"));
    reader.id = FunctionId(0);
    reader.register_count = 10;
    reader.has_source_body = true;
    reader.return_type = INT;
    reader.semantic_return = Some(INT);
    for name in ["left", "right"] {
        reader.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TEXT,
            ..Default::default()
        });
    }
    reader.semantic_params = Some([Some(TEXT), Some(TEXT)].into_iter().collect());
    encode_instructions_with_fixup(&spans(false, false), &mut m.bytecode);
    reader.bytecode_length = m.bytecode.len() as u32;
    m.add_function(reader);

    let mut load = FunctionDescriptor::new(m.intern_string("load"));
    load.id = FunctionId(1);
    load.register_count = 1;
    load.has_source_body = true;
    load.return_type = TEXT;
    load.semantic_return = Some(TEXT);
    load.bytecode_offset = m.bytecode.len() as u32;
    encode_instructions_with_fixup(
        &[
            I::LoadK { dst: Reg(0), const_id: literal.0 },
            I::Ret { value: Reg(0) },
        ],
        &mut m.bytecode,
    );
    load.bytecode_length = m.bytecode.len() as u32 - load.bytecode_offset;
    m.add_function(load);
    m.header.function_table_count = 2;
    let mut vm = if checked {
        let mut image = InterpreterImage::decode(&serialize_module(&m).unwrap()).unwrap();
        image.prepare_dispatch();
        image.instantiate(InterpreterConfig::default()).unwrap()
    } else {
        Interpreter::try_new(m.into()).unwrap()
    };
    vm.run_global_ctors().unwrap();
    vm
}

#[test]
fn module_literal_is_still_private_after_an_unrelated_epoch_change() {
    let mut ordinary = literal_reader(false);
    let mut verified = literal_reader(true);
    for round in 0..3 {
        let mut observation = None;
        for (vm, checked) in [(&mut ordinary, false), (&mut verified, true)] {
            if round != 0 {
                vm.state.heap.advance_epoch();
            }
            let start = vm.state.global_instruction_count;
            let allocations = vm.state.heap.stats().total_allocs;
            let right = vm.execute_function(FunctionId(1)).unwrap();
            assert!(right.is_regular_ptr());
            assert_eq!(vm.state.literal_cache[0].unwrap().bits(), right.bits());
            assert_eq!(vm.state.heap.stats().total_allocs - allocations, u64::from(round == 0));
            let left = arg(vm, if round == 1 { "sixteen" } else { "seventh" });
            let before = vm.state.heap.stats().clone();
            let value = vm.execute_function_with_args(FunctionId(0), &[left, right]).unwrap();
            let after = vm.state.heap.stats();
            assert_eq!(value.try_as_i64() == Some(0), round != 1);
            assert_eq!(after.total_allocs - before.total_allocs, 2);
            assert_eq!(after.elided_allocs - before.elided_allocs, if checked { 2 } else { 0 });
            assert_eq!(vm.state.read_text(right).as_deref(), Some("seventh"));
            let actual = (
                value.bits(),
                vm.state.global_instruction_count - start,
                after.total_bytes - before.total_bytes,
                vm.state.heap.epoch(),
            );
            assert_eq!(*observation.get_or_insert(actual), actual);
        }
    }
}

#[test]
fn stale_text_needs_the_exact_issuer_cache_slot_bytes_and_read_authority() {
    use verum_vbc::interpreter::{ObjectFlags, ObjectHeader, TEXT_RECORD_SIZE};

    for case in ["detached", "substitute", "borrow", "revoke", "altered"] {
        let mut reference = None;
        for checked in [false, true] {
            let mut vm = literal_reader(checked);
            let mut right = vm.execute_function(FunctionId(1)).unwrap();
            let ptr = right.as_ptr::<ObjectHeader>();
            assert!(vm.state.heap.contains(ptr));
            let data = ptr.cast::<u8>().wrapping_add(
                verum_vbc::interpreter::OBJECT_HEADER_SIZE + TEXT_RECORD_SIZE,
            );
            match case {
                "detached" => vm.state.literal_cache[0] = None,
                "substitute" => {
                    let mut other = vm.state.heap.alloc_text(b"seventh").unwrap();
                    // SAFETY: fresh, exclusively owned inline Text with no live borrows.
                    // The test gives it a flag and cache slot but no LoadK receipt.
                    unsafe { other.header_mut().flags.insert(ObjectFlags::MODULE_LITERAL) };
                    right = Value::from_ptr(other.as_ptr());
                    vm.state.literal_cache[0] = Some(right);
                }
                "borrow" => {
                    vm.state.cbgr_mutable_ptrs.insert(data.addr());
                }
                "revoke" => {
                    // SAFETY: the VM is idle. Restrict the live record, preserving layout.
                    unsafe { (*ptr).capabilities &= !verum_vbc::Capabilities::READ };
                }
                "altered" => {
                    // SAFETY: the stopped VM owns all seven initialized inline bytes.
                    // Change one ASCII byte without changing layout, identity or length.
                    unsafe { data.write(b'a') };
                }
                _ => unreachable!(),
            }
            vm.state.heap.advance_epoch();
            let left = arg(&mut vm, "seventh");
            let before = vm.state.heap.stats().elided_allocs;
            let result = vm.execute_function_with_args(FunctionId(0), &[left, right])
                .map(|value| value.bits())
                .map_err(|error| std::mem::discriminant(&error));
            assert_eq!(vm.state.heap.stats().elided_allocs, before, "{case}");
            if case != "revoke" {
                assert!(result.is_ok(), "{case}: {result:?}");
            }
            assert_eq!(reference.get_or_insert(result), &result, "{case}");
        }
    }
}

#[test]
fn warm_plan_rechecks_backing_epoch_and_mutable_borrows() {
    use verum_vbc::interpreter::TEXT_RECORD_SIZE;
    let mut vm = machine(&spans(false, false), INT, true);
    let run = |vm: &mut Interpreter, source: Value, expected: u64| {
        let before = vm.state.heap.stats().clone();
        let result = vm
            .execute_function_with_args(FunctionId(0), &[source, source])
            .unwrap();
        assert_eq!(result.try_as_i64(), Some(0));
        let after = vm.state.heap.stats();
        assert_eq!(after.elided_allocs - before.elided_allocs, expected);
        assert_eq!(after.total_allocs - before.total_allocs, 2);
        assert_eq!(vm.state.read_text(source).as_deref(), Some("temporary"));
    };
    let owner = vm
        .state
        .heap
        .alloc_text_with_capacity(b"temporary", 32)
        .unwrap();
    let source = Value::from_ptr(owner.as_ptr());
    run(&mut vm, source, 2);
    let address = owner.data_ptr().wrapping_add(TEXT_RECORD_SIZE).addr();
    vm.state.cbgr_mutable_ptrs.insert(address);
    run(&mut vm, source, 0);
    vm.state.cbgr_mutable_ptrs.remove(&address);
    run(&mut vm, source, 2);
    vm.state.heap.advance_epoch();
    run(&mut vm, source, 0);
    let fresh = arg(&mut vm, "temporary");
    run(&mut vm, fresh, 2);
}

#[test]
fn an_existing_live_alias_of_a_destination_blocks_private_publication() {
    let mut code = spans(false, false);
    // Both views borrow argument zero. The other argument is an independent,
    // live reference to the physical destination of the first AsBytes.
    code[1] = text(TextSubOpcode::ByteLen, 3, 0);
    code[4] = text(TextSubOpcode::AsBytes, 6, 0);
    for aliased in [false, true] {
        let mut vm = machine(&code, INT, true);
        let state = &mut vm.state;
        let base = state
            .call_stack
            .push_frame(FunctionId(0), 10, 0, Reg(0))
            .unwrap();
        assert_eq!(state.registers.push_frame(10), base);
        let text_value = Value::from_small_string("x").unwrap();
        state.set_reg(Reg(0), text_value);
        let slot = base + 4;
        let reference = Value::cbgr_regref(slot, state.registers.get_generation(slot), false);
        state.set_reg(Reg(1), if aliased { reference } else { text_value });
        let before = state.heap.stats().clone();
        let result = dispatch_loop_table(state).unwrap();
        assert_eq!(result.try_as_i64(), Some(0));
        let after = state.heap.stats();
        assert_eq!(after.total_allocs - before.total_allocs, 2);
        let expected = if aliased { 0 } else { 2 };
        assert_eq!(after.elided_allocs - before.elided_allocs, expected);
        assert_eq!(after.total_frees - before.total_frees, expected);
    }
}
