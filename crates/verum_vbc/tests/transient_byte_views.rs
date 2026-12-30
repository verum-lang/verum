//! Check the same byte readers in a verified wire image and in ordinary
//! dispatch. Neither proof discovery nor retirement executes guest code.
use verum_common::List;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Value, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, CbgrSubOpcode, CompareOp, Instruction as I, Reg, TextSubOpcode},
    interpreter::{Interpreter, InterpreterConfig, InterpreterImage, value_as_byte_slice},
    module::ParamDescriptor,
    serialize::serialize_module,
    types::{CbgrTier, Mutability, TypeId, TypeRef},
};

const INT: TypeRef = TypeRef::Concrete(TypeId::INT);
const TEXT: TypeRef = TypeRef::Concrete(TypeId::TEXT);

fn borrowed() -> TypeRef {
    TypeRef::Reference {
        tier: CbgrTier::Tier0,
        mutability: Mutability::Immutable,
        inner: Box::new(TypeRef::Slice(Box::new(TypeRef::Concrete(TypeId::U8)))),
    }
}

fn text(op: TextSubOpcode, dst: u8, src: u8) -> I {
    I::TextExtended {
        sub_op: op as u8,
        operands: vec![dst, src],
    }
}

fn machine(code: &[I], result: TypeRef, verified: bool) -> Interpreter {
    with_observer(code, result, verified, &[])
}

fn with_observer(code: &[I], result: TypeRef, verified: bool, observer: &[I]) -> Interpreter {
    let mut m = VbcModule::new("borrowed".into());
    let mut f = FunctionDescriptor::new(m.intern_string("borrowed.reader"));
    f.id = FunctionId(0);
    f.register_count = 10;
    f.has_source_body = true;
    f.return_type = result.clone();
    f.semantic_return = Some(result);
    for name in ["left", "right"] {
        f.params.push(ParamDescriptor {
            name: m.intern_string(name),
            type_ref: TEXT,
            ..Default::default()
        });
    }
    f.semantic_params = Some(f.params.iter().map(|_| Some(TEXT)).collect());
    encode_instructions_with_fixup(code, &mut m.bytecode);
    f.bytecode_length = m.bytecode.len() as u32;
    m.add_function(f);
    if !observer.is_empty() {
        let mut child = FunctionDescriptor::new(m.intern_string("independent.projection"));
        child.id = FunctionId(1);
        child.has_source_body = true;
        child.register_count = 3;
        child.params.push(ParamDescriptor {
            name: m.intern_string("value"),
            type_ref: borrowed(),
            ..Default::default()
        });
        child.return_type = INT;
        child.semantic_return = Some(INT);
        child.semantic_params = Some([Some(borrowed())].into_iter().collect());
        child.bytecode_offset = m.bytecode.len() as u32;
        encode_instructions_with_fixup(observer, &mut m.bytecode);
        child.bytecode_length = m.bytecode.len() as u32 - child.bytecode_offset;
        m.add_function(child);
    }
    m.header.function_table_count = m.functions.len() as u32;
    let mut vm = if verified {
        let mut image = InterpreterImage::decode(&serialize_module(&m).unwrap()).unwrap();
        image.prepare_dispatch();
        image.instantiate(InterpreterConfig::default()).unwrap()
    } else {
        Interpreter::try_new(m.into()).unwrap()
    };
    vm.run_global_ctors().unwrap();
    vm
}

fn reader() -> List<I> {
    // Loop over two views. On a mismatch return before typed cleanup.
    List::from(vec![
        text(TextSubOpcode::ByteLen, 2, 0),
        text(TextSubOpcode::AsBytes, 3, 0),
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
        text(TextSubOpcode::AsBytes, 5, 1),
        I::Mov {
            dst: Reg(6),
            src: Reg(5),
        },
        I::LoadI {
            dst: Reg(7),
            value: 0,
        },
        I::LoadI {
            dst: Reg(8),
            value: 1,
        },
        I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(9),
            a: Reg(7),
            b: Reg(2),
        },
        I::JmpNot {
            cond: Reg(9),
            offset: 7,
        }, // 8 -> 15
        I::GetE {
            dst: Reg(9),
            arr: Reg(4),
            idx: Reg(7),
        },
        I::GetE {
            dst: Reg(1),
            arr: Reg(6),
            idx: Reg(7),
        },
        I::CmpI {
            op: CompareOp::Eq,
            dst: Reg(9),
            a: Reg(9),
            b: Reg(1),
        },
        I::JmpNot {
            cond: Reg(9),
            offset: 6,
        }, // 12 -> 18
        I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(7),
            a: Reg(7),
            b: Reg(8),
        },
        I::Jmp { offset: -7 },
        I::DropTyped {
            src: Reg(4),
            type_ref: borrowed(),
        },
        I::DropTyped {
            src: Reg(6),
            type_ref: borrowed(),
        },
        I::Ret { value: Reg(7) },
        I::Ret { value: Reg(7) },
    ])
}

fn arg(vm: &mut Interpreter, text: &str) -> Value {
    Value::from_small_string(text).unwrap_or_else(|| {
        let source = vm.state.heap.alloc_text(text.as_bytes()).unwrap();
        Value::from_ptr(source.as_ptr())
    })
}

fn length_caller() -> [I; 12] {
    use verum_vbc::instruction::RegRange;

    // Independent copies, intervening scalars and two distinct exits.
    // The last alias is neither the original nor the passed argument.
    [
        text(TextSubOpcode::AsBytes, 3, 1),
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
        I::LoadI {
            dst: Reg(6),
            value: 0,
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(4),
        },
        I::CallG {
            dst: Reg(5),
            func_id: 1,
            type_args: Default::default(),
            args: RegRange::new(Reg(2), 1),
        },
        I::CmpI {
            op: CompareOp::Eq,
            dst: Reg(7),
            a: Reg(5),
            b: Reg(6),
        },
        I::JmpNot {
            cond: Reg(7),
            offset: 2,
        },
        I::RetV,
        I::LoadUnit { dst: Reg(3) },
        I::LoadUnit { dst: Reg(2) },
        I::CloneTyped {
            dst: Reg(8),
            src: Reg(5),
            type_ref: INT,
        },
        I::RetV,
    ]
}

fn length_reader() -> [I; 2] {
    [
        I::CbgrExtended {
            sub_op: CbgrSubOpcode::SliceLen as u8,
            operands: [1, 0].into(),
        },
        I::Ret { value: Reg(1) },
    ]
}

#[test]
fn length_observer_retires_once_on_each_proven_exit() {
    for verified in [false, true] {
        let mut vm = with_observer(
            &length_caller(),
            TypeRef::Concrete(TypeId::UNIT),
            verified,
            &length_reader(),
        );
        for sample in ["", "Ω", "a longer input", "", "again"] {
            let args = [arg(&mut vm, "other"), arg(&mut vm, sample)];
            let before = vm.state.heap.stats().clone();
            let out = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
            assert!(out.is_unit());
            assert_eq!(vm.state.heap.stats().total_allocs - before.total_allocs, 1);
            assert_eq!(
                vm.state.heap.stats().total_frees - before.total_frees,
                u64::from(verified)
            );
            assert_eq!(vm.state.read_text(args[1]).as_deref(), Some(sample));
        }
    }
}

#[test]
fn length_observer_requires_closed_aliases_callees_and_exits() {
    let run = |caller: &[I], reader: &[I], other: Value| {
        let mut vm = with_observer(caller, TypeRef::Concrete(TypeId::UNIT), true, reader);
        // Take the early exit. Even a cold edge through an observer,
        // backedge or a cleared slot must invalidate this certificate.
        let args = [other, arg(&mut vm, "")];
        let before = vm.state.heap.stats().total_frees;
        vm.execute_function_with_args(FunctionId(0), &args).unwrap();
        assert_eq!(vm.state.heap.stats().total_frees, before);
    };
    let other = Value::from_small_string("other").unwrap();
    for observer in [
        I::Ref {
            dst: Reg(8),
            src: Reg(4),
        },
        I::Mov {
            dst: Reg(8),
            src: Reg(3),
        },
        I::SetF {
            obj: Reg(0),
            value: Reg(4),
            field_idx: 0,
        },
        I::Jmp { offset: -10 },
        I::Throw { error: Reg(4) },
    ] {
        let mut code = length_caller();
        code[10] = observer;
        run(&code, &length_reader(), other);
    }
    // A cold method could borrow a local by address and publish it before
    // the local becomes an alias. It does not read a descriptor at the call.
    let mut code = length_caller();
    code[8] = I::Mov {
        dst: Reg(8),
        src: Reg(0),
    };
    code[9] = I::CallM {
        dst: Reg(9),
        receiver: Reg(8),
        method_id: 0,
        args: verum_vbc::instruction::RegRange::new(Reg(0), 0),
    };
    code[10] = I::Mov {
        dst: Reg(8),
        src: Reg(4),
    };
    run(&code, &length_reader(), other);
    run(
        &length_caller(),
        &length_reader(),
        Value::cbgr_regref(4, 0, false),
    );
    let [length, ret] = length_reader();
    run(
        &length_caller(),
        &[
            I::Ref {
                dst: Reg(2),
                src: Reg(0),
            },
            length,
            ret,
        ],
        other,
    );

    let mut code = length_caller();
    code[7] = I::Ret { value: Reg(4) };
    code[11] = I::Ret { value: Reg(4) };
    let mut vm = with_observer(&code, borrowed(), true, &length_reader());
    let args = [other, arg(&mut vm, "text")];
    let out = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
    assert!(vm.state.heap.contains(out.as_ptr()));
    assert_eq!(vm.state.read_text(out).as_deref(), Some("text"));
}

#[test]
fn length_observer_keeps_every_copy_visible_on_budget_exhaustion() {
    let run = |verified, limit| {
        let mut vm = with_observer(
            &length_caller(),
            TypeRef::Concrete(TypeId::UNIT),
            verified,
            &length_reader(),
        );
        let args = [arg(&mut vm, "other"), arg(&mut vm, "sample")];
        let before = vm.state.heap.stats().total_frees;
        vm.state.config.max_instructions = limit;
        let error = vm
            .execute_function_with_args(FunctionId(0), &args)
            .unwrap_err();
        assert_eq!(vm.state.heap.stats().total_frees, before);
        let view = vm.state.registers.get(0, Reg(4));
        assert!(vm.state.heap.contains(view.as_ptr()));
        assert_eq!(vm.state.read_text(view).as_deref(), Some("sample"));
        (
            format!("{error:?}"),
            vm.state.pc(),
            vm.state.global_instruction_count,
        )
    };
    for limit in [4, 6, 9, 11, 12] {
        assert_eq!(run(true, limit), run(false, limit));
    }
}

#[test]
fn simultaneous_loans_retire_only_their_own_storage() {
    for (a, b, expected) in [
        ("", "", 0),
        ("é\0", "é\0", 3),
        ("é\0", "éx", 2),
        ("éx", "éy", 2),
        ("a long text", "a short text", 2),
        ("abc", "abcdefgh", 3),
    ] {
        // One descriptor per AsBytes, independent of source representation.
        let allocations = 2;
        let mut ordinary = machine(&reader(), INT, false);
        let mut checked = machine(&reader(), INT, true);
        for count in [true, false] {
            let mut steps = None;
            let mut generations = None;
            for (vm, should_retire) in [(&mut ordinary, false), (&mut checked, true)] {
                vm.state.config.count_instructions = count;
                let args = [arg(vm, a), arg(vm, b)];
                let before = vm.state.heap.stats().clone();
                let live = vm.state.heap.object_count();
                let start = vm.state.global_instruction_count;
                let answer = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
                assert_eq!(answer.try_as_i64(), Some(expected));
                let delta = vm.state.global_instruction_count - start;
                assert_eq!(*steps.get_or_insert(delta), delta);
                let heap = &vm.state.heap;
                assert_eq!(heap.stats().total_allocs - before.total_allocs, allocations);
                let frees = if should_retire { allocations } else { 0 };
                assert_eq!(
                    heap.stats().total_frees - before.total_frees,
                    frees,
                    "{a:?} / {b:?}"
                );
                assert_eq!(heap.object_count(), live + (allocations - frees) as usize);
                // Inspect only live slots. Both VMs must retire exactly the
                // same bindings, even when the mismatch skipped both drops.
                let slots = &mut vm.state.registers;
                let base = slots.try_push_frame(10).unwrap();
                let actual: [(u32, u16); 10] =
                    std::array::from_fn(|offset| slots.get_generation_epoch(base + offset as u32));
                slots.pop_frame(base);
                assert_eq!(*generations.get_or_insert(actual), actual);
            }
        }
    }
}

#[test]
fn cancellation_at_the_poll_boundary_exposes_both_live_copies() {
    use std::sync::{Arc, atomic::AtomicBool};
    use verum_vbc::interpreter::{InterpreterError, dispatch_loop_table};

    let stopped = |verified| {
        let mut vm = machine(&reader(), INT, verified);
        let args = [arg(&mut vm, "abc"); 2];
        let before = vm.state.heap.stats().clone();
        // Five instructions publish two descriptors and their aliases.
        // Poll 256 must stop before LoadI, without executing the loop.
        vm.state.global_instruction_count = 250;
        vm.state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
        assert!(matches!(
            vm.execute_function_with_args(FunctionId(0), &args),
            Err(InterpreterError::InstructionLimitExceeded {
                count: 256,
                limit: 0
            })
        ));
        let pc = vm.state.pc();
        let aliases = [vm.state.get_reg(Reg(4)), vm.state.get_reg(Reg(6))];
        assert_ne!(aliases[0].to_bits(), aliases[1].to_bits());
        assert_eq!(vm.state.heap.stats().total_allocs - before.total_allocs, 2);
        assert_eq!(vm.state.heap.stats().total_frees, before.total_frees);
        vm.state.config.cancel_flag = None;
        assert_eq!(
            dispatch_loop_table(&mut vm.state).unwrap().try_as_i64(),
            Some(3)
        );
        assert_eq!(vm.state.heap.stats().total_frees, before.total_frees);
        for alias in aliases {
            assert!(vm.state.heap.contains(alias.as_ptr()));
            assert_eq!(vm.state.read_text(alias).as_deref(), Some("abc"));
        }
        (pc, vm.state.global_instruction_count)
    };
    assert_eq!(stopped(true), stopped(false));
}

#[test]
fn cold_branch_that_can_publish_a_copy_disqualifies_the_whole_reader() {
    let mut code = reader();
    code[18] = I::Ret { value: Reg(4) };
    code[17] = I::Ret { value: Reg(3) };
    let mut vm = machine(&code, borrowed(), true);
    let mut saved = List::new();
    for (a, b) in [("abc", "abc"), ("é", "xx"), ("other", "other")] {
        let args = [arg(&mut vm, a), arg(&mut vm, b)];
        let before = vm.state.heap.stats().total_frees;
        let value = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
        assert_eq!(vm.state.heap.stats().total_frees, before);
        saved.push((a, value));
    }
    for (expected, value) in saved {
        let (ptr, len) = value_as_byte_slice(&value).unwrap();
        // SAFETY: returned descriptors and their private byte buffers remain
        // owned by the VM throughout the test. No allocations were retired.
        let bytes = unsafe { std::slice::from_raw_parts(ptr, len as usize) };
        assert_eq!(bytes, expected.as_bytes());
    }
}

#[test]
fn diagnostics_leave_allocations_observable() {
    let mut vm = machine(&reader(), INT, true);
    vm.state.enable_cbgr_diagnostics(1).unwrap();
    let args = [arg(&mut vm, "ab"); 2];
    let before = vm.state.heap.stats().clone();
    assert_eq!(
        vm.execute_function_with_args(FunctionId(0), &args)
            .unwrap()
            .try_as_i64(),
        Some(2)
    );
    assert_eq!(vm.state.heap.stats().total_allocs - before.total_allocs, 2);
    assert_eq!(vm.state.heap.stats().total_frees, before.total_frees);
}

#[test]
fn failing_reads_and_interrupted_loops_retain_the_ordinary_error_state() {
    for limit in [0, 5, 13] {
        let measure = |verified| {
            let mut vm = machine(&reader(), INT, verified);
            vm.state.config.max_instructions = limit;
            let args = [arg(&mut vm, "ab"), arg(&mut vm, "a")];
            let before = vm.state.heap.stats().clone();
            let error = vm
                .execute_function_with_args(FunctionId(0), &args)
                .unwrap_err();
            let heap = &vm.state.heap;
            assert_eq!(heap.stats().total_frees, before.total_frees);
            (
                format!("{error:?}"),
                vm.state.global_instruction_count,
                vm.state.pc(),
                heap.stats().total_allocs - before.total_allocs,
                heap.object_count(),
            )
        };
        assert_eq!(measure(true), measure(false));
    }
}

#[test]
fn byte_views_read_the_borrowed_list_element_and_object_field() {
    // Select slot 1 through the VM's actual projection producers. The
    // owner, its first field and the address of the slot are not the Text.
    let element = [
        I::NewList {
            dst: Reg(2),
            capacity_hint: 2,
        },
        I::ListPush {
            list: Reg(2),
            val: Reg(0),
        },
        I::ListPush {
            list: Reg(2),
            val: Reg(1),
        },
        I::LoadI {
            dst: Reg(3),
            value: 1,
        },
        I::CbgrExtended {
            sub_op: CbgrSubOpcode::RefListElement as u8,
            operands: vec![4, 2, 3, 1],
        },
    ];
    let field = [
        I::Pack {
            dst: Reg(2),
            src_start: Reg(0),
            count: 2,
        },
        I::CbgrExtended {
            sub_op: CbgrSubOpcode::RefField as u8,
            operands: vec![4, 2, 1],
        },
    ];
    for projection in [element.as_slice(), field.as_slice()] {
        for forwarded in [false, true] {
            let mut code: List<I> = projection.iter().cloned().collect();
            if forwarded {
                code.push(I::Ref {
                    dst: Reg(5),
                    src: Reg(4),
                });
            }
            code.push(text(
                TextSubOpcode::AsBytes,
                6,
                if forwarded { 5 } else { 4 },
            ));
            code.push(I::Ret { value: Reg(6) });
            for verified in [false, true] {
                let mut vm = machine(&code, borrowed(), verified);
                for expected in ["éx", "a longer word", "b\0c"] {
                    let args = [arg(&mut vm, "other"), arg(&mut vm, expected)];
                    let view = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
                    assert_eq!(vm.state.read_text(view).as_deref(), Some(expected));
                }
            }
        }
    }
}

#[test]
fn invalid_text_address_traps_before_reusing_a_view_destination() {
    use verum_vbc::interpreter::InterpreterError;

    let code = [
        text(TextSubOpcode::AsBytes, 3, 0),
        I::LoadI {
            dst: Reg(4),
            value: 73,
        },
        text(TextSubOpcode::AsBytes, 4, 1),
        I::LoadI {
            dst: Reg(5),
            value: 0,
        },
        I::Ret { value: Reg(5) },
    ];
    // Both addresses are live for this test, but neither denotes a VM
    // object. Alignment alone must not authorize a header read.
    let mut words = [0_u64; 8];
    for offset in [0, 1] {
        let invalid = Value::from_ptr(words.as_mut_ptr().cast::<u8>().wrapping_add(offset));
        for verified in [false, true] {
            let mut vm = machine(&code, INT, verified);
            let args = [arg(&mut vm, "abc"), invalid];
            let before = vm.state.heap.stats().clone();
            assert!(matches!(
                vm.execute_function_with_args(FunctionId(0), &args),
                Err(InterpreterError::InvalidOperand { .. })
            ));
            assert_eq!(vm.state.get_reg(Reg(4)).try_as_i64(), Some(73));
            assert_eq!(vm.state.get_reg(Reg(1)).bits(), invalid.bits());
            let earlier = vm.state.get_reg(Reg(3));
            assert_eq!(vm.state.read_text(earlier).as_deref(), Some("abc"));
            assert_eq!(vm.state.heap.stats().total_allocs - before.total_allocs, 1);
            assert_eq!(vm.state.heap.stats().total_frees, before.total_frees);
        }
    }
}

#[test]
fn incoming_register_aliases_and_untaken_observers_forbid_retirement() {
    use verum_vbc::instruction::RegRange;
    let code = [
        text(TextSubOpcode::AsBytes, 3, 0),
        I::LoadI {
            dst: Reg(4),
            value: 0,
        },
        I::GetE {
            dst: Reg(5),
            arr: Reg(3),
            idx: Reg(4),
        },
        I::LoadTrue { dst: Reg(6) },
        I::JmpIf {
            cond: Reg(6),
            offset: 2,
        },
        I::LoadUnit { dst: Reg(7) },
        I::Ret { value: Reg(5) },
    ];
    let run = |ops: &[I], unused: Value| {
        let mut vm = machine(ops, INT, true);
        let args = [arg(&mut vm, "abc"), unused];
        let before = vm.state.heap.stats().total_frees;
        let byte = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
        assert_eq!(byte.try_as_i64(), Some(97));
        vm.state.heap.stats().total_frees - before
    };
    let inert = Value::from_small_string("abc").unwrap();
    assert_eq!(run(&code, inert), 1);
    for mutable in [false, true] {
        for gen_id in [0, 2, 0x7ffe] {
            assert_eq!(run(&code, Value::cbgr_regref(3, gen_id, mutable)), 0);
        }
    }
    let mut code = code;
    for observer in [
        I::Ref {
            dst: Reg(7),
            src: Reg(3),
        },
        I::Call {
            dst: Reg(7),
            func_id: 0,
            args: RegRange::new(Reg(0), 2),
        },
        I::GetE {
            dst: Reg(7),
            arr: Reg(3),
            idx: Reg(1),
        },
        I::SetF {
            obj: Reg(1),
            field_idx: 0,
            value: Reg(3),
        },
        I::Jmp { offset: -5 },
    ] {
        code[5] = observer;
        assert_eq!(run(&code, inert), 0);
    }
}

#[test]
fn try_handler_preserves_a_view_after_a_failed_index() {
    let code = [
        I::TryBegin { handler_offset: 6 },
        text(TextSubOpcode::AsBytes, 3, 0),
        I::LoadI {
            dst: Reg(4),
            value: 2,
        },
        I::GetE {
            dst: Reg(5),
            arr: Reg(3),
            idx: Reg(4),
        },
        I::TryEnd,
        I::Ret { value: Reg(5) },
        I::GetException { dst: Reg(6) },
        I::LoadI {
            dst: Reg(4),
            value: 0,
        },
        I::GetE {
            dst: Reg(5),
            arr: Reg(3),
            idx: Reg(4),
        },
        I::Ret { value: Reg(5) },
    ];
    for (s, byte) in [("a", 97), ("abc", 99)] {
        let mut vm = machine(&code, INT, true);
        let args = [arg(&mut vm, s); 2];
        let before = vm.state.heap.stats().total_frees;
        assert_eq!(
            vm.execute_function_with_args(FunctionId(0), &args)
                .unwrap()
                .try_as_i64(),
            Some(byte)
        );
        assert_eq!(vm.state.heap.stats().total_frees, before);
    }
}

#[test]
fn boxed_integer_slow_path_and_drop_budget_use_the_original_handlers() {
    let code = [
        text(TextSubOpcode::AsBytes, 3, 0),
        I::LoadI {
            dst: Reg(4),
            value: 1 << 54,
        },
        I::LoadI {
            dst: Reg(5),
            value: 1 << 54,
        },
        I::BinaryI {
            op: BinaryIntOp::Sub,
            dst: Reg(6),
            a: Reg(4),
            b: Reg(5),
        },
        I::GetE {
            dst: Reg(7),
            arr: Reg(3),
            idx: Reg(6),
        },
        I::DropTyped {
            src: Reg(6),
            type_ref: INT,
        },
        I::Ret { value: Reg(7) },
    ];
    for budget in [0, 1] {
        let run = |verified| {
            let mut vm = machine(&code, INT, verified);
            let args = [arg(&mut vm, "v"); 2];
            vm.state.config.typed_copy_limits.max_work = budget;
            let before = vm.state.heap.stats().total_frees;
            let answer = vm
                .execute_function_with_args(FunctionId(0), &args)
                .map(|v| v.try_as_i64().unwrap())
                .map_err(|e| format!("{e:?}"));
            assert_eq!(answer.is_ok(), budget != 0);
            assert_eq!(
                vm.state.heap.stats().total_frees - before,
                if verified && budget != 0 { 1 } else { 0 }
            );
            (answer, vm.state.global_instruction_count, vm.state.pc())
        };
        assert_eq!(run(true), run(false));
    }
}

#[test]
fn resumed_frame_cannot_trust_a_previously_computed_integer_index() {
    use verum_vbc::interpreter::{InterpreterError, dispatch_loop_table};
    let code = [
        I::LoadI {
            dst: Reg(2),
            value: 0,
        },
        text(TextSubOpcode::AsBytes, 3, 0),
        I::GetE {
            dst: Reg(4),
            arr: Reg(3),
            idx: Reg(2),
        },
        I::LoadI {
            dst: Reg(5),
            value: 73,
        },
        I::Ret { value: Reg(5) },
    ];
    // Interrupt before and after issuance. Replacing the index with 0..1
    // makes GetE materialize a new view of the still-owned inline copy.
    for limit in [1, 2] {
        let mut vm = machine(&code, INT, true);
        let args = [arg(&mut vm, "abc"); 2];
        vm.state.config.max_instructions = limit;
        assert!(matches!(
            vm.execute_function_with_args(FunctionId(0), &args),
            Err(InterpreterError::InstructionLimitExceeded { .. })
        ));
        let range = vm
            .state
            .heap
            .alloc_with_init(TypeId::RANGE, 24, |buf| {
                let fields = [
                    Value::from_i64(0),
                    Value::from_i64(1),
                    Value::from_bool(false),
                ];
                for (slot, value) in buf.chunks_exact_mut(8).zip(fields) {
                    slot.copy_from_slice(&value.to_bits().to_ne_bytes());
                }
            })
            .unwrap();
        vm.state
            .registers
            .set(0, Reg(2), Value::from_ptr(range.as_ptr()));
        vm.state.config.max_instructions = 0;
        let before = vm.state.heap.stats().clone();
        assert_eq!(
            dispatch_loop_table(&mut vm.state).unwrap().try_as_i64(),
            Some(73)
        );
        assert_eq!(vm.state.heap.stats().total_frees, before.total_frees);
        assert_eq!(
            vm.state.heap.stats().total_allocs - before.total_allocs,
            if limit == 1 { 2 } else { 1 }
        );
        // A later, fresh dispatch can once again rely on LoadI.
        assert_eq!(
            vm.execute_function_with_args(FunctionId(0), &args)
                .unwrap()
                .try_as_i64(),
            Some(73)
        );
        assert_eq!(vm.state.heap.stats().total_frees - before.total_frees, 1);
    }
}

enum Loan {
    Length,
    LengthAndDisjointCall,
    Boundary,
    Address,
    ObservingHandler,
    Scan,
    ScanAddress,
    ScanAliasResult,
    NestedOwner,
    CharValue,
    CharBorrow,
}

// The two readers below have different identities. Their bodies establish
// the projection, not the function name or the type of the return value.
fn loan_machine(verified: bool, depth: u32, loan: Loan, read_byte: bool) -> Interpreter {
    loan_machine_body(verified, depth, loan, read_byte, &[])
}

fn loan_machine_body(
    verified: bool,
    depth: u32,
    loan: Loan,
    read_byte: bool,
    owner: &[I],
) -> Interpreter {
    use verum_vbc::instruction::RegRange;
    let invokes_char = matches!(loan, Loan::CharValue | Loan::CharBorrow);
    let scans = invokes_char
        || matches!(
            loan,
            Loan::Scan | Loan::ScanAddress | Loan::ScanAliasResult | Loan::NestedOwner
        );
    let generic = |dst, func_id, arg| I::CallG {
        dst: Reg(dst),
        func_id,
        type_args: vec![],
        args: RegRange::new(Reg(arg), 1),
    };
    let call = |dst, func_id, arg| {
        if scans {
            I::Call {
                dst: Reg(dst),
                func_id,
                args: RegRange::new(Reg(arg), 1),
            }
        } else {
            generic(dst, func_id, arg)
        }
    };
    let mut m = VbcModule::new("loan".into());
    let method_id = m.intern_string("Char.alias").0;
    let mut add = |name: &str, params: &[TypeRef], result: TypeRef, code: &[I]| {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = FunctionId(m.functions.len() as u32);
        f.register_count = 8;
        f.has_source_body = true;
        f.return_type = result.clone();
        f.semantic_return = Some(result);
        for (i, ty) in params.iter().enumerate() {
            f.params.push(ParamDescriptor {
                name: m.intern_string(if name == "Char.alias" {
                    "self"
                } else {
                    ["source", "position"][i]
                }),
                type_ref: ty.clone(),
                ..Default::default()
            });
        }
        f.semantic_params = Some(params.iter().cloned().map(Some).collect());
        f.bytecode_offset = m.bytecode.len() as u32;
        let code = if f.id == FunctionId(0) && !owner.is_empty() {
            owner
        } else {
            code
        };
        encode_instructions_with_fixup(code, &mut m.bytecode);
        f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
        m.add_function(f);
    };
    add(
        "loan.project",
        &[TEXT, INT],
        if matches!(loan, Loan::Boundary) {
            BOOL
        } else if read_byte {
            INT
        } else {
            TEXT
        },
        &[
            text(TextSubOpcode::AsBytes, 2, 0),
            I::TryBegin { handler_offset: 7 },
            I::Mov {
                dst: Reg(3),
                src: Reg(2),
            },
            call(4, 1, 3),
            if matches!(loan, Loan::NestedOwner) {
                call(5, depth + 2, 0)
            } else if matches!(loan, Loan::LengthAndDisjointCall) {
                I::Call {
                    dst: Reg(5),
                    func_id: depth + 1,
                    args: RegRange::new(Reg(1), 1),
                }
            } else if read_byte {
                I::GetE {
                    dst: Reg(5),
                    arr: Reg(2),
                    idx: Reg(1),
                }
            } else {
                I::Mov {
                    dst: Reg(5),
                    src: Reg(0),
                }
            },
            I::DropTyped {
                src: Reg(3),
                type_ref: borrowed(),
            },
            I::TryEnd,
            I::Ret { value: Reg(5) },
            I::DropTyped {
                src: if matches!(loan, Loan::ObservingHandler) {
                    Reg(3)
                } else {
                    Reg(0)
                },
                type_ref: TEXT,
            },
            I::RethrowException,
        ],
    );
    for index in 1..depth {
        add(
            &format!("loan.forward.{index}"),
            &[borrowed()],
            INT,
            &[
                I::Mov {
                    dst: Reg(1),
                    src: Reg(0),
                },
                call(2, index + 1, 1),
                I::Ret { value: Reg(2) },
            ],
        );
    }
    if invokes_char {
        use verum_vbc::instruction::CharSubOpcode;
        let character = TypeRef::Concrete(TypeId::CHAR);
        let receiver = if matches!(loan, Loan::CharBorrow) {
            TypeRef::Reference {
                tier: CbgrTier::Tier0,
                mutability: Mutability::Immutable,
                inner: Box::new(character),
            }
        } else {
            character
        };
        add(
            "loan.scan",
            &[borrowed()],
            INT,
            &[
                I::LoadI {
                    dst: Reg(2),
                    value: 0,
                },
                I::CharExtended {
                    sub_op: CharSubOpcode::DecodeUtf8 as u8,
                    operands: vec![4, 0, 2],
                },
                I::CallM {
                    dst: Reg(6),
                    receiver: Reg(4),
                    method_id,
                    args: RegRange::new(Reg(0), 0),
                },
                // r6 now aliases r4 for &self. A subsequent copy into r4
                // makes the descriptor reachable through that opaque result.
                I::Mov {
                    dst: Reg(4),
                    src: Reg(0),
                },
                I::GetE {
                    dst: Reg(7),
                    arr: Reg(4),
                    idx: Reg(2),
                },
                I::Ret { value: Reg(7) },
            ],
        );
        add(
            "Char.alias",
            std::slice::from_ref(&receiver),
            receiver.clone(),
            &[I::Ret { value: Reg(0) }],
        );
    } else if scans {
        use verum_vbc::instruction::CharSubOpcode;
        let byte = TypeRef::Concrete(TypeId::U8);
        add(
            "loan.scan",
            &[borrowed()],
            INT,
            &[
                generic(1, depth + 1, 0),
                I::LoadI {
                    dst: Reg(2),
                    value: 0,
                },
                I::LoadI {
                    dst: Reg(3),
                    value: 1,
                },
                I::CharExtended {
                    sub_op: CharSubOpcode::DecodeUtf8 as u8,
                    operands: vec![4, 0, 2],
                },
                I::DropTyped {
                    src: Reg(4),
                    type_ref: TypeRef::Concrete(TypeId::CHAR),
                },
                I::CmpI {
                    op: CompareOp::Lt,
                    dst: Reg(4),
                    a: Reg(2),
                    b: Reg(1),
                },
                I::JmpNot {
                    cond: Reg(4),
                    offset: 7,
                }, // 6 -> 13
                I::Mov {
                    dst: Reg(5),
                    src: Reg(0),
                },
                I::GetE {
                    dst: Reg(6),
                    arr: Reg(5),
                    idx: Reg(2),
                },
                I::CloneTyped {
                    dst: Reg(7),
                    src: Reg(6),
                    type_ref: byte.clone(),
                },
                I::DropTyped {
                    src: Reg(7),
                    type_ref: byte,
                },
                I::BinaryI {
                    op: BinaryIntOp::Add,
                    dst: Reg(2),
                    a: Reg(2),
                    b: Reg(3),
                },
                I::Jmp { offset: -7 }, // 12 -> 5
                if matches!(loan, Loan::ScanAddress) {
                    I::Ref {
                        dst: Reg(4),
                        src: Reg(0),
                    }
                } else {
                    I::LoadUnit { dst: Reg(4) }
                },
                I::Ret {
                    value: Reg(if matches!(loan, Loan::ScanAliasResult) {
                        0
                    } else {
                        2
                    }),
                },
            ],
        );
    }
    let mut leaf = List::new();
    if matches!(loan, Loan::Address) {
        // Merely taking an address makes a consumer opaque, even when
        // it returns the correct length and no explicit alias escapes.
        leaf.push(I::Ref {
            dst: Reg(4),
            src: Reg(0),
        });
    }
    leaf.push(I::CbgrExtended {
        sub_op: CbgrSubOpcode::SliceLen as u8,
        operands: vec![1, 0],
    });
    leaf.push(I::Ret { value: Reg(1) });
    add("loan.project_length", &[borrowed()], INT, &leaf);
    if matches!(loan, Loan::Boundary) {
        // UTF-8 continuation bytes form [128,192). The caller must
        // supply a byte, not a reference to the owner or the descriptor.
        add(
            "loan.continuation_free",
            &[BYTE],
            BOOL,
            &[
                I::LoadI {
                    dst: Reg(1),
                    value: 128,
                },
                I::CmpI {
                    op: CompareOp::Lt,
                    dst: Reg(2),
                    a: Reg(0),
                    b: Reg(1),
                },
                I::JmpIf {
                    cond: Reg(2),
                    offset: 3,
                },
                I::LoadI {
                    dst: Reg(1),
                    value: 192,
                },
                I::CmpI {
                    op: CompareOp::Ge,
                    dst: Reg(2),
                    a: Reg(0),
                    b: Reg(1),
                },
                I::Ret { value: Reg(2) },
            ],
        );
        // Three distinct resume PCs. A failure at either early check
        // returns true, so calling just the last site cannot pass the census.
        let project = I::Call {
            dst: Reg(3),
            func_id: 0,
            args: RegRange::new(Reg(1), 2),
        };
        let copy = I::Mov {
            dst: Reg(1),
            src: Reg(0),
        };
        add(
            "loan.check_boundaries",
            &[TEXT],
            BOOL,
            &[
                copy.clone(),
                I::LoadI {
                    dst: Reg(2),
                    value: -1,
                },
                project.clone(),
                I::JmpIf {
                    cond: Reg(3),
                    offset: 8,
                },
                copy.clone(),
                I::LoadI {
                    dst: Reg(2),
                    value: 1,
                },
                project.clone(),
                I::JmpIf {
                    cond: Reg(3),
                    offset: 4,
                },
                copy,
                I::LoadI {
                    dst: Reg(2),
                    value: 3,
                },
                project,
                I::Ret { value: Reg(3) },
            ],
        );
    }
    if matches!(loan, Loan::LengthAndDisjointCall) {
        add("loan.identity", &[INT], INT, &[I::Ret { value: Reg(0) }]);
    }
    if matches!(loan, Loan::NestedOwner) {
        add(
            "loan.sibling",
            &[TEXT],
            INT,
            &[
                text(TextSubOpcode::AsBytes, 1, 0),
                I::LoadI {
                    dst: Reg(2),
                    value: 0,
                },
                I::GetE {
                    dst: Reg(3),
                    arr: Reg(1),
                    idx: Reg(2),
                },
                I::Ret { value: Reg(3) },
            ],
        );
    }
    m.header.function_table_count = m.functions.len() as u32;
    let mut vm = if verified {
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
fn temporary_descriptor_can_cross_exact_length_readers() {
    for depth in [1, 2, 8, 9] {
        for read_byte in [true, false] {
            for sample in ["aΩ", "aΩ borrowed text"] {
                let mut steps = None;
                for verified in [false, true] {
                    let mut vm = loan_machine(verified, depth, Loan::Length, read_byte);
                    let source = arg(&mut vm, sample);
                    let before = vm.state.heap.stats().clone();
                    let start = vm.state.global_instruction_count;
                    let out = vm
                        .execute_function_with_args(FunctionId(0), &[source, Value::from_i64(2)])
                        .unwrap();
                    let count = vm.state.global_instruction_count - start;
                    assert_eq!(*steps.get_or_insert(count), count);
                    // Ordinary dispatch leaves a stale word at the start
                    // of the retired leaf window. A reclaimed descriptor
                    // must no longer be observable through the host API.
                    let reclaimed = verified && depth <= 8;
                    for reader in 1..=depth {
                        let slot = 8 * reader;
                        let word = vm.state.registers.get(slot, Reg(0));
                        if reclaimed {
                            assert!(word.is_unit())
                        } else {
                            assert!(word.is_regular_ptr())
                        }
                    }
                    if read_byte {
                        assert_eq!(out.try_as_i64(), Some(i64::from(sample.as_bytes()[2])));
                    } else {
                        assert_eq!(out.to_bits(), source.to_bits())
                    }
                    let allocated = 1;
                    let after = vm.state.heap.stats();
                    assert_eq!(after.total_allocs - before.total_allocs, allocated);
                    assert_eq!(
                        after.total_frees - before.total_frees,
                        if reclaimed { allocated } else { 0 }
                    );
                }
            }
        }
    }
}

#[test]
fn taking_an_address_inside_the_callee_forbids_descriptor_retirement() {
    let mut vm = loan_machine(true, 2, Loan::Address, true);
    let source = arg(&mut vm, "aΩ");
    let before = vm.state.heap.stats().clone();
    let out = vm
        .execute_function_with_args(FunctionId(0), &[source, Value::from_i64(0)])
        .unwrap();
    assert_eq!(out.try_as_i64(), Some(97));
    assert_eq!(vm.state.heap.stats().total_frees, before.total_frees);
}

#[test]
fn unwind_must_exclude_slots_created_after_try_begin() {
    // The handler edge from TryBegin has no alias in r3 yet. If the
    // index failed, the handler would observe that new copy as Text.
    // Refuse the ticket even on a successful read.
    let mut vm = loan_machine(true, 2, Loan::ObservingHandler, true);
    let source = arg(&mut vm, "aΩ");
    let before = vm.state.heap.stats().clone();
    let out = vm
        .execute_function_with_args(FunctionId(0), &[source, Value::from_i64(0)])
        .unwrap();
    assert_eq!(out.try_as_i64(), Some(97));
    assert_eq!(vm.state.heap.stats().total_frees, before.total_frees);
}

#[test]
fn length_loan_checks_argument_tags_before_certifying_the_entry_row() {
    let mut vm = loan_machine(true, 2, Loan::Length, false);
    let source = arg(&mut vm, "aΩ");
    let before = vm.state.heap.stats().clone();
    // A lying Int parameter declaration must not turn a dynamic operand
    // into an indexing proof. The guest returns its Text unconditionally.
    let out = vm
        .execute_function_with_args(FunctionId(0), &[source, Value::from_bool(true)])
        .unwrap();
    assert_eq!(out.to_bits(), source.to_bits());
    assert_eq!(vm.state.heap.stats().total_frees, before.total_frees);
}

#[test]
fn ordinary_reader_loans_require_actual_dispatch_and_a_closed_integer_result() {
    for loan in [Loan::Scan, Loan::ScanAddress, Loan::ScanAliasResult] {
        let permitted = matches!(loan, Loan::Scan);
        let mut vm = loan_machine(true, 2, loan, true);
        let source = arg(&mut vm, "Ωabcdef");
        for turn in 0..3 {
            let before = vm.state.heap.stats().clone();
            let out = vm
                .execute_function_with_args(FunctionId(0), &[source, Value::from_i64(1)])
                .unwrap();
            assert_eq!(out.try_as_i64(), Some(0xa9));
            let stats = vm.state.heap.stats();
            assert_eq!(stats.total_allocs - before.total_allocs, 1);
            // The cold direct path must classify the actual selectors first.
            let retired = permitted && turn != 0;
            assert_eq!(stats.total_frees - before.total_frees, u64::from(retired));
            if retired {
                for slot in [8, 9, 16, 21, 24] {
                    let word = vm.state.registers.get(slot, Reg(0));
                    assert!(!word.is_regular_ptr());
                }
            }
        }
    }
}

#[test]
fn nested_unrelated_producers_keep_separate_descriptors_and_inline_copies() {
    let mut vm = loan_machine(true, 1, Loan::NestedOwner, true);
    let source = arg(&mut vm, "Ω");
    for turn in 0..3 {
        let before = vm.state.heap.stats().clone();
        let out = vm
            .execute_function_with_args(FunctionId(0), &[source, Value::from_i64(0)])
            .unwrap();
        assert_eq!(out.try_as_i64(), Some(0xce));
        let stats = vm.state.heap.stats();
        assert_eq!(stats.total_allocs - before.total_allocs, 2);
        assert_eq!(
            stats.total_frees - before.total_frees,
            if turn == 0 { 1 } else { 2 }
        );
    }
}

#[test]
fn borrowed_char_receiver_exposes_a_later_view_in_the_same_slot() {
    for loan in [Loan::CharValue, Loan::CharBorrow] {
        let by_value = matches!(loan, Loan::CharValue);
        let mut vm = loan_machine(true, 1, loan, true);
        let source = arg(&mut vm, "Ωabcdef");
        for turn in 0..3 {
            let before = vm.state.heap.stats().total_frees;
            let out = vm
                .execute_function_with_args(FunctionId(0), &[source, Value::from_i64(0)])
                .unwrap();
            assert_eq!(out.try_as_i64(), Some(0xce));
            let release = turn > 0 && by_value;
            assert_eq!(
                vm.state.heap.stats().total_frees - before,
                u64::from(release),
                "turn {turn} by value {}",
                by_value
            );
        }
    }
}

#[test]
fn unrelated_uncached_call_does_not_revoke_a_generic_projection() {
    let mut vm = loan_machine(true, 1, Loan::LengthAndDisjointCall, true);
    let source = arg(&mut vm, "Ωabcdef");
    let before = vm.state.heap.stats().clone();
    let out = vm
        .execute_function_with_args(FunctionId(0), &[source, Value::from_i64(43)])
        .unwrap();
    assert_eq!(out.try_as_i64(), Some(43));
    assert_eq!(vm.state.heap.stats().total_allocs - before.total_allocs, 1);
    assert_eq!(vm.state.heap.stats().total_frees - before.total_frees, 1);
}

#[test]
fn suspending_a_nested_reader_exposes_both_owners() {
    use std::sync::{Arc, atomic::AtomicBool};
    use verum_vbc::interpreter::{InterpreterError, dispatch_loop_table};

    let mut vm = loan_machine(true, 1, Loan::NestedOwner, true);
    let args = [arg(&mut vm, "Ω"), Value::from_i64(0)];
    let start = vm.state.global_instruction_count;
    vm.execute_function_with_args(FunctionId(0), &args).unwrap();
    let steps = vm.state.global_instruction_count - start;
    // Stop just before the sibling's GetE, with GetE/Ret and the
    // producer's DropTyped/TryEnd/Ret still pending.
    vm.state.global_instruction_count = 255 - (steps - 5);
    vm.state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
    let before = vm.state.heap.stats().clone();
    assert!(matches!(
        vm.execute_function_with_args(FunctionId(0), &args),
        Err(InterpreterError::InstructionLimitExceeded {
            count: 256,
            limit: 0
        })
    ));
    let owners = [vm.state.registers.get(0, Reg(2)), vm.state.get_reg(Reg(1))];
    assert_ne!(owners[0].to_bits(), owners[1].to_bits());
    assert_eq!(vm.state.heap.stats().total_allocs - before.total_allocs, 2);
    vm.state.config.cancel_flag = None;
    assert_eq!(
        dispatch_loop_table(&mut vm.state).unwrap().try_as_i64(),
        Some(0xce)
    );
    assert_eq!(vm.state.heap.stats().total_frees, before.total_frees);
    for owner in owners {
        assert!(vm.state.heap.contains(owner.as_ptr()));
        assert_eq!(vm.state.read_text(owner).as_deref(), Some("Ω"));
    }
}

#[test]
fn inline_views_own_their_bytes_across_returns_and_register_reuse() {
    let code = [text(TextSubOpcode::AsBytes, 2, 0), I::Ret { value: Reg(2) }];
    for verified in [false, true] {
        let mut vm = machine(&code, borrowed(), verified);
        let mut views = List::new();
        for sample in ["a", "é", "☃", "abcde", "abcdef"] {
            let input = Value::from_small_string(sample).unwrap();
            let before = vm.state.heap.stats().total_allocs;
            let view = vm
                .execute_function_with_args(FunctionId(0), &[input, input])
                .unwrap();
            assert_eq!(vm.state.heap.stats().total_allocs - before, 1);
            views.push((sample, view));
        }
        for (sample, view) in views {
            let (ptr, len) = value_as_byte_slice(&view).unwrap();
            let payload = view
                .as_ptr::<u8>()
                .wrapping_add(std::mem::size_of::<verum_vbc::interpreter::ObjectHeader>());
            assert_eq!(ptr, payload.wrapping_add(16));
            assert_eq!(len as usize, sample.len());
            assert_eq!(
                vm.state.heap.get_object(payload).unwrap().size() as usize,
                16 + sample.len()
            );
            assert_eq!(vm.state.read_text(view).as_deref(), Some(sample));
        }
    }
}

#[path = "interpreter/byte_method_loans.rs"]
mod byte_method_loans;

#[path = "interpreter/byte_builder_loans.rs"]
mod byte_builder_loans;

#[path = "interpreter/byte_span_loans.rs"]
mod byte_span_loans;

#[path = "interpreter/byte_view_execution.rs"]
mod byte_view_execution;

#[path = "interpreter/byte_sum_loans.rs"]
mod byte_sum_loans;

const BOOL: TypeRef = TypeRef::Concrete(TypeId::BOOL);
const BYTE: TypeRef = TypeRef::Concrete(TypeId::U8);

// A fresh wire module, independent of a baked core or a particular
// function number. The scalar guards, short-circuit join, two calls
// through SliceLen and disjoint leaf model Text.is_char_boundary.
fn guarded_projection() -> [I; 29] {
    use verum_vbc::instruction::RegRange;
    let length = |slot| I::CallG {
        dst: Reg(5),
        func_id: 1,
        args: RegRange::new(Reg(slot), 1),
        type_args: vec![],
    };
    let cmp = |op, a, b| I::CmpI {
        op,
        dst: Reg(6),
        a: Reg(a),
        b: Reg(b),
    };
    [
        I::LoadI {
            dst: Reg(2),
            value: 0,
        },
        cmp(CompareOp::Lt, 1, 2),
        I::DropTyped {
            src: Reg(2),
            type_ref: INT,
        },
        I::JmpNot {
            cond: Reg(6),
            offset: 3,
        },
        I::LoadFalse { dst: Reg(6) },
        I::Ret { value: Reg(6) },
        text(TextSubOpcode::AsBytes, 2, 0),
        I::Mov {
            dst: Reg(3),
            src: Reg(2),
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
        length(4),
        cmp(CompareOp::Gt, 1, 5),
        I::JmpNot {
            cond: Reg(6),
            offset: 3,
        },
        I::LoadFalse { dst: Reg(6) },
        I::Ret { value: Reg(6) },
        I::LoadI {
            dst: Reg(6),
            value: 0,
        },
        cmp(CompareOp::Eq, 1, 6),
        I::JmpIf {
            cond: Reg(6),
            offset: 4,
        },
        I::Mov {
            dst: Reg(7),
            src: Reg(3),
        },
        length(7),
        cmp(CompareOp::Eq, 1, 5),
        I::JmpNot {
            cond: Reg(6),
            offset: 3,
        },
        I::LoadTrue { dst: Reg(6) },
        I::Ret { value: Reg(6) },
        I::GetE {
            dst: Reg(6),
            arr: Reg(3),
            idx: Reg(1),
        },
        I::CloneTyped {
            dst: Reg(5),
            src: Reg(6),
            type_ref: BYTE,
        },
        I::Mov {
            dst: Reg(6),
            src: Reg(5),
        },
        I::Call {
            dst: Reg(5),
            func_id: 2,
            args: RegRange::new(Reg(6), 1),
        },
        I::DropTyped {
            src: Reg(3),
            type_ref: borrowed(),
        },
        I::Ret { value: Reg(5) },
    ]
}

fn guarded_machine(verified: bool, code: &[I]) -> Interpreter {
    loan_machine_body(verified, 1, Loan::Boundary, true, code)
}

#[test]
fn guarded_projection_checks_untaken_paths_before_retiring_the_view() {
    let mut other_callee = guarded_projection();
    // Same arity, but this function accepts a slice and returns its length.
    let I::Call { func_id, .. } = &mut other_callee[26] else {
        unreachable!()
    };
    *func_id = 1;
    let mut other_operand = guarded_projection();
    // A clone hint alone cannot establish the source as a projected byte.
    let I::CloneTyped { src, .. } = &mut other_operand[24] else {
        unreachable!()
    };
    *src = Reg(1);
    for (body, expected_frees) in [
        (other_callee, 0),
        (other_operand, 0),
        (guarded_projection(), 3),
    ] {
        let mut vm = guarded_machine(true, &body);
        let source = arg(&mut vm, "ж");
        let before = vm.state.heap.stats().clone();
        for (position, answer) in [(-1, false), (0, true), (2, true), (3, false)] {
            let result = vm
                .execute_function_with_args(FunctionId(0), &[source, Value::from_i64(position)])
                .unwrap();
            assert_eq!(result.try_as_bool(), Some(answer));
        }
        let after = vm.state.heap.stats();
        assert_eq!(after.total_allocs - before.total_allocs, 3);
        assert_eq!(after.total_frees - before.total_frees, expected_frees);
    }
}

#[test]
fn guarded_projection_distinguishes_leading_and_continuation_bytes() {
    for verified in [false, true] {
        let mut vm = guarded_machine(verified, &guarded_projection());
        for sample in ["Aж", "A\0", "A😀"] {
            let source = arg(&mut vm, sample);
            for position in 1..sample.len() {
                let before = vm.state.heap.stats().clone();
                let result = vm
                    .execute_function_with_args(
                        FunctionId(0),
                        &[source, Value::from_i64(position as i64)],
                    )
                    .unwrap();
                assert_eq!(
                    result.try_as_bool(),
                    Some(sample.is_char_boundary(position))
                );
                let after = vm.state.heap.stats();
                assert_eq!(after.total_allocs - before.total_allocs, 1);
                assert_eq!(after.total_frees - before.total_frees, u64::from(verified));
            }
        }
    }
}

#[test]
fn guarded_projection_issues_twice_per_nested_entry_and_retires_only_proved_loans() {
    let mut steps = None;
    let mut closed = true;
    // Run the ordinary control first. Its positive slope distinguishes a
    // missed retirement from elision, implicit sweeping or skipped calls.
    for verified in [false, true] {
        for turns in [1_u64, 8] {
            let mut vm = guarded_machine(verified, &guarded_projection());
            let sample = "ж";
            let source = arg(&mut vm, sample);
            assert!(source.is_small_string());
            let descriptor = verum_common::layout::OBJECT_HEADER_SIZE + 16 + sample.len() as u64;
            let opening = vm.state.heap.stats().clone();
            let initial = vm.state.heap.allocated();
            let baseline = vm.state.shadow_mark();
            for turn in 1..=turns {
                let start = vm.state.global_instruction_count;
                let answer = vm
                    .execute_function_with_args(FunctionId(3), &[source])
                    .unwrap();
                assert_eq!(answer.try_as_bool(), Some(false));
                let delta = vm
                    .state
                    .global_instruction_count
                    .checked_sub(start)
                    .unwrap();
                assert!(delta > 0);
                assert_eq!(*steps.get_or_insert(delta), delta);
                let stats = vm.state.heap.stats();
                let issued = 2 * turn;
                let retired = stats.total_frees - opening.total_frees;
                let retained = issued.checked_sub(retired).unwrap();
                if verified {
                    closed &= retained == 0;
                } else {
                    assert_eq!(retired, 0);
                }
                assert_eq!(stats.total_allocs - opening.total_allocs, issued);
                assert_eq!(stats.total_bytes - opening.total_bytes, issued * descriptor);
                assert_eq!(stats.elided_allocs, opening.elided_allocs);
                assert_eq!(stats.collections, opening.collections);
                assert_eq!(
                    (
                        stats.cbgr_failures,
                        stats.generation_mismatches,
                        stats.epoch_violations
                    ),
                    (0, 0, 0)
                );
                let mark = vm.state.shadow_mark();
                let bytes = vm.state.heap.allocated().checked_sub(initial).unwrap();
                eprintln!(
                    "nested-view verified={verified} turns={turns} turn={turn} steps={delta} issued={issued} retired={} extra_bytes={bytes} unreachable={}",
                    stats.total_frees - opening.total_frees,
                    mark.unreachable_objects.len()
                );
                assert_eq!(bytes as u64, retained * descriptor);
                assert_eq!(mark.reachable_objects, baseline.reachable_objects);
                assert_eq!(
                    mark.unreachable_objects.len(),
                    baseline.unreachable_objects.len() + retained as usize
                );
                #[cfg(feature = "heap_census")]
                {
                    let census = vm.state.heap.census();
                    assert!(census.complete && census.dropped == 0 && census.mismatches == 0);
                    let mut pcs = List::new();
                    let mut freed = 0;
                    for row in &census.traffic {
                        if row.type_id != TypeId::BYTE_SLICE {
                            continue;
                        }
                        let origin = row.origin.expect("descriptor without a dispatch site");
                        assert_eq!(origin.function_id, FunctionId(0));
                        assert_eq!(origin.caller, Some(FunctionId(3)));
                        assert_eq!((row.objects, row.bytes), (turn, turn * descriptor));
                        assert!(row.retired_objects <= turn);
                        assert_eq!(row.retired_bytes, row.retired_objects * descriptor);
                        freed += row.retired_objects;
                        pcs.push((origin.pc, origin.return_pc.unwrap()));
                    }
                    assert_eq!(freed, retired);
                    assert_eq!(pcs.len(), 2);
                    assert_eq!(pcs[0].0, pcs[1].0);
                    assert_ne!(pcs[0].1, pcs[1].1);
                }
            }
        }
    }
    assert!(
        closed,
        "a verified guarded call left an unreachable byte descriptor"
    );
}

#[test]
fn guarded_resume_cannot_reclaim_an_exposed_optional_copy() {
    use verum_vbc::interpreter::{InterpreterError, dispatch_loop_table};

    let sample = "Aж\0heap-backed";
    let mut vm = guarded_machine(true, &guarded_projection());
    let source = arg(&mut vm, sample);
    assert!(source.is_regular_ptr());
    let args = [source, Value::from_i64(sample.len() as i64)];
    let start = vm.state.global_instruction_count;
    let frees = vm.state.heap.stats().total_frees;
    let result = vm.execute_function_with_args(FunctionId(0), &args).unwrap();
    assert_eq!(result.try_as_bool(), Some(true));
    assert_eq!(vm.state.heap.stats().total_frees, frees + 1);
    let steps = vm.state.global_instruction_count - start;
    assert!(steps > 1);

    // At index == len the right arm wrote r7 and the join is about to return.
    let before = vm.state.heap.stats().clone();
    let limit = vm.state.global_instruction_count + steps - 1;
    vm.state.config.max_instructions = limit;
    assert!(matches!(
        vm.execute_function_with_args(FunctionId(0), &args),
        Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1
    ));
    let exposed = vm.state.get_reg(Reg(7));
    assert!(exposed.is_regular_ptr());
    assert_eq!(exposed.to_bits(), vm.state.get_reg(Reg(2)).to_bits());
    assert_ne!(exposed.to_bits(), source.to_bits());
    assert!(vm.state.heap.contains(exposed.as_ptr()));
    assert!(vm.state.heap.contains(source.as_ptr()));
    assert_eq!(vm.state.read_text(exposed).as_deref(), Some(sample));

    // Unit is legal at this join via the left arm. Restoring that bit pattern
    // cannot undo exposure to the host, even with the same slot generation.
    vm.state.registers.set(0, Reg(7), Value::unit());
    vm.state.config.max_instructions = 0;
    assert_eq!(
        dispatch_loop_table(&mut vm.state).unwrap().try_as_bool(),
        Some(true)
    );
    assert_eq!(vm.state.heap.stats().total_frees, before.total_frees);
    assert!(vm.state.heap.contains(exposed.as_ptr()));

    // Fresh entries skip the copy, project a continuation byte, then take the
    // right arm again. Only the new descriptor is private on each visit.
    for index in [0, 2, sample.len()] {
        let before = vm.state.heap.stats().clone();
        let result = vm
            .execute_function_with_args(FunctionId(0), &[source, Value::from_i64(index as i64)])
            .unwrap();
        assert_eq!(result.try_as_bool(), Some(sample.is_char_boundary(index)));
        let after = vm.state.heap.stats();
        assert_eq!(after.total_allocs - before.total_allocs, 1);
        assert_eq!(after.total_frees - before.total_frees, 1);
        assert!(vm.state.heap.contains(exposed.as_ptr()));
        assert!(vm.state.heap.contains(source.as_ptr()));
        assert_eq!(vm.state.read_text(exposed).as_deref(), Some(sample));
        assert_eq!(vm.state.read_text(source).as_deref(), Some(sample));
    }
}
