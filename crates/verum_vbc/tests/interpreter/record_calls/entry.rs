use super::*;

// The record owns both arrays directly in this frame. Recycle the size,
// seed and builder registers across the two fills, as the compiler does.
const ENTRY_LENGTH: usize = 49;
const ENTRY_LAST: [f64; 2] = [3.25, -1.5];
const ENTRY_OWNER: Reg = Reg(6);
const ENTRY_RESULT: Reg = Reg(5);

// Both loans have a concrete ABI and a separate reference declaration.
// Only the escaping variant passes the actual field to another call.
fn entry_readers(m: &mut VbcModule, array: TypeRef, escape: Maybe<u32>) {
    let right = m
        .add_constant(crate::module::Constant::Float(ENTRY_LAST[1]))
        .0;
    let mut add = |name: &str, params: &[TypeRef], semantic, result, ops: &[I]| {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = FunctionId(m.functions.len() as u32);
        f.register_count = 8;
        f.return_type = result;
        for (name, ty) in ["input", "step"].into_iter().zip(params) {
            f.params.push(ParamDescriptor {
                name: m.intern_string(name),
                type_ref: ty.clone(),
                ..Default::default()
            });
        }
        f.semantic_params = semantic;
        f.bytecode_offset = m.bytecode.len() as u32;
        f.bytecode_length = encode_instructions_with_fixup(ops, &mut m.bytecode) as u32;
        m.add_function(f)
    };
    let last = || I::LoadI {
        dst: Reg(2),
        value: (ENTRY_LENGTH - 1) as i64,
    };
    let field = |field_idx| I::GetF {
        dst: Reg(3),
        obj: Reg(0),
        field_idx,
    };
    let read = |dst| I::GetE {
        dst,
        arr: Reg(3),
        idx: Reg(2),
    };
    let store = |arr, value| I::SetE {
        arr,
        idx: Reg(2),
        value,
    };
    let owner = TypeRef::Concrete(OWNER);
    let writer = TypeRef::reference(owner.clone(), Mutability::Mutable, CbgrTier::Tier0);
    // Reuse the original registers after both moves. Take the projections
    // in reverse order so proving the second store crosses the first one
    // independently of the order in which their field loans were found.
    add(
        "advance",
        &[owner.clone(), FLOAT],
        Some(List::from_iter([Some(writer), None])),
        FLOAT,
        &[
            last(),
            field(0),
            read(Reg(4)),
            I::BinaryF {
                op: BinaryFloatOp::Add,
                dst: Reg(4),
                a: Reg(4),
                b: Reg(1),
            },
            I::Mov {
                dst: Reg(5),
                src: Reg(4),
            },
            I::LoadK {
                dst: Reg(4),
                const_id: right,
            },
            I::LoadF {
                dst: Reg(6),
                value: 0.0,
            },
            I::BinaryF {
                op: BinaryFloatOp::Add,
                dst: Reg(6),
                a: Reg(4),
                b: Reg(6),
            },
            I::Mov {
                dst: Reg(7),
                src: Reg(6),
            },
            I::GetF {
                dst: Reg(6),
                obj: Reg(0),
                field_idx: 1,
            },
            field(0),
            store(Reg(3), Reg(5)),
            store(Reg(6), Reg(7)),
            I::Ret { value: Reg(5) },
        ],
    );
    let semantic = Some(List::from_iter([Some(shared())]));
    if let Some(index) = escape {
        add(
            "publish_field",
            &[owner],
            semantic,
            array.clone(),
            &[
                field(index),
                I::Call {
                    dst: Reg(4),
                    func_id: 3,
                    args: RegRange::new(Reg(3), 1),
                },
                I::Ret { value: Reg(4) },
            ],
        );
        add(
            "export_field",
            &[array.clone()],
            None,
            array,
            &[I::Ret { value: Reg(0) }],
        );
    } else {
        add(
            "difference",
            &[owner],
            semantic,
            FLOAT,
            &[
                last(),
                field(0),
                read(Reg(4)),
                field(1),
                read(Reg(5)),
                I::BinaryF {
                    op: BinaryFloatOp::Sub,
                    dst: Reg(4),
                    a: Reg(4),
                    b: Reg(5),
                },
                I::Ret { value: Reg(4) },
            ],
        );
    }
    let mut loans = RecordReaders::default();
    assert!(loans.add(m, PRODUCER, Reg(0), OWNER, true).is_some());
    assert_eq!(loans.field_stores(), FieldStores::Possible);
    assert_eq!(
        loans.add(m, READER, Reg(0), OWNER, false).is_some(),
        escape.is_none()
    );
}

fn record_entry_image(escape: Maybe<u32>, calls: bool) -> List<u8> {
    let mut m = VbcModule::new("record_entry".into());
    let array = TypeRef::Array {
        element: Heap::new(FLOAT),
        length: ENTRY_LENGTH as u64,
    };
    let mut row = TypeDescriptor {
        id: OWNER,
        kind: TypeKind::Record,
        name: m.intern_string("Pair"),
        ..Default::default()
    };
    let zero = m.add_constant(crate::module::Constant::Float(0.0)).0;
    let mut ops = List::from_iter([I::New {
        dst: Reg(0),
        type_id: OWNER.0,
        field_count: 2,
    }]);
    for (field_idx, name, size, list, counter, seed) in [
        (0, "left", Reg(1), Reg(2), Reg(3), Reg(4)),
        (1, "right", Reg(2), Reg(3), Reg(4), Reg(1)),
    ] {
        row.fields.push(FieldDescriptor {
            name: m.intern_string(name),
            offset: field_idx * size_of::<Value>() as u32,
            type_ref: array.clone(),
            declaration_type: Some(array.clone()),
            ..Default::default()
        });
        ops.extend([
            I::LoadI {
                dst: size,
                value: ENTRY_LENGTH as i64,
            },
            I::NewList {
                dst: list,
                capacity_hint: 0,
            },
            I::LoadK {
                dst: counter,
                const_id: zero,
            },
            I::Mov {
                dst: seed,
                src: counter,
            },
            I::LoadI {
                dst: counter,
                value: 0,
            },
            I::CmpI {
                op: CompareOp::Lt,
                dst: Reg(5),
                a: counter,
                b: size,
            },
            I::JmpNot {
                cond: Reg(5),
                offset: 5,
            },
            I::CloneTyped {
                dst: Reg(5),
                src: seed,
                type_ref: FLOAT,
            },
            I::ListPush { list, val: Reg(5) },
            I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: counter,
                src: counter,
            },
            I::Jmp { offset: -5 },
            I::DropTyped {
                src: seed,
                type_ref: FLOAT,
            },
            I::SetF {
                obj: Reg(0),
                field_idx,
                value: list,
            },
        ]);
    }
    m.types.push(row);
    ops.push(I::Mov {
        dst: ENTRY_OWNER,
        src: Reg(0),
    });
    let guard = ops.len();
    ops.push(I::TryBegin { handler_offset: 0 });
    if calls {
        let loan = I::Mov {
            dst: Reg(7),
            src: ENTRY_RESULT,
        };
        ops.extend([
            I::LoadF {
                dst: Reg(4),
                value: ENTRY_LAST[0],
            },
            I::RefLocal {
                dst: ENTRY_RESULT,
                src: ENTRY_OWNER,
            },
            loan.clone(),
            I::Mov {
                dst: Reg(8),
                src: Reg(4),
            },
            I::Call {
                dst: ENTRY_RESULT,
                func_id: PRODUCER.0,
                args: RegRange::new(Reg(7), 2),
            },
            I::Ref {
                dst: ENTRY_RESULT,
                src: ENTRY_OWNER,
            },
            loan,
            I::Call {
                dst: ENTRY_RESULT,
                func_id: READER.0,
                args: RegRange::new(Reg(7), 1),
            },
        ]);
    } else {
        ops.push(I::LoadI {
            dst: Reg(3),
            value: (ENTRY_LENGTH - 1) as i64,
        });
        let project = |field_idx| I::GetF {
            dst: ENTRY_RESULT,
            obj: ENTRY_OWNER,
            field_idx,
        };
        for (i, value) in ENTRY_LAST.into_iter().enumerate() {
            ops.extend([
                I::LoadF { dst: Reg(4), value },
                project(i as u32),
                I::SetE {
                    arr: ENTRY_RESULT,
                    idx: Reg(3),
                    value: Reg(4),
                },
            ]);
        }
        ops.extend([
            project(0),
            I::GetE {
                dst: Reg(1),
                arr: ENTRY_RESULT,
                idx: Reg(3),
            },
            project(1),
            I::GetE {
                dst: Reg(2),
                arr: ENTRY_RESULT,
                idx: Reg(3),
            },
            I::BinaryF {
                op: BinaryFloatOp::Sub,
                dst: Reg(4),
                a: Reg(1),
                b: Reg(2),
            },
            escape.map_or(I::LoadUnit { dst: ENTRY_RESULT }, project),
        ]);
    }
    let drop = I::DropTyped {
        src: ENTRY_OWNER,
        type_ref: TypeRef::Concrete(OWNER),
    };
    ops.extend([drop.clone(), I::TryEnd, I::Jmp { offset: 3 }]);
    let handler_offset = (ops.len() - guard) as i32;
    ops[guard] = I::TryBegin { handler_offset };
    ops.extend([
        drop,
        I::RethrowException,
        I::Ret {
            value: if calls || escape.is_some() {
                ENTRY_RESULT
            } else {
                Reg(4)
            },
        },
    ]);
    let mut f = FunctionDescriptor::new(m.intern_string("entry"));
    f.id = CALLER;
    f.register_count = if calls { 9 } else { 7 };
    f.return_type = if escape.is_some() {
        array.clone()
    } else {
        FLOAT
    };
    f.bytecode_length = encode_instructions_with_fixup(&ops, &mut m.bytecode) as u32;
    m.add_function(f);
    if calls {
        entry_readers(&mut m, array, escape);
    }
    m.finalize_header();
    m.typed_facts = crate::typed_facts::TypedExecutionFacts::derive_for_module(&m);
    crate::serialize::serialize_interpreter_cache(&mut m).unwrap()
}

fn record_entry_vm(bytes: &[u8], jit_policy: crate::jit::JitPolicy) -> Interpreter {
    let mut image = InterpreterImage::decode_cache(bytes).unwrap();
    image.prepare_dispatch();
    image
        .instantiate(InterpreterConfig {
            jit_policy,
            max_instructions: 0,
            timeout_ms: 0,
            count_instructions: false,
            ..Default::default()
        })
        .unwrap()
}

// Resolve exact heap membership before inspecting a potentially lost alias.
fn live_entry_object(vm: &Interpreter, value: Value) -> crate::interpreter::Object {
    assert!(value.is_regular_ptr());
    let data = value
        .as_ptr::<u8>()
        .wrapping_add(crate::interpreter::OBJECT_HEADER_SIZE);
    vm.state
        .heap
        .get_object(data)
        .expect("lost live allocation")
}

fn entry_word(bytes: &[u8], index: usize) -> Value {
    let start = index * size_of::<Value>();
    Value::from_bits(u64::from_ne_bytes(
        bytes[start..start + 8].try_into().unwrap(),
    ))
}

type FieldIdentity = (u32, u16, u64, u32, u16);

fn live_entry_field(vm: &Interpreter, list: Value, index: usize) -> FieldIdentity {
    let owner = live_entry_object(vm, list);
    assert_eq!(owner.type_id(), TypeId::LIST);
    assert_eq!(
        entry_word(owner.data_slice(), 0).try_as_i64(),
        Some(ENTRY_LENGTH as i64)
    );
    let link = entry_word(owner.data_slice(), 2);
    let backing = live_entry_object(vm, link);
    for i in 0..ENTRY_LENGTH {
        let expected = if i + 1 == ENTRY_LENGTH {
            ENTRY_LAST[index]
        } else {
            0.0
        };
        assert_eq!(
            entry_word(backing.data_slice(), i).to_bits(),
            Value::from_f64(expected).to_bits()
        );
    }
    (
        owner.generation(),
        owner.epoch(),
        link.to_bits(),
        backing.generation(),
        backing.epoch(),
    )
}

fn private_entry(vm: &mut Interpreter) {
    let heap = &vm.state.heap;
    let baseline = (heap.object_count(), heap.allocated());
    let before = heap.stats().clone();
    assert_eq!(vm.execute_function(CALLER).unwrap().as_f64(), 4.75);
    assert!(vm.state.call_stack.is_empty());
    let heap = &vm.state.heap;
    assert_eq!((heap.object_count(), heap.allocated()), baseline);
    let issued = heap.stats().total_allocs - before.total_allocs;
    assert!(issued >= 5);
    assert_eq!(heap.stats().total_frees - before.total_frees, issued);
}

#[test]
fn repeated_entry_retires_private_fields() {
    use crate::jit::JitPolicy;
    for calls in [false, true] {
        let bytes = record_entry_image(None, calls);
        for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
            let mut vm = record_entry_vm(&bytes, policy);
            for _ in 0..3 {
                private_entry(&mut vm);
            }
        }
    }
}

#[test]
fn repeated_entry_preserves_escaped_fields() {
    use crate::jit::JitPolicy;
    for (index, calls) in [(0, false), (1, false), (1, true)] {
        let bytes = record_entry_image(Some(index as u32), calls);
        for policy in [JitPolicy::Disabled, JitPolicy::AllowNative] {
            let mut vm = record_entry_vm(&bytes, policy);
            let mut aliases: List<(Value, FieldIdentity)> = List::new();
            for _ in 0..3 {
                let result = vm.execute_function(CALLER).unwrap();
                assert!(vm.state.call_stack.is_empty());
                let identity = live_entry_field(&vm, result, index);
                for &(prior, old) in &aliases {
                    assert_ne!(result.to_bits(), prior.to_bits());
                    assert_ne!(identity.2, old.2);
                    assert_eq!(live_entry_field(&vm, prior, index), old);
                }
                aliases.push((result, identity));
            }
        }
    }
}

#[test]
fn repeated_entry_interrupt_revokes_both_fields_before_drop() {
    use crate::interpreter::{InterpreterError, dispatch_loop_table};
    let mut vm = record_entry_vm(
        &record_entry_image(None, false),
        crate::jit::JitPolicy::Disabled,
    );
    // Stop at the ordinary DropTyped, before the final DropTyped/TryEnd/Jmp/Ret.
    let start = vm.state.global_instruction_count;
    private_entry(&mut vm);
    let charged = vm.state.global_instruction_count - start;
    let limit = vm.state.global_instruction_count + charged - 4;
    vm.state.config.max_instructions = limit;
    assert!(matches!(
        vm.execute_function(CALLER),
        Err(InterpreterError::InstructionLimitExceeded { count, limit: reported })
            if reported == limit && count == limit + 1
    ));
    let frame = vm.state.call_stack.current().unwrap();
    assert_eq!(frame.function, CALLER);
    let mut pc = frame.pc as usize;
    assert_eq!(
        decode_instruction(&vm.state.module.bytecode, &mut pc).unwrap(),
        I::DropTyped {
            src: ENTRY_OWNER,
            type_ref: TypeRef::Concrete(OWNER)
        }
    );
    let row = live_entry_object(&vm, vm.state.get_reg(ENTRY_OWNER));
    assert_eq!(row.type_id(), OWNER);
    let aliases = [0, 1].map(|i| {
        let value = entry_word(row.data_slice(), i);
        (value, live_entry_field(&vm, value, i))
    });
    vm.state.config.max_instructions = 0;
    assert_eq!(dispatch_loop_table(&mut vm.state).unwrap().as_f64(), 4.75);
    assert!(vm.state.call_stack.is_empty());
    for (i, (value, identity)) in aliases.iter().enumerate() {
        assert_eq!(live_entry_field(&vm, *value, i), *identity);
    }
    // The next fresh entry can retire its own allocations, never the exposed pair.
    private_entry(&mut vm);
    for (i, (value, identity)) in aliases.iter().enumerate() {
        assert_eq!(live_entry_field(&vm, *value, i), *identity);
    }
}

#[test]
fn local_fields_require_single_assignment_and_confined_projection_on_every_edge() {
    let image = InterpreterImage::decode_cache(&record_entry_image(None, false)).unwrap();
    let mut m = image.module().as_ref().clone();
    let mut ops = crate::bytecode::decode_relocatable(&m.bytecode).unwrap();
    let start = ops
        .iter()
        .position(|i| matches!(i, I::TryBegin { .. }))
        .unwrap();
    ops.truncate(start);
    let drop = I::DropTyped {
        src: ENTRY_OWNER,
        type_ref: TypeRef::Concrete(OWNER),
    };
    // Keep the actual two fills and binding. The three Nops isolate a
    // pre-existing reference, an untaken edge and an exceptional edge.
    ops.extend([
        I::LoadI {
            dst: Reg(4),
            value: 0,
        },
        I::LoadFalse { dst: Reg(1) },
        I::Nop,
        I::TryBegin { handler_offset: 9 },
        I::GetF {
            obj: ENTRY_OWNER,
            field_idx: 0,
            dst: ENTRY_RESULT,
        },
        I::GetE {
            arr: ENTRY_RESULT,
            idx: Reg(4),
            dst: Reg(4),
        },
        I::JmpNot {
            cond: Reg(1),
            offset: 2,
        },
        I::Nop,
        I::LoadUnit { dst: ENTRY_RESULT },
        drop.clone(),
        I::TryEnd,
        I::Ret { value: Reg(4) },
        I::Nop,
        drop,
        I::RethrowException,
    ]);
    let mut accepts = |body: &[I]| {
        m.bytecode.clear();
        let len = encode_instructions_with_fixup(body, &mut m.bytecode);
        m.functions[CALLER.0 as usize].bytecode_length = len as u32;
        let f = m.get_function(CALLER).unwrap();
        assert_eq!(f.bytecode_offset, 0);
        // A malformed control target or unsupported opcode is not a
        // test of confinement. Require the ordinary wire decoder first.
        Body::read_with(&m, f, Vocabulary::RecordCaller, None).unwrap();
        let mut resume = 0;
        decode_instruction(&m.bytecode, &mut resume).unwrap();
        RecordPlan::prove_local(&m, CALLER, resume as u32, Reg(0), OWNER, 2).is_some()
    };
    assert!(accepts(&ops));
    // Repeat a complete independent fill, keeping both required fields.
    // Merely redirecting the second SetF would leave a field missing.
    let first = ops
        .iter()
        .position(|i| matches!(i, I::SetF { .. }))
        .unwrap();
    let mut duplicate = ops.clone();
    duplicate.splice(1..1, ops[1..=first].iter().cloned());
    assert!(!accepts(&duplicate), "replaced field");

    let copy = I::Mov {
        src: ENTRY_RESULT,
        dst: Reg(2),
    };
    let borrow = I::Ref {
        src: ENTRY_RESULT,
        dst: Reg(2),
    };
    for (at, op, edge) in [
        (2, borrow, "outstanding reference to the projection slot"),
        (7, copy.clone(), "cold branch"),
        (12, copy, "handler"),
    ] {
        assert_eq!(ops[start + at], I::Nop);
        ops[start + at] = op;
        assert!(!accepts(&ops), "{edge}");
        ops[start + at] = I::Nop;
    }
}
