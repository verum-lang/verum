//! Observable rights on array storage across replacement and typed cleanup.
//! A dead register alone cannot identify the lifetime of the backing.
use std::sync::atomic::AtomicBool;
use verum_common::List;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef, Value, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{CompareOp, MemSubOpcode as Mem, RegRange, UnaryIntOp},
    interpreter::{
        CbgrTarget, CbgrViolationKind, DebugControl, DebugRunOutcome, Heap, Interpreter,
        InterpreterConfig, InterpreterError, InterpreterImage, OBJECT_HEADER_SIZE,
        dispatch_loop_debug, dispatch_loop_table,
    },
    module::ParamDescriptor,
    serialize::serialize_module,
    types::{CbgrTier, Mutability},
};

const ID: FunctionId = FunctionId(0);
const ARRAY: Reg = Reg(1);

#[path = "array_owner_observations/confined_alias.rs"]
mod confined_alias;
#[path = "array_owner_observations/filled_resume.rs"]
mod filled_resume;
#[path = "array_owner_observations/overwritten.rs"]
mod overwritten;
#[path = "array_owner_observations/returned_reads.rs"]
mod returned_reads;
#[path = "array_owner_observations/seed_pair.rs"]
mod seed_pair;
#[path = "array_owner_observations/seed_plans.rs"]
mod seed_plans;

fn array_type() -> TypeRef {
    TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::INT)),
        length: 2,
    }
}

fn machines(ops: &[I], result: TypeId) -> [Interpreter; 3] {
    machines_with_registers(ops, result, 6)
}

fn machines_with_registers(ops: &[I], result: TypeId, registers: u16) -> [Interpreter; 3] {
    let mut m = VbcModule::new("owners".into());
    let mut f = FunctionDescriptor::new(m.intern_string("observe"));
    f.id = ID;
    f.register_count = registers;
    f.return_type = TypeRef::Concrete(result);
    f.bytecode_length = encode_instructions_with_fixup(ops, &mut m.bytecode) as u32;
    m.add_function(f);
    module_machines(m)
}

fn module_machines(mut m: VbcModule) -> [Interpreter; 3] {
    m.header.function_table_count = m.functions.len() as u32;
    let wire = serialize_module(&m).unwrap();
    [
        // Assembly validates operands, but only the two image paths below
        // establish one verified execution view for early retirement.
        Interpreter::try_new_validated(m.clone().into()).unwrap(),
        InterpreterImage::from_linked(m.into())
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap(),
        InterpreterImage::decode(&wire)
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap(),
    ]
}

fn pair(packed: bool) -> List<I> {
    let mut v = List::from(vec![
        I::LoadI {
            dst: Reg(0),
            value: 2,
        },
        I::LoadI {
            dst: Reg(2),
            value: 73,
        },
    ]);
    if packed {
        v.push(I::MemExtended {
            sub_op: Mem::NewTypedArray.to_byte(),
            operands: vec![1, 0, 8, 2],
        });
    } else {
        v.push(I::NewList {
            dst: ARRAY,
            capacity_hint: 2,
        });
        for _ in 0..2 {
            v.push(I::ListPush {
                list: ARRAY,
                val: Reg(2),
            });
        }
    }
    v.push(I::LoadI {
        dst: Reg(0),
        value: 0,
    });
    v
}

#[test]
fn exported_list_backing_preserves_the_original_values_across_replacement() {
    let mut v = pair(false);
    v.push(I::GetF {
        dst: Reg(5),
        obj: ARRAY,
        field_idx: 2,
    });
    v.push(I::LoadI {
        dst: Reg(2),
        value: 91,
    });
    v.push(I::ListPush {
        list: ARRAY,
        val: Reg(2),
    });
    // Overwrite the new first element. The exported address still names
    // the original payload after the owning list moves to its larger buffer.
    v.push(I::SetE {
        arr: ARRAY,
        idx: Reg(0),
        value: Reg(2),
    });
    v.push(I::Ret { value: Reg(5) });
    for mut vm in machines(&v, TypeId::INT) {
        let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
        let original = vm
            .state
            .heap
            .get_object(data)
            .expect("live exported storage");
        assert_eq!(original.size() as usize, 2 * size_of::<Value>());
        for slot in original.data_slice().chunks_exact(size_of::<Value>()) {
            assert_eq!(slot, Value::from_i64(73).to_bits().to_ne_bytes());
        }
    }
}

#[test]
fn packed_broadcast_preserves_raw_seed_bits_across_calls_and_images() {
    for (format, kind) in [
        (0, TypeId::U8),
        (1, TypeId::U8),
        (2, TypeId::U16),
        (4, TypeId::U32),
        (8, TypeId::U64),
        (0x84, TypeId::F32),
        (0x88, TypeId::F64),
    ] {
        // Use the byte producer for 0, and every valid typed format otherwise.
        let width = (format & 0x7f).max(1);
        let (allocate, expose) = if format == 0 {
            (
                I::MemExtended { sub_op: Mem::NewByteArray.to_byte(), operands: vec![1, 2, 0] },
                I::MemExtended {
                    sub_op: Mem::ByteArrayElementAddr.to_byte(),
                    operands: vec![5, 1, 2],
                },
            )
        } else {
            (
                I::MemExtended {
                    sub_op: Mem::NewTypedArray.to_byte(),
                    operands: vec![1, 2, format, 0],
                },
                I::MemExtended {
                    sub_op: Mem::TypedArrayElementAddr.to_byte(),
                    operands: vec![5, 1, 2, width],
                },
            )
        };
        let mut module = VbcModule::new("packed_seed".into());
        let mut f = FunctionDescriptor::new(module.intern_string("seed"));
        f.id = ID;
        f.register_count = 6;
        f.params.push(ParamDescriptor {
            name: module.intern_string("bits"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
        f.return_type = TypeRef::Concrete(TypeId::PTR);
        let ops = [
            I::LoadI { dst: Reg(2), value: 5 },
            allocate,
            I::LoadI { dst: Reg(2), value: 0 },
            expose,
            I::Ret { value: Reg(5) },
        ];
        f.bytecode_length = encode_instructions_with_fixup(&ops, &mut module.bytecode) as u32;
        module.add_function(f);
        for mut vm in module_machines(module) {
            for seed in [-0x10203i64, 0, i64::from(i32::MIN), 0] {
                let before = vm.state.heap.stats().total_allocs;
                let address = vm.execute_function_with_args(ID, &[Value::from_i64(seed)]).unwrap();
                let object = vm.state.heap.get_object(address.as_ptr()).unwrap();
                assert_eq!(vm.state.heap.stats().total_allocs, before + 1);
                assert_eq!(object.type_id(), kind);
                assert_eq!(object.size(), 5 * u32::from(width));
                for lane in object.data_slice().chunks_exact(usize::from(width)) {
                    match width {
                        1 => assert_eq!(lane, (seed as u8).to_ne_bytes()),
                        2 => assert_eq!(lane, (seed as u16).to_ne_bytes()),
                        4 => assert_eq!(lane, (seed as u32).to_ne_bytes()),
                        8 => assert_eq!(lane, seed.to_ne_bytes()),
                        _ => unreachable!(),
                    }
                }
            }
        }
    }
}

#[test]
fn refused_packed_broadcast_leaves_no_allocation() {
    for bytes in [false, true] {
        let allocate = if bytes {
            I::MemExtended { sub_op: Mem::NewByteArray.to_byte(), operands: vec![1, 2, 0] }
        } else {
            I::MemExtended { sub_op: Mem::NewTypedArray.to_byte(), operands: vec![1, 2, 0x88, 0] }
        };
        let ops = [
            I::LoadI { dst: Reg(0), value: 7 },
            I::LoadI { dst: Reg(2), value: -1 },
            allocate,
            I::Ret { value: Reg(0) },
        ];
        for mut vm in machines(&ops, TypeId::INT) {
            let before = vm.state.heap.stats().total_allocs;
            let error = vm.execute_function(ID).unwrap_err();
            if bytes {
                assert!(matches!(
                    error,
                    InterpreterError::OutOfMemory { requested: usize::MAX, .. }
                ));
            } else {
                assert!(matches!(error, InterpreterError::InvalidOperand { .. }));
            }
            assert_eq!(vm.state.heap.stats().total_allocs, before);
        }
    }
}

#[test]
fn a_packed_element_address_is_an_escape_even_without_an_extra_owner_register() {
    let mut v = pair(true);
    v.push(I::MemExtended {
        sub_op: Mem::TypedArrayElementAddr.to_byte(),
        operands: vec![5, 1, 0, 8],
    });
    v.push(I::DropTyped {
        src: ARRAY,
        type_ref: array_type(),
    });
    v.push(I::Ret { value: Reg(5) });
    for mut vm in machines(&v, TypeId::PTR) {
        let address = vm.execute_function(ID).unwrap();
        assert!(address.is_regular_ptr());
        let old = vm
            .state
            .heap
            .get_object(address.as_ptr())
            .expect("live element zero");
        assert_eq!(old.type_id(), TypeId::U64);
        assert_eq!(
            old.data_slice(),
            [73u64.to_ne_bytes(), 73u64.to_ne_bytes()].concat()
        );
    }
}

#[test]
fn retirement_only_invalidates_the_reference_to_the_consumed_slot() {
    for packed in [false, true] {
        for same in [false, true] {
            let mut v = pair(packed);
            v.push(I::Mov {
                dst: Reg(3),
                src: ARRAY,
            });
            v.push(I::Ref {
                dst: Reg(4),
                src: if same { Reg(3) } else { ARRAY },
            });
            v.push(I::DropTyped {
                src: Reg(3),
                type_ref: array_type(),
            });
            v.push(I::ChkRef { ref_reg: Reg(4) });
            v.push(I::GetE {
                dst: Reg(5),
                arr: Reg(4),
                idx: Reg(0),
            });
            v.push(I::Ret { value: Reg(5) });
            for mut vm in machines(&v, TypeId::INT) {
                let observed = vm.execute_function(ID);
                if same {
                    assert!(
                        matches!(observed,Err(InterpreterError::CbgrPanic{failure,..})
                        if failure.kind==CbgrViolationKind::GenerationMismatch &&
                        matches!(failure.target,CbgrTarget::Register(3)))
                    );
                } else {
                    assert_eq!(observed.unwrap().try_as_i64(), Some(73));
                }
            }
        }
    }
}

#[test]
fn typed_copy_remains_independent_after_update_and_cleanup() {
    for packed in [false, true] {
        let mut v = pair(packed);
        v.push(I::CloneTyped {
            dst: Reg(3),
            src: ARRAY,
            type_ref: array_type(),
        });
        v.push(I::LoadI {
            dst: Reg(2),
            value: 19,
        });
        v.push(I::SetE {
            arr: ARRAY,
            idx: Reg(0),
            value: Reg(2),
        });
        v.push(I::GetE {
            dst: Reg(4),
            arr: ARRAY,
            idx: Reg(0),
        });
        v.push(I::DropTyped {
            src: ARRAY,
            type_ref: array_type(),
        });
        v.push(I::GetE {
            dst: Reg(5),
            arr: Reg(3),
            idx: Reg(0),
        });
        v.push(I::DropTyped {
            src: Reg(3),
            type_ref: array_type(),
        });
        v.push(I::BinaryI {
            op: verum_vbc::instruction::BinaryIntOp::Sub,
            dst: Reg(5),
            a: Reg(5),
            b: Reg(4),
        });
        v.push(I::Ret { value: Reg(5) });
        for mut vm in machines(&v, TypeId::INT) {
            assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(54));
        }
    }
}

fn repeated() -> List<I> {
    repeat_ops(9, 2)
}

fn repeat_ops(count: i64, capacity_hint: u16) -> List<I> {
    List::from(vec![
        I::LoadI {
            dst: Reg(0),
            value: count,
        },
        I::NewList {
            dst: ARRAY,
            capacity_hint,
        },
        I::LoadI {
            dst: Reg(4),
            value: 73,
        },
        I::Mov {
            dst: Reg(2),
            src: Reg(4),
        },
        I::LoadI {
            dst: Reg(3),
            value: 0,
        },
        I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(4),
            a: Reg(3),
            b: Reg(0),
        },
        I::JmpNot {
            cond: Reg(4),
            offset: 5,
        },
        I::CloneTyped {
            dst: Reg(4),
            src: Reg(2),
            type_ref: TypeRef::Concrete(TypeId::INT),
        },
        I::ListPush {
            list: ARRAY,
            val: Reg(4),
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(3),
            src: Reg(3),
        },
        I::Jmp { offset: -5 },
        I::GetF {
            dst: Reg(5),
            obj: ARRAY,
            field_idx: 2,
        },
        I::Ret { value: Reg(5) },
    ])
}

fn assert_contents(vm: &Interpreter, data: *mut u8, capacity: usize, count: usize) {
    let buffer = vm.state.heap.get_object(data).expect("live list data");
    assert_eq!(buffer.size() as usize, capacity * size_of::<Value>());
    for slot in buffer
        .data_slice()
        .chunks_exact(size_of::<Value>())
        .take(count)
    {
        assert_eq!(slot, Value::from_i64(73).to_bits().to_ne_bytes());
    }
}

fn observe_backing(vm: &Interpreter, expected_len: i64) -> *mut u8 {
    backing_of(vm, vm.state.get_reg(ARRAY), expected_len)
}

fn backing_of(vm: &Interpreter, array: Value, expected_len: i64) -> *mut u8 {
    let owner = array.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE);
    let header = vm.state.heap.get_object(owner).unwrap();
    let bytes = header.data_slice();
    let len = Value::from_bits(u64::from_ne_bytes(bytes[..8].try_into().unwrap()));
    assert_eq!(len.try_as_i64(), Some(expected_len));
    Value::from_bits(u64::from_ne_bytes(bytes[16..24].try_into().unwrap()))
        .as_ptr::<u8>()
        .wrapping_add(OBJECT_HEADER_SIZE)
}

#[test]
fn private_growth_preserves_charges_and_only_retires_superseded_storage() {
    let mut straight = pair(false);
    for _ in 2..9 {
        straight.push(I::ListPush {
            list: ARRAY,
            val: Reg(2),
        });
    }
    straight.extend([
        I::GetF {
            dst: Reg(5),
            obj: ARRAY,
            field_idx: 2,
        },
        I::Ret { value: Reg(5) },
    ]);
    for (ops, steps) in [(repeated(), 63), (straight, 15)] {
        for (index, mut vm) in machines(&ops, TypeId::INT).into_iter().enumerate() {
            let mut previous = None;
            for counted in [false, true] {
                vm.state.config.count_instructions = counted;
                let before = vm.state.heap.stats().clone();
                let live = vm.state.heap.allocated();
                let start = vm.state.global_instruction_count;
                let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
                assert_contents(&vm, data, 16, 9);
                if let Some(old) = previous {
                    assert_contents(&vm, old, 16, 9);
                }
                previous = Some(data);
                let heap = &vm.state.heap;
                let charged = 5 * OBJECT_HEADER_SIZE + (3 + 2 + 4 + 8 + 16) * size_of::<Value>();
                let retained = if index == 0 {
                    charged
                } else {
                    2 * OBJECT_HEADER_SIZE + 19 * size_of::<Value>()
                };
                assert_eq!(heap.stats().total_allocs - before.total_allocs, 5);
                assert_eq!(
                    heap.stats().total_bytes - before.total_bytes,
                    charged as u64
                );
                assert_eq!(
                    heap.stats().total_frees - before.total_frees,
                    if index == 0 { 0 } else { 3 }
                );
                assert_eq!(heap.allocated() - live, retained);
                assert_eq!(vm.state.global_instruction_count - start, steps);
            }
        }
    }
}

#[test]
fn a_counted_float_fill_charges_the_geometric_peak_and_final_generation() {
    let mut ops = repeat_ops(49, 0);
    ops[2] = I::LoadF {
        dst: Reg(4),
        value: -0.0,
    };
    ops[7] = I::CloneTyped {
        dst: Reg(4),
        src: Reg(2),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
    };
    // On the last ordinary push that grows the array, its owner and
    // both 32- and 64-slot buffers must be accounted simultaneously.
    let peak = 3 * OBJECT_HEADER_SIZE + (3 + 32 + 64) * size_of::<Value>();
    let charged = peak + OBJECT_HEADER_SIZE + 16 * size_of::<Value>();
    for (threshold, counted) in [(peak, false), (peak - 1, false), (peak, true)] {
        let mut baseline = None;
        for (index, mut vm) in machines(&ops, TypeId::INT).into_iter().enumerate() {
            vm.state.config.count_instructions = counted;
            vm.state.heap = Heap::with_threshold(threshold);
            let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
            let heap = &vm.state.heap;
            let backing = heap.get_object(data).unwrap();
            assert_eq!(
                *baseline.get_or_insert(backing.generation()),
                backing.generation()
            );
            assert_eq!(backing.type_id(), TypeId::UNIT);
            assert_eq!(backing.size() as usize, 64 * size_of::<Value>());
            for (i, slot) in backing
                .data_slice()
                .chunks_exact(size_of::<Value>())
                .enumerate()
            {
                let expected = if i < 49 {
                    Value::from_f64(-0.0).to_bits()
                } else {
                    0
                };
                assert_eq!(slot, expected.to_ne_bytes());
            }
            let stats = heap.stats();
            let filled = index != 0 && !counted && threshold >= peak;
            assert_eq!(stats.total_allocs, 4);
            assert_eq!(stats.total_bytes, charged as u64);
            assert_eq!(stats.peak_bytes, if index == 0 { charged } else { peak });
            assert_eq!(stats.elided_allocs, u64::from(filled));
            assert_eq!(stats.elided_bytes, if filled { SKIPPED_BUFFER } else { 0 });
            assert_eq!(vm.state.global_instruction_count, 303);
        }
    }
}

#[test]
fn unary_float_seeds_retain_capacity_and_only_release_private_replacements() {
    use verum_vbc::{instruction::UnaryFloatOp, module::Constant};

    for (op, expected) in [(UnaryFloatOp::Neg, -0.0625), (UnaryFloatOp::Sqrt, 0.25)] {
        for exposed in [false, true] {
            let mut module = VbcModule::new("owners".into());
            let mut f = FunctionDescriptor::new(module.intern_string("repeat"));
            f.id = ID;
            f.register_count = 7;
            f.return_type = TypeRef::Concrete(TypeId::INT);
            let mut ops = repeat_ops(49, 0);
            ops[2] = I::LoadK {
                dst: Reg(4),
                const_id: module.add_constant(Constant::Float(0.0625)).0,
            };
            ops[3] = I::Mov {
                dst: Reg(2),
                src: Reg(5),
            };
            ops[7] = I::CloneTyped {
                dst: Reg(4),
                src: Reg(2),
                type_ref: TypeRef::Concrete(TypeId::FLOAT),
            };
            ops.insert(
                3,
                I::UnaryF {
                    op,
                    dst: Reg(5),
                    src: Reg(4),
                },
            );
            if exposed {
                // The seed is still scalar but the old backing is observable.
                ops.insert(
                    3,
                    I::GetF {
                        dst: Reg(6),
                        obj: ARRAY,
                        field_idx: 2,
                    },
                );
            }
            f.bytecode_length = encode_instructions_with_fixup(&ops, &mut module.bytecode) as u32;
            module.add_function(f);
            module.header.constant_pool_count = module.constants.len() as u32;
            for (index, mut vm) in module_machines(module).into_iter().enumerate() {
                for counted in [false, true] {
                    vm.state.config.count_instructions = counted;
                    let before = vm.state.heap.stats().clone();
                    let start = vm.state.global_instruction_count;
                    let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
                    let heap = &vm.state.heap;
                    let backing = heap.get_object(data).unwrap();
                    assert_eq!(backing.size() as usize, 64 * size_of::<Value>());
                    for slot in backing
                        .data_slice()
                        .chunks_exact(size_of::<Value>())
                        .take(49)
                    {
                        assert_eq!(slot, Value::from_f64(expected).to_bits().to_ne_bytes());
                    }
                    let private = index != 0 && !exposed;
                    let stats = heap.stats();
                    assert_eq!(stats.total_allocs - before.total_allocs, 4);
                    assert_eq!(
                        stats.total_frees - before.total_frees,
                        if private { 2 } else { 0 }
                    );
                    assert_eq!(
                        stats.elided_allocs - before.elided_allocs,
                        u64::from(private && !counted)
                    );
                    assert_eq!(
                        vm.state.global_instruction_count - start,
                        304 + u64::from(exposed)
                    );
                }
            }
        }
    }
}

fn unary_growth_seed(constant: verum_vbc::module::Constant, dst: Reg, src: Reg) -> VbcModule {
    let mut module = VbcModule::new("seed".into());
    let mut f = FunctionDescriptor::new(module.intern_string("fill"));
    f.id = ID;
    f.register_count = 6;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    let mut ops = repeat_ops(49, 0);
    let index = module.add_constant(constant).0;
    assert_eq!(index, 0);
    ops[2] = I::LoadK {
        dst: Reg(4),
        const_id: index,
    };
    ops[3] = I::UnaryF {
        op: verum_vbc::instruction::UnaryFloatOp::Neg,
        dst,
        src,
    };
    ops[7] = I::CloneTyped {
        dst: Reg(4),
        src: Reg(2),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
    };
    // The older float definition must not survive a write to the same register.
    ops.insert(
        2,
        I::LoadF {
            dst: Reg(4),
            value: 0.5,
        },
    );
    f.bytecode_length = encode_instructions_with_fixup(&ops, &mut module.bytecode) as u32;
    module.add_function(f);
    module.header.function_table_count = 1;
    module.header.constant_pool_count = module.constants.len() as u32;
    module
}

#[test]
fn integer_and_shadowed_literals_do_not_certify_a_float_prefix() {
    use verum_vbc::module::Constant;
    // Ordinary UnaryF widens an integer. A NewList proof cannot infer
    // a float source from the result tag, a prior definition or the pool alone.
    for (constant, cached, expected) in [
        (Constant::Int(7), None, -7.0),
        (Constant::Float(0.0625), Some(Value::from_i64(9)), -9.0),
    ] {
        for mut vm in module_machines(unary_growth_seed(constant, Reg(2), Reg(4))) {
            vm.state.literal_cache.resize(1, None);
            vm.state.literal_cache[0] = cached;
            let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
            let backing = vm.state.heap.get_object(data).unwrap();
            assert_eq!(backing.size() as usize, 64 * size_of::<Value>());
            for slot in backing
                .data_slice()
                .chunks_exact(size_of::<Value>())
                .take(49)
            {
                assert_eq!(slot, Value::from_f64(expected).bits().to_ne_bytes());
            }
            let stats = vm.state.heap.stats();
            assert_eq!(
                (stats.total_allocs, stats.total_frees, stats.elided_allocs),
                (4, 0, 0)
            );
            assert_eq!(vm.state.global_instruction_count, 304);
        }
    }
}

#[test]
fn unary_growth_stops_on_a_cached_reference_outside_the_live_frame() {
    let module = unary_growth_seed(verum_vbc::module::Constant::Float(0.0625), Reg(2), Reg(4));
    for mut vm in module_machines(module) {
        let outside = Value::cbgr_regref(6, 1, false);
        vm.state.literal_cache.resize(1, None);
        vm.state.literal_cache[0] = Some(outside);
        assert!(
            matches!(vm.execute_function(ID), Err(InterpreterError::InvalidOperand { message })
            if message == "reference is outside its register scope")
        );
        assert_eq!(vm.state.global_instruction_count, 5);
        assert_eq!(vm.state.get_reg(Reg(4)).bits(), outside.bits());
        let backing = observe_backing(&vm, 0);
        assert_contents(&vm, backing, 16, 0);
        let stats = vm.state.heap.stats();
        assert_eq!(
            (stats.total_allocs, stats.total_frees, stats.elided_allocs),
            (2, 0, 0)
        );
    }
}

#[test]
fn unary_growth_refuses_bad_frame_operands_at_image_admission() {
    use verum_vbc::{VbcError, module::Constant};
    for (dst, src) in [(Reg(6), Reg(4)), (Reg(2), Reg(6))] {
        let module = unary_growth_seed(Constant::Float(0.0625), dst, src);
        let wire = serialize_module(&module).unwrap();
        for result in [
            InterpreterImage::from_linked(module.into()),
            InterpreterImage::decode(&wire),
        ] {
            assert!(matches!(
                result,
                Err(VbcError::RegisterOutOfBounds { reg: 6, max: 6, .. })
            ));
        }
    }
}

fn raw_abs_seed() -> (VbcModule, usize) {
    let mut m = VbcModule::new("abs".into());
    let mut f = FunctionDescriptor::new(m.intern_string("fill"));
    f.id = ID;
    f.register_count = 6;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    let mut ops = repeat_ops(49, 0);
    ops[2] = I::LoadF {
        dst: Reg(4),
        value: -0.0625,
    };
    ops[7] = I::CloneTyped {
        dst: Reg(4),
        src: Reg(2),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
    };
    // Replace the seed Mov before the loop. Encoding UnaryF::Abs would
    // exercise NegF + selector instead of the standalone two-register form.
    encode_instructions_with_fixup(&ops.as_slice()[..3], &mut m.bytecode);
    let at = m.bytecode.len();
    m.bytecode
        .extend_from_slice(&[verum_vbc::Opcode::AbsF.to_byte(), 2, 4]);
    encode_instructions_with_fixup(&ops.as_slice()[4..], &mut m.bytecode);
    f.bytecode_length = m.bytecode.len() as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    (m, at)
}

#[test]
fn standalone_absf_preserves_the_seed_and_growth_accounting() {
    for (index, mut vm) in module_machines(raw_abs_seed().0).into_iter().enumerate() {
        vm.state.config.count_instructions = false;
        let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
        let heap = &vm.state.heap;
        let backing = heap.get_object(data).unwrap();
        assert_eq!(backing.size() as usize, 64 * size_of::<Value>());
        for slot in backing
            .data_slice()
            .chunks_exact(size_of::<Value>())
            .take(49)
        {
            assert_eq!(slot, Value::from_f64(0.0625).bits().to_ne_bytes());
        }
        let s = heap.stats();
        assert_eq!(
            (s.total_allocs, s.total_frees, s.elided_allocs),
            if index == 0 { (4, 0, 0) } else { (4, 2, 1) }
        );
        assert_eq!(vm.state.global_instruction_count, 303);
    }
}

#[test]
fn truncated_standalone_absf_is_rejected_before_execution() {
    use verum_vbc::VbcError;
    let (mut m, at) = raw_abs_seed();
    m.bytecode.truncate(at + 2); // opcode and destination only
    m.get_function_mut(ID).unwrap().bytecode_length = (at + 2) as u32;
    let wire = serialize_module(&m).unwrap();
    for result in [
        InterpreterImage::from_linked(m.into()),
        InterpreterImage::decode(&wire),
    ] {
        assert!(matches!(
            result,
            Err(VbcError::InvalidInstructionEncoding { offset, .. }) if offset == at
        ));
    }
}

#[test]
fn a_changing_seed_still_requires_every_push() {
    let mut ops = repeat_ops(49, 0);
    ops[7] = I::CloneTyped {
        dst: Reg(4),
        src: Reg(3),
        type_ref: TypeRef::Concrete(TypeId::INT),
    };
    for mut vm in machines(&ops, TypeId::INT) {
        let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
        let backing = vm.state.heap.get_object(data).unwrap();
        for (i, slot) in backing
            .data_slice()
            .chunks_exact(size_of::<Value>())
            .take(49)
            .enumerate()
        {
            assert_eq!(slot, Value::from_i64(i as i64).to_bits().to_ne_bytes());
        }
        assert_eq!(vm.state.heap.stats().elided_allocs, 0);
        assert_eq!(vm.state.global_instruction_count, 303);
    }
}

#[test]
fn a_stop_inside_the_fill_exposes_the_exact_prefix_and_capacity() {
    for (limit, len, cap) in [
        (8, 0, 16),
        (104, 16, 16),
        (105, 17, 32),
        (200, 32, 32),
        (201, 33, 64),
        (296, 48, 64),
    ] {
        for mut vm in machines(&repeat_ops(49, 0), TypeId::INT) {
            vm.state.config.max_instructions = limit;
            assert!(matches!(vm.execute_function(ID),
                Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1
            ));
            let data = observe_backing(&vm, len);
            assert_contents(&vm, data, cap, len as usize);
            assert_eq!(vm.state.heap.stats().elided_allocs, 0);
        }
    }
}

#[test]
fn default_capacity_growth_retires_private_standalone_buffers() {
    // Array repetition emits a zero hint. The initial 16 slots and every
    // replacement exceed the heap's largest fixed-stride page class.
    let ops = repeat_ops(65, 0);
    for (index, mut vm) in machines(&ops, TypeId::INT).into_iter().enumerate() {
        let before = vm.state.heap.stats().clone();
        let live = vm.state.heap.allocated();
        let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
        assert_contents(&vm, data, 128, 65);
        let heap = &vm.state.heap;
        let charged = 5 * OBJECT_HEADER_SIZE + (3 + 16 + 32 + 64 + 128) * size_of::<Value>();
        let retained = if index == 0 {
            charged
        } else {
            2 * OBJECT_HEADER_SIZE + (3 + 128) * size_of::<Value>()
        };
        assert_eq!(heap.stats().total_allocs - before.total_allocs, 5);
        assert_eq!(
            heap.stats().elided_allocs - before.elided_allocs,
            if index == 0 { 0 } else { 2 }
        );
        assert_eq!(
            heap.stats().total_bytes - before.total_bytes,
            charged as u64
        );
        assert_eq!(
            heap.stats().total_frees - before.total_frees,
            if index == 0 { 0 } else { 3 }
        );
        assert_eq!(heap.allocated() - live, retained);
        assert_eq!(vm.state.global_instruction_count, 399);
    }
}

#[test]
fn cancellation_after_two_growths_preserves_the_observed_buffer_on_resume() {
    let ops = repeat_ops(65, 0);
    for (index, mut vm) in machines(&ops, TypeId::INT).into_iter().enumerate() {
        let before = vm.state.heap.stats().total_frees;
        vm.state.config.cancel_flag = Some(AtomicBool::new(true).into());
        // Growth at steps 105 and 201 installed the 64-slot buffer.
        // The first cancellation poll precedes the increment after push 42.
        assert!(matches!(
            vm.execute_function(ID),
            Err(InterpreterError::InstructionLimitExceeded {
                count: 256,
                limit: 0
            })
        ));
        let stopped = vm.state.heap.stats().total_frees;
        assert_eq!(stopped - before, if index == 0 { 0 } else { 2 });
        let observed = observe_backing(&vm, 42);
        assert_contents(&vm, observed, 64, 42);

        // Restoring the exact cost makes push 65 land at step 393 again.
        // The host observed the buffer, so the old permission must be gone.
        vm.state.config.cancel_flag = None;
        vm.state.global_instruction_count = 255;
        let data = dispatch_loop_table(&mut vm.state)
            .unwrap()
            .try_as_i64()
            .unwrap() as *mut u8;
        assert_contents(&vm, data, 128, 65);
        assert_contents(&vm, observed, 64, 64);
        assert_eq!(vm.state.heap.stats().total_frees, stopped);
        assert_eq!(vm.state.global_instruction_count, 399);
    }
}

#[test]
fn observing_a_later_buffer_through_an_alias_stops_the_chain() {
    let mut ops = pair(false);
    let push = || I::ListPush {
        list: ARRAY,
        val: Reg(2),
    };
    ops.extend([
        push(),
        I::Mov {
            dst: Reg(3),
            src: ARRAY,
        },
        I::GetF {
            dst: Reg(5),
            obj: Reg(3),
            field_idx: 2,
        },
        push(),
        push(),
        I::Ret { value: Reg(5) },
    ]);
    for (index, mut vm) in machines(&ops, TypeId::INT).into_iter().enumerate() {
        let before = vm.state.heap.stats().total_frees;
        let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
        assert_contents(&vm, data, 4, 4);
        assert_eq!(
            vm.state.heap.stats().total_frees - before,
            u64::from(index != 0)
        );
    }
}

#[test]
fn an_observer_inside_the_counted_loop_preserves_each_prior_buffer() {
    let mut ops = repeated();
    // Keep the instruction count and the two branches unchanged. Each
    // iteration observes the backing just before the push, including #9.
    ops[7] = I::GetF {
        dst: Reg(5),
        obj: ARRAY,
        field_idx: 2,
    };
    ops[8] = I::ListPush {
        list: ARRAY,
        val: Reg(2),
    };
    ops[11] = I::Mov {
        dst: Reg(4),
        src: Reg(5),
    };
    for mut vm in machines(&ops, TypeId::INT) {
        let before = vm.state.heap.stats().total_frees;
        let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
        assert_contents(&vm, data, 8, 8);
        assert_eq!(vm.state.heap.stats().total_frees, before);
        assert_eq!(vm.state.global_instruction_count, 63);
    }
}

#[test]
fn interruption_before_growth_revokes_even_a_resumed_visit_at_the_same_step() {
    for debug in [false, true] {
        for mut vm in machines(&repeated(), TypeId::INT) {
            let before = vm.state.heap.stats().total_frees;
            // The 21st charged instruction would push the third value.
            if debug {
                vm.state.call_stack.push_frame(ID, 6, 0, Reg(0)).unwrap();
                vm.state.registers.push_frame(6);
                let result = dispatch_loop_debug(&mut vm.state, |s, _, _| {
                    if s.global_instruction_count == 20 {
                        DebugControl::Stop
                    } else {
                        DebugControl::Continue
                    }
                })
                .unwrap();
                assert!(matches!(result, DebugRunOutcome::Stopped { .. }));
            } else {
                vm.state.config.max_instructions = 20;
                assert!(matches!(
                    vm.execute_function(ID),
                    Err(InterpreterError::InstructionLimitExceeded {
                        count: 21,
                        limit: 20
                    })
                ));
            }
            assert_eq!(vm.state.heap.stats().total_frees, before);
            let observed = observe_backing(&vm, 2);
            assert_contents(&vm, observed, 2, 2);

            // The host can observe storage and reset its instruction budget.
            // Even matching the original PC, slot generation and cost is insufficient.
            vm.state.config.max_instructions = 0;
            vm.state.global_instruction_count = 20;
            let data = dispatch_loop_table(&mut vm.state)
                .unwrap()
                .try_as_i64()
                .unwrap() as *mut u8;
            assert_contents(&vm, data, 16, 9);
            assert_contents(&vm, observed, 2, 2);
            assert_eq!(vm.state.heap.stats().total_frees, before);
        }
    }
}

#[test]
fn failed_scalar_copy_preserves_initial_allocations() {
    for mut vm in machines(&repeated(), TypeId::INT) {
        vm.state.config.typed_copy_limits.max_work = 0;
        let before = vm.state.heap.stats().clone();
        assert!(matches!(
            vm.execute_function(ID),
            Err(InterpreterError::InvalidOperand { message })
                if message == verum_vbc::copy_plan::CopyFailure::WorkLimit.message()
        ));
        assert_eq!(vm.state.heap.stats().total_allocs - before.total_allocs, 2);
        assert_eq!(vm.state.heap.stats().total_frees, before.total_frees);
        assert_eq!(vm.state.global_instruction_count, 8);
    }
}

fn private_array(tail: impl IntoIterator<Item = I>) -> List<I> {
    let mut ops = repeat_ops(49, 0);
    ops.truncate(11);
    ops.push(I::Mov {
        dst: Reg(5),
        src: ARRAY,
    });
    ops.extend(tail);
    ops.push(I::DropTyped {
        src: Reg(5),
        type_ref: fixed_ints(),
    });
    ops.push(I::Ret { value: Reg(4) });
    ops
}

fn fixed_ints() -> TypeRef {
    TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::INT)),
        length: 49,
    }
}

const PACKET: TypeId = TypeId(TypeId::FIRST_USER);
const COPY_PAYLOAD: usize = (3 + 64) * size_of::<Value>();
// A 49-element private fill can skip exactly its 32-slot buffer before
// any later decision about transferring the completed array into a record.
const SKIPPED_BUFFER: u64 = (OBJECT_HEADER_SIZE + 32 * size_of::<Value>()) as u64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ReturnArray {
    LastUse,
    Alias,
    Address,
    Read,
    Update,
    Handler,
}

fn record_machines(ops: &[I], fields: &[(&str, TypeRef)], registers: u16) -> [Interpreter; 3] {
    use verum_vbc::types::{FieldDescriptor, TypeDescriptor, TypeKind};
    let mut module = VbcModule::new("owners".into());
    let mut record = TypeDescriptor {
        id: PACKET,
        name: module.intern_string("Packet"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    for (index, (name, ty)) in fields.iter().enumerate() {
        record.fields.push(FieldDescriptor {
            name: module.intern_string(name),
            type_ref: ty.clone(),
            declaration_type: Some(ty.clone()),
            offset: (index * size_of::<Value>()) as u32,
            ..Default::default()
        });
    }
    module.types.push(record);
    module.header.type_table_count = module.types.len() as u32;
    let mut f = FunctionDescriptor::new(module.intern_string("packet"));
    f.id = ID;
    f.return_type = TypeRef::Concrete(PACKET);
    f.register_count = registers;
    f.bytecode_length = encode_instructions_with_fixup(ops, &mut module.bytecode) as u32;
    module.add_function(f);
    module_machines(module)
}

fn packet_ops(case: ReturnArray) -> List<I> {
    let mut tail = List::new();
    match case {
        ReturnArray::Alias => tail.push(I::Mov {
            dst: Reg(0),
            src: Reg(5),
        }),
        ReturnArray::Address => tail.push(I::RefLocal {
            dst: Reg(0),
            src: ARRAY,
        }),
        _ => {}
    }
    tail.extend([
        I::New {
            dst: Reg(3),
            type_id: PACKET.0,
            field_count: 1,
        },
        I::CloneTyped {
            dst: Reg(4),
            src: Reg(5),
            type_ref: fixed_ints(),
        },
        I::SetF {
            obj: Reg(3),
            field_idx: 0,
            value: Reg(4),
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
    ]);
    if case == ReturnArray::Handler {
        // Installing a handler between allocation and copy is observable.
        tail.insert(1, I::TryBegin { handler_offset: 7 });
    }
    if matches!(case, ReturnArray::Read | ReturnArray::Update) {
        tail.push(I::LoadI {
            dst: Reg(0),
            value: 0,
        });
        if case == ReturnArray::Read {
            tail.push(I::GetE {
                dst: Reg(2),
                arr: Reg(5),
                idx: Reg(0),
            });
        } else {
            // Mutating the source after installation must leave the field alone.
            tail.push(I::SetE {
                arr: Reg(5),
                idx: Reg(0),
                value: Reg(0),
            });
        }
    }
    let mut ops = private_array(tail);
    if case == ReturnArray::Handler {
        let before_ret = ops.len() - 1;
        ops.insert(before_ret, I::TryEnd);
        ops.extend([
            I::GetException { dst: Reg(2) },
            I::GetF {
                dst: Reg(0),
                obj: ARRAY,
                field_idx: 2,
            },
            I::Throw { error: Reg(2) },
        ]);
    }
    ops
}

fn packet_machines(case: ReturnArray) -> [Interpreter; 3] {
    record_machines(&packet_ops(case), &[("samples", fixed_ints())], 6)
}

fn packet_field(vm: &Interpreter, value: Value, index: usize) -> Value {
    let fields = value.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE);
    let packet = vm
        .state
        .heap
        .get_object(fields)
        .expect("live returned record");
    assert_eq!(packet.type_id(), PACKET);
    let from = index * size_of::<Value>();
    let bytes = &packet.data_slice()[from..from + size_of::<Value>()];
    Value::from_bits(u64::from_ne_bytes(bytes.try_into().unwrap()))
}

fn check_packet(vm: &Interpreter, value: Value) -> *mut u8 {
    let samples = packet_field(vm, value, 0);
    let data = backing_of(vm, samples, 49);
    assert_contents(vm, data, 64, 49);
    data
}

fn short_ints() -> TypeRef {
    TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::INT)),
        length: 17,
    }
}

fn short_prefix() -> List<I> {
    let mut ops = repeat_ops(17, 0);
    ops.truncate(11);
    ops[1] = I::NewList {
        dst: Reg(6),
        capacity_hint: 0,
    };
    ops[8] = I::ListPush {
        list: Reg(6),
        val: Reg(4),
    };
    ops.push(I::Mov {
        dst: Reg(7),
        src: Reg(6),
    });
    ops
}

#[test]
fn a_cleanup_for_an_unrelated_vacant_binding_does_not_consume_its_former_array() {
    assert_partial_transfer(true);
}

#[test]
fn partial_transfer_preserves_the_unrelated_live_bindings_cleanup() {
    assert_partial_transfer(false);
}

fn assert_partial_transfer(vacant: bool) {
    let mut ops = short_prefix();
    if vacant {
        ops.push(I::LoadUnit { dst: Reg(7) });
    }
    ops.extend(packet_ops(ReturnArray::LastUse));
    let before_ret = ops.len() - 1;
    ops.insert(
        before_ret,
        I::DropTyped {
            src: Reg(7),
            type_ref: short_ints(),
        },
    );
    for (index, mut vm) in record_machines(&ops, &[("samples", fixed_ints())], 8)
        .into_iter()
        .enumerate()
    {
        let before = vm.state.heap.stats().clone();
        let result = vm.execute_function(ID).unwrap();
        check_packet(&vm, result);
        let after = vm.state.heap.stats();
        // The first array is absent from the record's field list. Only
        // its own drop through a live binding can release the final pair.
        assert_eq!(
            after.total_frees - before.total_frees,
            if index == 0 {
                0
            } else if vacant {
                5
            } else {
                7
            }
        );
        assert_eq!(
            after.elided_allocs - before.elided_allocs,
            if index == 0 { 0 } else { 3 }
        );
        assert_eq!(vm.state.global_instruction_count, 419 + u64::from(vacant));
    }
}

fn two_field_ops(duplicate: bool) -> (List<I>, TypeRef, TypeRef) {
    let short = short_ints();
    let other = if duplicate {
        short.clone()
    } else {
        fixed_ints()
    };
    let mut ops = short_prefix();
    ops.extend(private_array([
        I::New {
            dst: Reg(3),
            type_id: PACKET.0,
            field_count: 2,
        },
        I::CloneTyped {
            dst: Reg(4),
            src: Reg(7),
            type_ref: short.clone(),
        },
        I::SetF {
            obj: Reg(3),
            field_idx: 0,
            value: Reg(4),
        },
        I::CloneTyped {
            dst: Reg(4),
            src: if duplicate { Reg(7) } else { Reg(5) },
            type_ref: other.clone(),
        },
        I::SetF {
            obj: Reg(3),
            field_idx: 1,
            value: Reg(4),
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
        I::DropTyped {
            src: Reg(7),
            type_ref: short.clone(),
        },
    ]));
    (ops, short, other)
}

fn two_field_machines(duplicate: bool) -> [Interpreter; 3] {
    let (ops, short, other) = two_field_ops(duplicate);
    record_machines(&ops, &[("short", short), ("other", other)], 8)
}

#[test]
fn transfer_compares_the_entire_register_when_checking_root_drops() {
    for (root, other) in [(Reg(1), Reg(65)), (Reg(65), Reg(1))] {
        let mut ops = packet_ops(ReturnArray::LastUse);
        for op in &mut ops {
            match op {
                I::NewList { dst, .. } => *dst = root,
                I::ListPush { list, .. } => *list = root,
                I::Mov { src, .. } if *src == ARRAY => *src = root,
                _ => {}
            }
        }
        ops.insert(0, I::LoadI { dst: other, value: 0 });
        let before_ret = ops.len() - 1;
        ops.insert(
            before_ret,
            I::DropTyped {
                src: other,
                type_ref: TypeRef::Concrete(TypeId::INT),
            },
        );
        for (index, mut vm) in record_machines(&ops, &[("samples", fixed_ints())], 66)
            .into_iter()
            .enumerate()
        {
            let before = vm.state.heap.stats().clone();
            let result = vm.execute_function(ID).unwrap();
            check_packet(&vm, result);
            assert_eq!(vm.state.global_instruction_count, 310);
            assert_eq!(
                vm.state.heap.stats().elided_allocs - before.elided_allocs,
                if index == 0 { 0 } else { 3 }
            );
        }
    }
}

#[test]
fn transfer_preserves_field_order_across_reversed_sources_and_cleanups() {
    for (reverse_fields, reverse_drops) in [(true, false), (false, true), (true, true)] {
        let (mut ops, mut first, mut second) = two_field_ops(false);
        let end = ops.len();
        if reverse_fields {
            // Swap the two copy sources, keeping the SetF indices in wire order.
            ops.swap(end - 8, end - 6);
            std::mem::swap(&mut first, &mut second);
        }
        if reverse_drops {
            ops.swap(end - 3, end - 2);
        }
        let fields = [("first", first), ("second", second)];
        for (index, mut vm) in record_machines(&ops, &fields, 8).into_iter().enumerate() {
            let mut previous = None;
            for _ in 0..2 {
                let before = vm.state.heap.stats().clone();
                let start = vm.state.global_instruction_count;
                let result = vm.execute_function(ID).unwrap();
                let check = |value| {
                    let short_slot = usize::from(reverse_fields);
                    let short = backing_of(&vm, packet_field(&vm, value, short_slot), 17);
                    let long = backing_of(&vm, packet_field(&vm, value, 1 - short_slot), 49);
                    assert_ne!(short, long);
                    assert_contents(&vm, short, 32, 17);
                    assert_contents(&vm, long, 64, 49);
                    (short, long)
                };
                let current = check(result);
                if let Some(old) = previous {
                    let prior = check(old);
                    assert_ne!(current.0, prior.0);
                    assert_ne!(current.1, prior.1);
                }
                previous = Some(result);
                let after = vm.state.heap.stats();
                assert_eq!(
                    after.elided_allocs - before.elided_allocs,
                    if index == 0 { 0 } else { 5 }
                );
                assert_eq!(vm.state.global_instruction_count - start, 421);
            }
        }
    }
}

#[test]
fn reversed_record_transfer_reserves_the_whole_protected_return() {
    let (mut ops, short, long) = two_field_ops(false);
    let end = ops.len();
    ops.swap(end - 8, end - 6);
    ops.swap(end - 3, end - 2);
    // The normal edge closes the handler, then jumps over the rethrow.
    ops.insert(end - 9, I::TryBegin { handler_offset: 11 });
    let ret = ops.pop().unwrap();
    ops.extend([I::TryEnd, I::Jmp { offset: 2 }, I::RethrowException, ret]);
    let fields = [("long", long), ("short", short)];
    let check = |vm: &Interpreter, packet| {
        let long = backing_of(vm, packet_field(vm, packet, 0), 49);
        let short = backing_of(vm, packet_field(vm, packet, 1), 17);
        assert_ne!(short, long);
        assert_contents(vm, long, 64, 49);
        assert_contents(vm, short, 32, 17);
        [long, short]
    };
    for (index, mut vm) in record_machines(&ops, &fields, 8).into_iter().enumerate() {
        // Warm the plan and retain the record returned by the first call.
        let before = vm.state.heap.stats().elided_allocs;
        let previous = vm.execute_function(ID).unwrap();
        let retained = check(&vm, previous);
        let transferred = if index == 0 { 0 } else { 5 };
        assert_eq!(vm.state.heap.stats().elided_allocs - before, transferred);

        // The two fills and Movs cost 412 steps. TryBegin, New, two
        // copies/stores, Mov and two drops leave TryEnd/Jmp/Ret at 422..424.
        for fuel in 420..=423 {
            let start = vm.state.global_instruction_count;
            let before = vm.state.heap.stats().elided_allocs;
            vm.state.config.max_instructions = start + fuel;
            assert!(matches!(
                vm.execute_function(ID),
                Err(InterpreterError::InstructionLimitExceeded { count, .. })
                    if count == start + fuel + 1
            ));
            assert_eq!(vm.state.exception_handlers.is_empty(), fuel >= 422);
            assert!(vm.state.get_reg(Reg(5)).is_unit());
            assert_eq!(vm.state.get_reg(Reg(7)).is_unit(), fuel >= 421);
            let roots = [
                observe_backing(&vm, 49),
                backing_of(&vm, vm.state.get_reg(Reg(6)), 17),
            ];
            let fields = check(&vm, vm.state.get_reg(Reg(4)));
            for ptr in fields {
                assert!(!roots.contains(&ptr) && !retained.contains(&ptr));
            }
            assert_eq!(vm.state.heap.stats().elided_allocs - before, u64::from(index != 0));

            vm.state.global_instruction_count = start + fuel;
            vm.state.config.max_instructions = 0;
            let resumed = dispatch_loop_table(&mut vm.state).unwrap();
            assert_eq!(vm.state.global_instruction_count, start + 424);
            assert_eq!(check(&vm, resumed), fields);
            assert!(vm.state.exception_handlers.is_empty());

            // A fresh, exactly funded transfer cannot use either exposed
            // root or the evidence from the interrupted activation.
            let before = vm.state.heap.stats().elided_allocs;
            vm.state.config.max_instructions = start + 848;
            let current = vm.execute_function(ID).unwrap();
            assert_eq!(vm.state.global_instruction_count, start + 848);
            assert_eq!(vm.state.heap.stats().elided_allocs - before, transferred);
            for ptr in check(&vm, current) {
                assert!(!roots.contains(&ptr) && !fields.contains(&ptr) && !retained.contains(&ptr));
            }
            assert_eq!(check(&vm, previous), retained);
            assert_contents(&vm, roots[0], 64, 49);
            assert_contents(&vm, roots[1], 32, 17);
        }
    }
}

#[test]
fn both_fields_need_distinct_private_storage_even_when_the_same_source_is_copied_twice() {
    for duplicate in [false, true] {
        for (index, mut vm) in two_field_machines(duplicate).into_iter().enumerate() {
            let before = vm.state.heap.stats().clone();
            let value = vm.execute_function(ID).unwrap();
            let first = backing_of(&vm, packet_field(&vm, value, 0), 17);
            let (len, cap) = if duplicate { (17, 32) } else { (49, 64) };
            let second = backing_of(&vm, packet_field(&vm, value, 1), len);
            assert_ne!(first, second);
            assert_contents(&vm, first, 32, 17);
            assert_contents(&vm, second, cap, len as usize);
            assert_eq!(vm.state.global_instruction_count, 421);
            let after = vm.state.heap.stats();
            assert_eq!(after.total_allocs - before.total_allocs, 12);
            assert_eq!(
                after.elided_allocs - before.elided_allocs,
                u64::from(index != 0) + if index != 0 && !duplicate { 4 } else { 0 }
            );
        }
    }
}

#[test]
fn a_non_scalar_store_to_the_last_slot_blocks_both_record_transfers() {
    let (mut ops, short, long) = two_field_ops(false);
    let at = ops.len() - 9;
    // The original counted fill wrote Int in every slot. Its final
    // length and backing are unchanged after this erased overwrite.
    ops.insert(at, I::LoadI { dst: Reg(0), value: 48 });
    ops.insert(at + 1, I::LoadUnit { dst: Reg(4) });
    ops.insert(
        at + 2,
        I::SetE {
            arr: Reg(5),
            idx: Reg(0),
            value: Reg(4),
        },
    );
    let fields = [("first", short), ("second", long)];
    for (index, mut vm) in record_machines(&ops, &fields, 8).into_iter().enumerate() {
        for _ in 0..2 {
            let start = vm.state.global_instruction_count;
            let before = vm.state.heap.stats().elided_allocs;
            let value = vm.execute_function(ID).unwrap();
            let first = backing_of(&vm, packet_field(&vm, value, 0), 17);
            let second = backing_of(&vm, packet_field(&vm, value, 1), 49);
            assert_contents(&vm, first, 32, 17);
            assert_contents(&vm, second, 64, 48);
            let storage = vm.state.heap.get_object(second).unwrap();
            assert_eq!(
                &storage.data_slice()[48 * 8..49 * 8],
                &Value::unit().to_bits().to_ne_bytes()
            );
            // Only the intermediate 32-slot backing can be skipped.
            assert_eq!(
                vm.state.heap.stats().elided_allocs - before,
                u64::from(index != 0)
            );
            assert_eq!(vm.state.global_instruction_count - start, 424);
        }
    }
}

#[test]
fn second_field_budget_failure_preserves_the_first_copy_and_both_live_sources() {
    for (index, mut vm) in two_field_machines(false).into_iter().enumerate() {
        let old = vm.execute_function(ID).unwrap();
        let before = vm.state.heap.stats().clone();
        let start = vm.state.global_instruction_count;
        vm.state.config.typed_copy_limits.max_allocation_bytes = (3 + 32) * size_of::<Value>();
        assert!(matches!(
            vm.execute_function(ID),
            Err(InterpreterError::InvalidOperand { message })
                if message == verum_vbc::copy_plan::CopyFailure::AllocationLimit.message()
        ));
        assert_eq!(vm.state.global_instruction_count - start, 416);
        let after = vm.state.heap.stats();
        assert_eq!(after.total_allocs - before.total_allocs, 10);
        assert_eq!(
            after.elided_allocs - before.elided_allocs,
            u64::from(index != 0)
        );
        let partial = vm.state.get_reg(Reg(3));
        let first = backing_of(&vm, packet_field(&vm, partial, 0), 17);
        let source = backing_of(&vm, vm.state.get_reg(Reg(7)), 17);
        let other = backing_of(&vm, vm.state.get_reg(Reg(5)), 49);
        assert_ne!(source, first);
        assert_contents(&vm, source, 32, 17);
        assert_contents(&vm, first, 32, 17);
        assert_contents(&vm, other, 64, 49);
        let prior_short = backing_of(&vm, packet_field(&vm, old, 0), 17);
        let prior_long = backing_of(&vm, packet_field(&vm, old, 1), 49);
        assert_ne!(first, prior_short);
        assert_ne!(source, prior_short);
        assert_ne!(other, prior_long);
        assert_contents(&vm, prior_short, 32, 17);
        assert_contents(&vm, prior_long, 64, 49);
    }
}

#[test]
fn returning_a_record_transfers_only_the_terminal_private_array_and_charges_the_copy() {
    for (index, mut vm) in packet_machines(ReturnArray::LastUse)
        .into_iter()
        .enumerate()
    {
        let mut previous = None;
        for counted in [false, true, false] {
            vm.state.config.count_instructions = counted;
            vm.state.config.typed_copy_limits.max_allocation_bytes = COPY_PAYLOAD;
            let before = vm.state.heap.stats().clone();
            let live = vm.state.heap.allocated();
            let start = vm.state.global_instruction_count;
            let value = vm.execute_function(ID).unwrap();
            let data = check_packet(&vm, value);
            if let Some(old) = previous {
                assert_ne!(data, check_packet(&vm, old));
            }
            previous = Some(value);
            let heap = &vm.state.heap;
            let after = heap.stats();
            let charged =
                7 * OBJECT_HEADER_SIZE + (3 + 16 + 32 + 64 + 1) * size_of::<Value>() + COPY_PAYLOAD;
            let copied = COPY_PAYLOAD + 2 * OBJECT_HEADER_SIZE;
            let retained = copied + OBJECT_HEADER_SIZE + size_of::<Value>();
            let transfer = index != 0 && !counted;
            assert_eq!(vm.state.global_instruction_count - start, 308);
            assert_eq!(after.total_allocs - before.total_allocs, 7);
            assert_eq!(after.total_bytes - before.total_bytes, charged as u64);
            assert_eq!(
                after.total_frees - before.total_frees,
                if index == 0 { 0 } else { 4 }
            );
            assert_eq!(
                after.elided_allocs - before.elided_allocs,
                if transfer { 3 } else { 0 }
            );
            assert_eq!(
                after.elided_bytes - before.elided_bytes,
                if transfer {
                    copied as u64 + SKIPPED_BUFFER
                } else {
                    0
                }
            );
            assert_eq!(
                heap.allocated() - live,
                if index == 0 { charged } else { retained }
            );
        }
    }
}

#[test]
fn another_array_observer_or_use_after_installation_requires_a_real_copy() {
    for case in [
        ReturnArray::Alias,
        ReturnArray::Address,
        ReturnArray::Read,
        ReturnArray::Update,
        ReturnArray::Handler,
    ] {
        for (index, mut vm) in packet_machines(case).into_iter().enumerate() {
            let before = vm.state.heap.stats().elided_allocs;
            let result = vm.execute_function(ID).unwrap();
            check_packet(&vm, result);
            assert_eq!(
                vm.state.heap.stats().elided_allocs - before,
                u64::from(index != 0),
                "{case:?}"
            );
        }
    }
}

#[test]
fn a_cached_transfer_must_check_the_full_capacity_budget_before_the_first_write() {
    for (index, mut vm) in packet_machines(ReturnArray::LastUse)
        .into_iter()
        .enumerate()
    {
        let old = vm.execute_function(ID).unwrap();
        let before = vm.state.heap.stats().clone();
        let start = vm.state.global_instruction_count;
        vm.state.config.typed_copy_limits.max_allocation_bytes = COPY_PAYLOAD - 1;
        assert!(matches!(
            vm.execute_function(ID),
            Err(InterpreterError::InvalidOperand { message })
                if message == verum_vbc::copy_plan::CopyFailure::AllocationLimit.message()
        ));
        assert_eq!(vm.state.global_instruction_count - start, 304);
        let after = vm.state.heap.stats();
        assert_eq!(after.total_allocs - before.total_allocs, 5);
        assert_eq!(
            after.elided_allocs - before.elided_allocs,
            u64::from(index != 0)
        );
        check_packet(&vm, old);
        let data = observe_backing(&vm, 49);
        assert_contents(&vm, data, 64, 49);
    }
}

#[test]
fn stopping_inside_record_initialization_keeps_independent_source_and_field_storage() {
    // The 303rd instruction allocates the record. Stop at each boundary
    // through the source cleanup, then resume with the observed data live.
    for limit in 303..=307 {
        for (index, mut vm) in packet_machines(ReturnArray::LastUse)
            .into_iter()
            .enumerate()
        {
            vm.state.config.max_instructions = limit;
            let before = vm.state.heap.stats().elided_allocs;
            assert!(matches!(vm.execute_function(ID),
                Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1
            ));
            let source = observe_backing(&vm, 49);
            assert_contents(&vm, source, 64, 49);
            vm.state.config.max_instructions = 0;
            vm.state.global_instruction_count = limit;
            let value = dispatch_loop_table(&mut vm.state).unwrap();
            assert_ne!(source, check_packet(&vm, value));
            assert_contents(&vm, source, 64, 49);
            assert_eq!(vm.state.global_instruction_count, 308);
            assert_eq!(
                vm.state.heap.stats().elided_allocs - before,
                u64::from(index != 0)
            );
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
enum ReturnedArray {
    Plain,
    ViaLocal,
    Cleanup,
    ScalarCleanup,
    Destructor,
    HandlerDestructor,
    FinalDrop,
    GuardedDrop,
    ExceptionalRead,
    LeakedResult,
    SlotInReceiver,
    OtherLoanInReceiver,
    ScalarResult,
    Neighbor(&'static [u8]),
    ProducerAlias,
    PriorAddress,
    PriorBinding,
    Rebind,
    ThrowSecond,
    CallerAlias,
    OpaqueMethod,
    Handler,
    ReferenceAbi,
    LaterRead,
}

const OWNED: TypeId = TypeId(TypeId::FIRST_USER);

fn declare_drop(module: &mut VbcModule, scalar: bool) {
    use verum_vbc::types::{FieldDescriptor, TypeDescriptor, TypeKind};
    let name = module.intern_string("Owner");
    let mut owner = TypeDescriptor {
        id: OWNED,
        name,
        kind: TypeKind::Record,
        drop_fn: Some(2),
        ..Default::default()
    };
    let alias = if scalar {
        TypeRef::Concrete(TypeId::INT)
    } else {
        TypeRef::reference(array_type(), Mutability::Immutable, CbgrTier::Tier0)
    };
    owner.fields.push(FieldDescriptor {
        name: module.intern_string("saved"),
        type_ref: alias.clone(),
        declaration_type: Some(alias),
        ..Default::default()
    });
    module.types.push(owner);
    module.header.type_table_count = 1;
    let mut dropper = FunctionDescriptor::new(module.intern_string("Owner.drop"));
    dropper.id = FunctionId(2);
    dropper.register_count = 1;
    let receiver = TypeRef::reference(
        TypeRef::Concrete(OWNED),
        Mutability::Mutable,
        CbgrTier::Tier0,
    );
    dropper.params.push(ParamDescriptor {
        type_ref: receiver.clone(),
        ..Default::default()
    });
    dropper.semantic_params = Some(List::from_single(Some(receiver)));
    dropper.bytecode_offset = module.bytecode.len() as u32;
    dropper.bytecode_length =
        encode_instructions_with_fixup(&[I::RetV], &mut module.bytecode) as u32;
    module.add_function(dropper);
}

fn returned_loop(case: ReturnedArray) -> [Interpreter; 3] {
    module_machines(returned_module(case, &[], &[]))
}

fn returned_module(case: ReturnedArray, prefix: &[I], nested: &[I]) -> VbcModule {
    let mut module = VbcModule::new("returned".into());
    let mut caller = FunctionDescriptor::new(module.intern_string("read_arrays"));
    caller.id = ID;
    let terminal = matches!(
        case,
        ReturnedArray::FinalDrop
            | ReturnedArray::GuardedDrop
            | ReturnedArray::ExceptionalRead
            | ReturnedArray::LeakedResult
            | ReturnedArray::SlotInReceiver
            | ReturnedArray::OtherLoanInReceiver
            | ReturnedArray::ScalarResult
    );
    let guarded = matches!(
        case,
        ReturnedArray::GuardedDrop | ReturnedArray::ExceptionalRead
    );
    let destructor = terminal
        || matches!(
            case,
            ReturnedArray::Destructor | ReturnedArray::HandlerDestructor
        );
    caller.register_count = if destructor { 10 } else { 9 };
    let unit_result =
        (destructor && case != ReturnedArray::ScalarResult) || case == ReturnedArray::Cleanup;
    caller.return_type = TypeRef::Concrete(if unit_result {
        TypeId::UNIT
    } else {
        TypeId::INT
    });
    let mut ops = List::from(prefix);
    ops.extend([
        I::LoadI {
            dst: Reg(5),
            value: 0,
        },
        I::LoadI {
            dst: Reg(6),
            value: 3,
        },
    ]);
    if matches!(
        case,
        ReturnedArray::PriorAddress | ReturnedArray::PriorBinding
    ) {
        ops.push(I::RefLocal {
            dst: Reg(7),
            src: if case == ReturnedArray::PriorAddress {
                ARRAY
            } else {
                Reg(2)
            },
        });
    }
    if let ReturnedArray::Neighbor(gaps) = case {
        // No consuming Mov on these calls. The final call at the same
        // destination must establish its own lifetime independently.
        for &padding in gaps {
            ops.push(I::Call {
                dst: ARRAY,
                func_id: 1,
                args: RegRange::default(),
            });
            ops.extend((0..padding).map(|_| I::Nop));
        }
    }
    let throwing = case == ReturnedArray::ThrowSecond;
    if throwing {
        ops.push(I::TryBegin { handler_offset: 0 });
    }
    let start = ops.len();
    ops.extend([
        I::Call {
            dst: ARRAY,
            func_id: 1,
            args: if throwing {
                RegRange::new(Reg(5), 1)
            } else {
                RegRange::default()
            },
        },
        I::Mov {
            dst: Reg(2),
            src: ARRAY,
        },
        I::LoadI {
            dst: Reg(0),
            value: 0,
        },
        I::GetE {
            dst: Reg(3),
            arr: Reg(2),
            idx: Reg(0),
        },
    ]);
    match case {
        ReturnedArray::Handler => ops.push(I::TryBegin { handler_offset: 4 }),
        ReturnedArray::CallerAlias => ops.push(I::Mov {
            dst: Reg(8),
            src: Reg(2),
        }),
        ReturnedArray::OpaqueMethod => ops.push(I::CallM {
            dst: Reg(4),
            receiver: Reg(3),
            method_id: module.intern_string("neg").0,
            args: RegRange::new(Reg(0), 0),
        }),
        _ => {}
    }
    ops.push(I::DropTyped {
        src: Reg(2),
        type_ref: array_type(),
    });
    if case == ReturnedArray::Handler {
        ops.extend([
            I::TryEnd,
            I::Jmp { offset: 4 },
            I::GetException { dst: Reg(4) },
            I::GetF {
                dst: Reg(7),
                obj: Reg(2),
                field_idx: 2,
            },
            I::Throw { error: Reg(4) },
        ]);
    }
    if case == ReturnedArray::LaterRead {
        ops.push(I::GetF {
            dst: Reg(7),
            obj: ARRAY,
            field_idx: 2,
        });
    }
    ops.extend([
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(5),
            src: Reg(5),
        },
        I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(4),
            a: Reg(5),
            b: Reg(6),
        },
    ]);
    ops.push(I::JmpIf {
        cond: Reg(4),
        offset: start as i32 - ops.len() as i32 + i32::from(case == ReturnedArray::Rebind),
    });
    if throwing {
        ops.push(I::TryEnd);
    }
    let callback = || I::DropTyped {
        src: Reg(4),
        type_ref: TypeRef::Concrete(OWNED),
    };
    if terminal {
        ops.push(
            if matches!(
                case,
                ReturnedArray::SlotInReceiver | ReturnedArray::OtherLoanInReceiver
            ) {
                // A reference to an unrelated slot leaves the result proof
                // intact but invalidates the numeric receiver at this call.
                I::RefLocal {
                    dst: Reg(9),
                    src: if case == ReturnedArray::SlotInReceiver {
                        ARRAY
                    } else {
                        Reg(5)
                    },
                }
            } else {
                I::LoadI {
                    dst: Reg(9),
                    value: 42,
                }
            },
        );
    }
    if destructor {
        // Store the incoming slot reference inside a record. By the time
        // cleanup runs a scan of the registers cannot discover that alias.
        ops.extend([
            I::New {
                dst: Reg(4),
                type_id: OWNED.0,
                field_count: 1,
            },
            I::SetF {
                obj: Reg(4),
                field_idx: 0,
                value: Reg(9),
            },
            I::LoadUnit { dst: Reg(9) },
        ]);
    }
    if case == ReturnedArray::HandlerDestructor {
        ops.push(I::TryBegin { handler_offset: 7 });
    }
    if unit_result || case == ReturnedArray::ScalarCleanup {
        ops.extend([
            I::TextExtended {
                sub_op: verum_vbc::instruction::TextSubOpcode::IntToText as u8,
                operands: vec![7, 3],
            },
            I::DropTyped {
                src: Reg(7),
                type_ref: TypeRef::Concrete(TypeId::TEXT),
            },
            I::LoadUnit { dst: Reg(8) },
            I::Mov {
                dst: Reg(7),
                src: Reg(8),
            },
        ]);
    }
    if case == ReturnedArray::LeakedResult {
        ops.push(I::Mov {
            dst: Reg(9),
            src: ARRAY,
        });
    }
    if guarded {
        ops.push(I::TryBegin { handler_offset: 4 });
    }
    if terminal || case == ReturnedArray::Destructor {
        ops.push(callback());
    }
    if guarded {
        ops.push(I::TryEnd);
    }
    if case == ReturnedArray::HandlerDestructor {
        ops.push(I::TryEnd);
    }
    ops.push(I::Ret {
        value: if unit_result { Reg(7) } else { Reg(3) },
    });
    if case == ReturnedArray::ExceptionalRead {
        // Even though this callback returns, an exception target could
        // independently inspect the original array after the terminal drop.
        ops.extend([
            I::GetException { dst: Reg(8) },
            I::GetF {
                dst: Reg(9),
                obj: ARRAY,
                field_idx: 2,
            },
            callback(),
            I::Throw { error: Reg(8) },
        ]);
    } else if guarded || case == ReturnedArray::HandlerDestructor {
        ops.extend([callback(), I::RethrowException]);
    }
    if throwing {
        ops[start - 1] = I::TryBegin {
            handler_offset: (ops.len() - start + 1) as i32,
        };
        ops.extend([
            I::GetException { dst: Reg(4) },
            I::GetF {
                dst: Reg(7),
                obj: ARRAY,
                field_idx: 2,
            },
            I::Ret { value: Reg(7) },
        ]);
    }
    caller.bytecode_length = encode_instructions_with_fixup(&ops, &mut module.bytecode) as u32;
    module.add_function(caller);
    let mut producer = FunctionDescriptor::new(module.intern_string("fresh"));
    producer.id = FunctionId(1);
    producer.register_count = 6;
    producer.return_type = array_type();
    if case == ReturnedArray::ReferenceAbi {
        producer.semantic_return = Some(TypeRef::reference(
            array_type(),
            Mutability::Immutable,
            CbgrTier::Tier0,
        ));
    }
    let mut make = pair(false);
    make.extend(nested.iter().cloned());
    if throwing {
        producer.params.push(ParamDescriptor {
            name: module.intern_string("iteration"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
        make.insert(
            0,
            I::Mov {
                dst: Reg(5),
                src: Reg(0),
            },
        );
        make.extend([
            I::CmpI {
                op: CompareOp::Eq,
                dst: Reg(4),
                a: Reg(5),
                b: Reg(0),
            },
            I::JmpIf {
                cond: Reg(4),
                offset: 2,
            },
            I::Throw { error: Reg(2) },
        ]);
    }
    if case == ReturnedArray::ProducerAlias {
        make.push(I::Mov {
            dst: Reg(5),
            src: ARRAY,
        });
    }
    if case == ReturnedArray::ViaLocal {
        make.extend([
            I::Mov {
                dst: Reg(4),
                src: ARRAY,
            },
            I::SetE {
                arr: Reg(4),
                idx: Reg(0),
                value: Reg(2),
            },
            I::Mov {
                dst: Reg(3),
                src: Reg(4),
            },
        ]);
    } else {
        make.push(I::Mov {
            dst: Reg(3),
            src: ARRAY,
        });
    }
    make.push(I::Ret { value: Reg(3) });
    producer.bytecode_offset = module.bytecode.len() as u32;
    encode_instructions_with_fixup(&make, &mut module.bytecode);
    producer.bytecode_length = module.bytecode.len() as u32 - producer.bytecode_offset;
    module.add_function(producer);
    if destructor {
        declare_drop(&mut module, terminal);
    }
    module
}

#[test]
fn a_returned_fixed_array_retires_at_the_next_result_or_caller_exit() {
    for case in [ReturnedArray::Plain, ReturnedArray::ViaLocal] {
        for (index, mut vm) in returned_loop(case).into_iter().enumerate() {
            for _ in 0..2 {
                let before = vm.state.heap.stats().clone();
                let live = vm.state.heap.allocated();
                assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(73));
                let after = vm.state.heap.stats();
                assert_eq!(after.total_allocs - before.total_allocs, 6);
                assert_eq!(
                    after.total_frees - before.total_frees,
                    if index == 0 { 0 } else { 6 },
                    "{case:?}"
                );
                assert_eq!(vm.state.heap.allocated() == live, index != 0);
            }
        }
    }
}

fn returned_with_helper(case: ReturnedArray, producer: bool, name: &str, trips: i64) -> VbcModule {
    let loop_body = [
        I::LoadI {
            dst: Reg(2),
            value: 73,
        },
        I::LoadI {
            dst: Reg(3),
            value: 0,
        },
        I::LoadI {
            dst: Reg(0),
            value: trips,
        },
        // Give the first comparison its own dispatch boundary.
        I::Nop,
        I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(5),
            a: Reg(3),
            b: Reg(0),
        },
        I::JmpNot {
            cond: Reg(5),
            offset: 4,
        },
        I::Call {
            dst: Reg(2),
            func_id: 2,
            args: RegRange::new(Reg(2), 1),
        },
        I::UnaryI {
            op: UnaryIntOp::Inc,
            dst: Reg(3),
            src: Reg(3),
        },
        I::Jmp { offset: -4 },
        I::LoadI {
            dst: Reg(0),
            value: 0,
        },
    ];
    let mut m = if producer {
        returned_module(case, &[], &loop_body)
    } else {
        returned_module(case, &loop_body, &[])
    };
    let mut f = FunctionDescriptor::new(m.intern_string(name));
    f.id = FunctionId(2);
    f.register_count = 2;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    f.params.push(ParamDescriptor {
        name: m.intern_string("n"),
        type_ref: f.return_type.clone(),
        ..Default::default()
    });
    f.bytecode_offset = m.bytecode.len() as u32;
    f.bytecode_length = encode_instructions_with_fixup(
        &[
            I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: Reg(1),
                src: Reg(0),
            },
            I::Ret { value: Reg(1) },
        ],
        &mut m.bytecode,
    ) as u32;
    assert_eq!(m.add_function(f), FunctionId(2));
    m.header.function_table_count = 3;
    m
}

#[test]
fn a_cold_return_helper_needs_positional_arguments_and_exclusive_ownership() {
    use ReturnedArray::{CallerAlias, ProducerAlias, ViaLocal};
    for producer in [false, true] {
        let alias = if producer { ProducerAlias } else { CallerAlias };
        for (case, name, kept) in [
            (ViaLocal, "increment", 0),
            (ViaLocal, "foreign.Char.make_ascii_uppercase", 6),
            (alias, "increment", 6),
        ] {
            let m = returned_with_helper(case, producer, name, 0);
            for mut vm in module_machines(m).into_iter().skip(1) {
                for _ in 0..2 {
                    let before = vm.state.heap.object_count();
                    assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(73));
                    assert_eq!(
                        vm.state.heap.object_count(),
                        before + kept,
                        "{producer} {case:?} {name}"
                    );
                }
            }
        }
    }
}

#[test]
fn a_native_helper_loop_preserves_returned_array_retirement() {
    use verum_vbc::{
        jit::{JitPolicy, host_supports_native_jit},
        typed_facts::TypedExecutionFacts,
    };
    if !host_supports_native_jit() {
        return;
    }
    for producer in [false, true] {
        let mut m = returned_with_helper(ReturnedArray::ViaLocal, producer, "increment", 4);
        m.typed_facts = TypedExecutionFacts::derive_for_module(&m);
        let mut vm = InterpreterImage::from_linked(m.into())
            .unwrap()
            .instantiate(InterpreterConfig {
                jit_policy: JitPolicy::AllowNative,
                timeout_ms: 0,
                max_instructions: 0,
                count_instructions: false,
                ..Default::default()
            })
            .unwrap();
        // The caller runs its prefix once; the producer runs once per pair
        // (3 times). With whole-function native compilation of fixed-array
        // producers (T6998), each producer call also completes natively with
        // returned-array handoff: `producer == false` records 1 caller OSR +
        // 3 native producer returns = 4, while `producer == true` runs the
        // helper loop inside each of the 3 native producer calls = 3.
        let (value, loops) = if producer { (77, 3) } else { (73, 4) };
        let before = vm.state.heap.object_count();
        for turn in 1..=2 {
            assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(value));
            let exits = vm.state.baseline_jit().unwrap().live_frame_exits();
            assert_eq!((exits.returned, exits.deoptimized), (turn * loops, 0));
            assert_eq!(vm.state.heap.object_count(), before, "{producer}");
        }
    }
}

// Independent temporaries in one caller share the bounded stack with
// nested frames. The prologue is deliberately placed after the body.
fn sibling_returns(count: u16, alias: bool) -> [Interpreter; 3] {
    let mut module = VbcModule::new("sibling_returns".into());
    let mut caller = FunctionDescriptor::new(module.intern_string("read_siblings"));
    caller.id = ID;
    caller.register_count = 2 * count + 4;
    caller.return_type = TypeRef::Concrete(TypeId::INT);
    let mut ops = List::from(vec![I::Jmp { offset: 0 }]);
    for i in 0..count {
        let dst = Reg(4 + 2 * i);
        ops.extend([
            I::Call {
                dst,
                func_id: 1,
                args: RegRange::default(),
            },
            I::Mov {
                dst: Reg(dst.0 + 1),
                src: dst,
            },
        ]);
    }
    for i in (0..count).rev() {
        let binding = Reg(5 + 2 * i);
        if i == 0 && alias {
            ops.push(I::Mov {
                dst: Reg(3),
                src: binding,
            });
        }
        ops.extend([
            I::GetE {
                dst: Reg(1),
                arr: binding,
                idx: Reg(0),
            },
            I::DropTyped {
                src: binding,
                type_ref: array_type(),
            },
            // The binding now has a new, observable scalar lifetime.
            I::Mov {
                dst: binding,
                src: Reg(1),
            },
        ]);
    }
    ops.push(I::Ret { value: Reg(5) });
    // A cold site in an unreachable block is not an earlier observer.
    ops.push(I::Call {
        dst: Reg(1),
        func_id: 1,
        args: RegRange::default(),
    });
    ops.push(I::Ret { value: Reg(1) });
    let target = ops.len() as i32;
    ops[0] = I::Jmp { offset: target };
    ops.extend([
        I::LoadI {
            dst: Reg(0),
            value: 0,
        },
        I::Jmp { offset: -target },
    ]);
    caller.bytecode_length = encode_instructions_with_fixup(&ops, &mut module.bytecode) as u32;
    module.add_function(caller);
    let mut producer = FunctionDescriptor::new(module.intern_string("make_pair"));
    producer.id = FunctionId(1);
    producer.register_count = 4;
    producer.return_type = array_type();
    let mut make = pair(false);
    make.extend([
        I::Mov {
            dst: Reg(3),
            src: ARRAY,
        },
        I::Ret { value: Reg(3) },
    ]);
    producer.bytecode_offset = module.bytecode.len() as u32;
    encode_instructions_with_fixup(&make, &mut module.bytecode);
    producer.bytecode_length = module.bytecode.len() as u32 - producer.bytecode_offset;
    module.add_function(producer);
    module_machines(module)
}

#[test]
fn returned_arrays_share_the_bound_and_prove_each_binding_lifetime_separately() {
    for (count, alias) in [(2, false), (2, true), (9, false)] {
        for (index, mut vm) in sibling_returns(count, alias).into_iter().enumerate() {
            for warm in [false, true] {
                let before = vm.state.heap.stats().clone();
                assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(73));
                let after = vm.state.heap.stats();
                let released = if index == 0 {
                    0
                } else if !warm {
                    // Every actual cold dispatch revokes earlier grants.
                    1
                } else {
                    u64::from(count.min(8)) - u64::from(alias)
                };
                assert_eq!(
                    after.total_allocs - before.total_allocs,
                    2 * u64::from(count)
                );
                assert_eq!(
                    after.total_frees - before.total_frees,
                    2 * released,
                    "{index} {count} {alias} {warm}"
                );
            }
        }
    }
}

// Every consumer receives its own array in the same register numbers. Its
// last read occurs only after the entire inner call chain has returned.
fn nested_returns(levels: u32, throwing: bool) -> [Interpreter; 3] {
    let mut module = VbcModule::new("nested_returns".into());
    for level in 0..=levels {
        let mut function = FunctionDescriptor::new(module.intern_string(&format!("level_{level}")));
        function.id = FunctionId(level);
        function.register_count = 6;
        let mut ops = List::new();
        if level == levels {
            function.return_type = array_type();
            ops = pair(false);
            ops.push(I::Mov {
                dst: Reg(3),
                src: ARRAY,
            });
        } else {
            function.return_type = TypeRef::Concrete(TypeId::INT);
            ops.extend([
                I::Call {
                    dst: ARRAY,
                    func_id: levels,
                    args: RegRange::default(),
                },
                I::Mov {
                    dst: Reg(2),
                    src: ARRAY,
                },
            ]);
            if level + 1 < levels {
                if level == 0 && throwing {
                    ops.push(I::TryBegin { handler_offset: 4 });
                }
                ops.push(I::Call {
                    dst: Reg(4),
                    func_id: level + 1,
                    args: RegRange::default(),
                });
                if level == 0 && throwing {
                    ops.extend([
                        I::TryEnd,
                        I::Jmp { offset: 2 },
                        I::GetException { dst: Reg(5) },
                    ]);
                }
            }
            ops.extend([
                I::LoadI {
                    dst: Reg(0),
                    value: 0,
                },
                I::GetE {
                    dst: Reg(3),
                    arr: Reg(2),
                    idx: Reg(0),
                },
                I::DropTyped {
                    src: Reg(2),
                    type_ref: array_type(),
                },
            ]);
        }
        ops.push(if throwing && level + 1 == levels {
            I::Throw { error: Reg(3) }
        } else {
            I::Ret { value: Reg(3) }
        });
        function.bytecode_offset = module.bytecode.len() as u32;
        encode_instructions_with_fixup(&ops, &mut module.bytecode);
        function.bytecode_length = module.bytecode.len() as u32 - function.bytecode_offset;
        module.add_function(function);
    }
    module_machines(module)
}

#[test]
fn nested_consumers_restore_outer_arrays_and_bound_simultaneous_grants() {
    for levels in [2u32, 3, 9] {
        for (index, mut vm) in nested_returns(levels, false).into_iter().enumerate() {
            // Each direct call must have actually selected its ordinary frame.
            assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(73));
            let before = vm.state.heap.stats().clone();
            assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(73));
            let after = vm.state.heap.stats();
            assert_eq!(
                after.total_allocs - before.total_allocs,
                2 * u64::from(levels)
            );
            let expected = if index == 0 {
                0
            } else {
                2 * u64::from(levels.min(8))
            };
            assert_eq!(
                after.total_frees - before.total_frees,
                expected,
                "{index} {levels}"
            );
        }
    }
}

#[test]
fn an_unwind_revokes_nested_returns_including_the_suspended_outer_frame() {
    for mut vm in nested_returns(3, true) {
        for _ in 0..2 {
            let before = vm.state.heap.stats().total_frees;
            assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(73));
            assert_eq!(vm.state.heap.stats().total_frees, before);
        }
    }
}

#[test]
fn resuming_after_an_inner_drop_cannot_retire_either_observed_pair() {
    for mut vm in nested_returns(2, false) {
        vm.execute_function(ID).unwrap();
        // Outer delivery and Mov (10), Call (1), inner delivery and Mov
        // (10), LoadI, GetE and DropTyped (3). Both temporaries are live.
        let limit = vm.state.global_instruction_count + 24;
        vm.state.config.max_instructions = limit;
        assert!(matches!(vm.execute_function(ID),
            Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1));
        let outer = backing_of(&vm, vm.state.registers.get(0, ARRAY), 2);
        let inner = observe_backing(&vm, 2);
        assert_ne!(inner, outer);
        vm.state.config.max_instructions = 0;
        vm.state.global_instruction_count = limit;
        assert_eq!(
            dispatch_loop_table(&mut vm.state).unwrap().try_as_i64(),
            Some(73)
        );
        assert_contents(&vm, outer, 2, 2);
        assert_contents(&vm, inner, 2, 2);
    }
}

#[test]
fn an_unproved_return_or_either_observable_frame_keeps_the_returned_storage() {
    for case in [
        ReturnedArray::ProducerAlias,
        ReturnedArray::PriorAddress,
        ReturnedArray::PriorBinding,
        ReturnedArray::Rebind,
        ReturnedArray::CallerAlias,
        ReturnedArray::OpaqueMethod,
        ReturnedArray::Handler,
        ReturnedArray::ReferenceAbi,
        ReturnedArray::LaterRead,
    ] {
        for mut vm in returned_loop(case) {
            let before = vm.state.heap.stats().total_frees;
            assert_eq!(
                vm.execute_function(ID).unwrap().try_as_i64(),
                Some(73),
                "{case:?}"
            );
            assert_eq!(vm.state.heap.stats().total_frees, before, "{case:?}");
        }
    }
}

#[test]
fn a_cached_negative_site_cannot_mask_a_neighboring_return() {
    // From resume PC 11, PC 43 repeats its low five bits. PCs 11, 45,
    // 79, 98 and 132 all addressed the same four-slot probe sequence.
    const GAPS: &[&[u8]] = &[&[27], &[29], &[29, 29, 14, 29]];
    for &gaps in GAPS {
        for (index, mut vm) in returned_loop(ReturnedArray::Neighbor(gaps))
            .into_iter()
            .enumerate()
        {
            for _ in 0..2 {
                let before = vm.state.heap.stats().clone();
                assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(73));
                let after = vm.state.heap.stats();
                assert_eq!(
                    after.total_allocs - before.total_allocs,
                    2 * (3 + gaps.len() as u64)
                );
                assert_eq!(
                    after.total_frees - before.total_frees,
                    if index == 0 { 0 } else { 6 }
                );
            }
        }
    }
}

#[test]
fn a_failed_second_call_does_not_retire_the_previous_result_visible_to_its_handler() {
    for mut vm in returned_loop(ReturnedArray::ThrowSecond) {
        let before = vm.state.heap.stats().clone();
        let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
        assert_contents(&vm, data, 2, 2);
        let after = vm.state.heap.stats();
        assert_eq!(after.total_allocs - before.total_allocs, 4);
        assert_eq!(after.total_frees, before.total_frees);
    }
}

#[test]
fn interruption_in_either_frame_revokes_returned_array_retirement() {
    // The first pair is complete at instruction 8. It crosses Ret at 11
    // and the caller drops its binding at 15, leaving the temporary live.
    for limit in [8, 11, 15] {
        for mut vm in returned_loop(ReturnedArray::Plain) {
            vm.state.config.max_instructions = limit;
            assert!(
                matches!(vm.execute_function(ID), Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit+1)
            );
            let observed = observe_backing(&vm, 2);
            vm.state.config.max_instructions = 0;
            vm.state.global_instruction_count = limit;
            assert_eq!(
                dispatch_loop_table(&mut vm.state).unwrap().try_as_i64(),
                Some(73)
            );
            assert_contents(&vm, observed, 2, 2);
        }
    }
}

#[test]
fn a_terminal_cleanup_needs_a_fresh_unit_result_no_user_drop_and_remaining_fuel() {
    for case in [
        ReturnedArray::Cleanup,
        ReturnedArray::ScalarCleanup,
        ReturnedArray::Destructor,
        ReturnedArray::HandlerDestructor,
    ] {
        for extra in [0, 1] {
            for (index, mut vm) in returned_loop(case).into_iter().enumerate() {
                // Stop before the unrelated destructor would run. Even a
                // callback reachable only during unwind prohibits retirement.
                let handler = u64::from(case == ReturnedArray::HandlerDestructor);
                let destructor = handler != 0 || case == ReturnedArray::Destructor;
                let prefix = 2 + 3 * 16 + 3 * u64::from(destructor) + handler;
                let limit = vm.state.global_instruction_count + prefix + 2 + extra;
                vm.state.config.max_instructions = limit;
                let outcome = if destructor {
                    vm.state.call_stack.push_frame(ID, 10, 0, Reg(0)).unwrap();
                    let base = vm.state.registers.push_frame(10);
                    let slot = base + u32::from(ARRAY.0);
                    let (generation, _) = vm.state.registers.get_generation_epoch(slot);
                    vm.state
                        .set_reg(Reg(9), Value::cbgr_regref(slot, generation, false));
                    dispatch_loop_table(&mut vm.state)
                } else {
                    vm.execute_function(ID)
                };
                assert!(matches!(
                    outcome,
                    Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1
                ));
                let retired = index != 0 && case == ReturnedArray::Cleanup && extra == 1;
                assert_eq!(
                    vm.state.get_reg(ARRAY).is_unit(),
                    retired,
                    "{case:?} {index} {extra}"
                );
                if !retired {
                    let data = observe_backing(&vm, 2);
                    assert_contents(&vm, data, 2, 2);
                }
            }
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
enum BorrowUse {
    Read,
    CounterPrefix,
    CounterBackedge,
    CounterAddress,
    FinalDrop,
    ScopeExit,
    Rebind,
    OpaqueAfterScope,
    FormattingAfterScope,
    IncomingSlot,
    NestedArray,
    ColdHelper { intercepted: bool },
    CallerMath { alias: bool, intercepted: bool },
    CalleeAlias,
    CallerAlias,
    Handler,
    Rethrow,
    OpaqueMethod,
    LaterAddress,
}

fn borrowed_loop(usage: BorrowUse) -> [Interpreter; 3] {
    borrowed_loop_with_receiver(usage, None)
}

fn borrowed_loop_with_receiver(usage: BorrowUse, prior: Option<Reg>) -> [Interpreter; 3] {
    let mut module = VbcModule::new("loans".into());
    let mut owner = FunctionDescriptor::new(module.intern_string("fill"));
    owner.id = ID;
    owner.return_type = TypeRef::Concrete(if usage == BorrowUse::FinalDrop {
        TypeId::UNIT
    } else {
        TypeId::INT
    });
    owner.register_count = 12;
    let mut ops = List::from_single(I::LoadI { dst: Reg(8), value: 0 });
    let prior_read = if matches!(
        usage,
        BorrowUse::CounterPrefix | BorrowUse::CounterBackedge | BorrowUse::CounterAddress
    ) {
        // r1's previous lifetime computes the actual trip count. The last
        // read is a separate target, before any overwrite by NewList.
        ops.push(I::LoadI { dst: ARRAY, value: 0 });
        for _ in 0..3 {
            ops.push(I::UnaryI { op: UnaryIntOp::Inc, dst: ARRAY, src: ARRAY });
        }
        ops.push(if usage == BorrowUse::CounterAddress {
            I::Ref { dst: Reg(11), src: ARRAY }
        } else {
            I::LoadUnit { dst: Reg(11) }
        });
        let read = ops.len();
        ops.push(I::Mov { dst: Reg(9), src: ARRAY });
        Some(read)
    } else {
        ops.push(I::LoadI { dst: Reg(9), value: 3 });
        None
    };
    if let Some(receiver) = prior {
        assert_eq!(usage, BorrowUse::FinalDrop);
        owner.register_count = 26;
        // Retain the same object for the terminal destructor. Its method
        // supplies the loop bound through an actual mutable receiver loan.
        ops.extend([
            I::New { dst: receiver, type_id: OWNED.0, field_count: 1 },
            I::SetF { obj: receiver, field_idx: 0, value: Reg(9) },
            I::LoadI { dst: Reg(9), value: 0 },
            I::BindMethodReceiver { type_ref: TypeRef::Concrete(OWNED) },
            I::CallM {
                dst: Reg(9),
                receiver,
                method_id: module.intern_string("dyn:loans.Bound.limit").0,
                args: RegRange::default(),
            },
            I::Mov { dst: Reg(11), src: receiver },
            I::LoadUnit { dst: receiver },
        ]);
    }
    let start = ops.len();
    let mut fill = repeat_ops(49, 0);
    fill.truncate(11);
    ops.extend(fill);
    let binding = ops.len();
    let method = if usage == BorrowUse::OpaqueMethod {
        "neg"
    } else {
        "to_f64"
    };
    ops.extend([
        I::Mov {
            dst: Reg(5),
            src: ARRAY,
        },
        I::LoadI {
            dst: Reg(3),
            value: 0,
        },
        I::SetE {
            arr: Reg(5),
            idx: Reg(3),
            value: Reg(8),
        },
    ]);
    if let BorrowUse::CallerMath { alias, .. } = usage {
        // Execute the exact unary operation. Also inspect a skipped
        // alternate and a direct site which cannot populate the cache.
        ops.extend([
            I::LoadF {
                dst: Reg(10),
                value: 3.0,
            },
            I::MathExtended {
                sub_op: verum_vbc::instruction::MathSubOpcode::LogF64 as u8,
                operands: vec![10, 10],
            },
            I::Jmp { offset: 3 },
            I::MathExtended {
                sub_op: verum_vbc::instruction::MathSubOpcode::LogF64 as u8,
                operands: vec![10, if alias { 5 } else { 10 }],
            },
            I::Call {
                dst: Reg(10),
                func_id: 2,
                args: RegRange::new(Reg(8), 1),
            },
        ]);
    }
    if matches!(usage, BorrowUse::Handler | BorrowUse::Rethrow) {
        // Handler reads the call temporary via Mov. Rethrow exits without
        // reading that register. Normal execution is identical in both.
        ops.push(I::TryBegin {
            handler_offset: if usage == BorrowUse::Rethrow { 6 } else { 5 },
        });
    }
    ops.extend([
        I::Ref {
            dst: Reg(6),
            src: Reg(5),
        },
        I::Mov {
            dst: Reg(7),
            src: Reg(6),
        },
        I::Call {
            dst: Reg(6),
            func_id: 1,
            args: RegRange::new(Reg(7), 1),
        },
    ]);
    if matches!(usage, BorrowUse::Handler | BorrowUse::Rethrow) {
        ops.push(I::TryEnd);
    }
    if usage == BorrowUse::Rethrow {
        ops.extend([I::Jmp { offset: 2 }, I::RethrowException]);
    }
    ops.extend([
        I::Mov {
            dst: Reg(4),
            src: Reg(6),
        },
        // Int.neg has no operand proof. A later proved numeric dispatch
        // must not reinstate the revoked grant.
        I::CallM {
            dst: Reg(10),
            receiver: Reg(4),
            method_id: module.intern_string(method).0,
            args: RegRange::new(Reg(2), 0),
        },
        I::CallM {
            dst: Reg(10),
            receiver: Reg(10),
            method_id: module.intern_string("abs").0,
            args: RegRange::default(),
        },
    ]);
    if usage == BorrowUse::CallerAlias {
        ops.push(I::Mov {
            dst: Reg(10),
            src: Reg(7),
        });
    }
    let scoped = matches!(
        usage,
        BorrowUse::ScopeExit
            | BorrowUse::Rebind
            | BorrowUse::OpaqueAfterScope
            | BorrowUse::FormattingAfterScope
            | BorrowUse::IncomingSlot
    );
    if scoped {
        ops.push(I::TryBegin { handler_offset: 4 });
    }
    ops.push(I::DropTyped {
        src: Reg(5),
        type_ref: fixed_ints(),
    });
    if let Some(read) = prior_read {
        // Only the target differs. Neither cold edge is taken, but the
        // first one can expose the new owner to the old Mov.
        let target = if usage == BorrowUse::CounterBackedge { read } else { start };
        ops.push(I::LoadFalse { dst: Reg(10) });
        ops.push(I::JmpIf {
            cond: Reg(10),
            offset: target as i32 - ops.len() as i32,
        });
    }
    if scoped {
        // The borrow is dead at TryEnd, but r1 still owns the temporary.
        // A later, independent cleanup can release it only with a proven
        // terminal continuation and no externally supplied slot loan.
        ops.extend([
            I::TryEnd,
            I::Jmp { offset: 2 },
            I::RethrowException,
            I::TextExtended {
                sub_op: verum_vbc::instruction::TextSubOpcode::IntToText as u8,
                operands: vec![10, 6],
            },
            I::DropTyped {
                src: Reg(10),
                type_ref: TypeRef::Concrete(TypeId::TEXT),
            },
        ]);
        if usage == BorrowUse::Rebind {
            // Even an untaken edge back to the Mov needs the original owner.
            ops.push(I::LoadFalse { dst: Reg(10) });
            ops.push(I::JmpIf {
                cond: Reg(10),
                offset: binding as i32 - ops.len() as i32,
            });
        } else if usage == BorrowUse::OpaqueAfterScope {
            // Discharging the ticket before this call would lose its guard.
            ops.push(I::CallM {
                dst: Reg(10),
                receiver: Reg(4),
                method_id: module.intern_string("neg").0,
                args: RegRange::new(Reg(2), 0),
            });
        } else if usage == BorrowUse::FormattingAfterScope {
            // A different operand can still name the owner by slot number.
            ops.push(I::DebugPrint { value: Reg(11) });
        }
        ops.extend([
            I::LoadUnit { dst: Reg(9) },
            I::Mov {
                dst: Reg(6),
                src: Reg(9),
            },
            I::Ret {
                value: if usage == BorrowUse::IncomingSlot {
                    Reg(11)
                } else {
                    Reg(6)
                },
            },
        ]);
    }
    if usage == BorrowUse::LaterAddress {
        ops.push(I::GetF {
            dst: Reg(10),
            obj: ARRAY,
            field_idx: 2,
        });
    }
    if !scoped {
        ops.extend([
            I::UnaryI {
                op: UnaryIntOp::Inc,
                dst: Reg(8),
                src: Reg(8),
            },
            I::CmpI {
                op: CompareOp::Lt,
                dst: Reg(4),
                a: Reg(8),
                b: Reg(9),
            },
        ]);
        ops.push(I::JmpIf {
            cond: Reg(4),
            offset: start as i32 - ops.len() as i32,
        });
        if usage == BorrowUse::FinalDrop {
            if prior.is_none() {
                ops.extend([
                    I::New {
                        dst: Reg(4),
                        type_id: OWNED.0,
                        field_count: 1,
                    },
                    I::SetF {
                        obj: Reg(4),
                        field_idx: 0,
                        value: Reg(8),
                    },
                ]);
            }
            let drop = || I::DropTyped {
                src: if prior.is_some() { Reg(11) } else { Reg(4) },
                type_ref: TypeRef::Concrete(OWNED),
            };
            ops.extend([
                I::TryBegin { handler_offset: 4 },
                drop(),
                I::TryEnd,
                I::RetV,
                drop(),
                I::RethrowException,
            ]);
        } else {
            ops.push(I::Ret {
                value: if usage == BorrowUse::LaterAddress {
                    Reg(10)
                } else {
                    Reg(6)
                },
            });
        }
    }
    owner.bytecode_length = encode_instructions_with_fixup(&ops, &mut module.bytecode) as u32;
    module.add_function(owner);

    let mut reader = FunctionDescriptor::new(module.intern_string("first"));
    reader.id = FunctionId(1);
    reader.register_count = 9;
    reader.params.push(ParamDescriptor {
        name: module.intern_string("input"),
        type_ref: TypeRef::reference(fixed_ints(), Mutability::Immutable, CbgrTier::Tier0),
        ..Default::default()
    });
    if usage == BorrowUse::NestedArray {
        // An erased array ABI can still carry a declaration-owned borrow.
        reader.semantic_params = Some(List::from(vec![Some(reader.params[0].type_ref.clone())]));
        reader.params[0].type_ref = fixed_ints();
    }
    reader.return_type = TypeRef::Concrete(TypeId::INT);
    let mut read = List::from(vec![
        I::LoadI {
            dst: Reg(7),
            value: 0,
        },
        I::GetE {
            dst: Reg(8),
            arr: Reg(0),
            idx: Reg(7),
        },
    ]);
    if matches!(usage, BorrowUse::NestedArray | BorrowUse::ColdHelper { .. }) {
        let mut nested = private_array([]);
        // The repeat bound must not overwrite the borrowed parameter.
        nested[0] = I::LoadI {
            dst: Reg(6),
            value: 49,
        };
        nested[5] = I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(4),
            a: Reg(3),
            b: Reg(6),
        };
        nested.pop();
        read.extend(nested);
    }
    if let BorrowUse::ColdHelper { .. } = usage {
        // No handler can populate this call site, even after repeated runs.
        read.extend([
            I::Jmp { offset: 2 },
            I::Call {
                dst: Reg(7),
                func_id: 2,
                args: RegRange::new(Reg(8), 1),
            },
        ]);
    }
    if usage == BorrowUse::CalleeAlias {
        read.push(I::Mov {
            dst: Reg(7),
            src: Reg(0),
        });
    }
    read.push(I::Ret { value: Reg(8) });
    reader.bytecode_offset = module.bytecode.len() as u32;
    encode_instructions_with_fixup(&read, &mut module.bytecode);
    reader.bytecode_length = module.bytecode.len() as u32 - reader.bytecode_offset;
    module.add_function(reader);
    if let BorrowUse::ColdHelper { intercepted } | BorrowUse::CallerMath { intercepted, .. } = usage {
        let name = if intercepted {
            "foreign.Char.make_ascii_uppercase"
        } else {
            "identity"
        };
        let mut helper = FunctionDescriptor::new(module.intern_string(name));
        helper.id = FunctionId(2);
        helper.register_count = 1;
        helper.params.push(ParamDescriptor {
            name: module.intern_string("value"),
            type_ref: TypeRef::Concrete(TypeId::INT),
            ..Default::default()
        });
        helper.return_type = TypeRef::Concrete(TypeId::INT);
        helper.bytecode_offset = module.bytecode.len() as u32;
        helper.bytecode_length =
            encode_instructions_with_fixup(&[I::Ret { value: Reg(0) }], &mut module.bytecode)
                as u32;
        module.add_function(helper);
    }
    if usage == BorrowUse::FinalDrop {
        declare_drop(&mut module, true);
        if prior.is_some() {
            declare_loop_bound(&mut module);
        }
    }
    module_machines(module)
}

fn declare_loop_bound(module: &mut VbcModule) {
    use verum_vbc::types::{ProtocolId, ProtocolImpl, TypeDescriptor, TypeKind, VariantDescriptor};

    let mut protocol = TypeDescriptor {
        id: TypeId(OWNED.0 + 1),
        name: module.intern_string("Bound"),
        kind: TypeKind::Protocol,
        ..Default::default()
    };
    protocol.variants.push(VariantDescriptor {
        name: module.intern_string("limit"),
        ..Default::default()
    });
    let mut limit = FunctionDescriptor::new(module.intern_string("Owner.limit"));
    limit.id = FunctionId(module.functions.len() as u32);
    limit.parent_type = Some(OWNED);
    limit.has_source_body = true;
    limit.register_count = 2;
    let receiver = TypeRef::reference(TypeRef::Concrete(OWNED), Mutability::Mutable, CbgrTier::Tier0);
    limit.params.push(ParamDescriptor {
        name: module.intern_string("self"),
        type_ref: receiver.clone(),
        ..Default::default()
    });
    limit.semantic_params = Some(List::from_single(Some(receiver)));
    limit.return_type = TypeRef::Concrete(TypeId::INT);
    limit.semantic_return = Some(limit.return_type.clone());
    limit.bytecode_offset = module.bytecode.len() as u32;
    limit.bytecode_length = encode_instructions_with_fixup(
        &[
            I::GetF { dst: Reg(1), obj: Reg(0), field_idx: 0 },
            I::Ret { value: Reg(1) },
        ],
        &mut module.bytecode,
    ) as u32;
    module.types[0].protocols.push(ProtocolImpl {
        protocol: ProtocolId(protocol.id.0),
        methods: vec![limit.id.0],
        source_implementation: None,
        application: None,
        associated_types: Default::default(),
        protocol_args_text: Default::default(),
        type_param_fn_bounds: Default::default(),
    });
    module.add_function(limit);
    module.types.push(protocol);
    module.header.type_table_count = module.types.len() as u32;
}

#[test]
fn terminal_glue_distinguishes_a_receiver_collision_from_use_of_the_producer() {
    let mut steps = None;
    // r25 collides with ARRAY (r1) in the frame summary. r24 is disjoint.
    // Using ARRAY itself earlier must still fail whole-function confinement.
    for receiver in [Reg(24), Reg(25), ARRAY] {
        for (index, mut vm) in borrowed_loop_with_receiver(BorrowUse::FinalDrop, Some(receiver))
            .into_iter()
            .enumerate()
        {
            assert!(vm.execute_function(ID).unwrap().is_unit());
            let before = vm.state.heap.stats().clone();
            let live = vm.state.heap.allocated();
            let start = vm.state.global_instruction_count;
            assert!(vm.execute_function(ID).unwrap().is_unit());
            let charged = vm.state.global_instruction_count - start;
            assert_eq!(*steps.get_or_insert(charged), charged);
            let after = vm.state.heap.stats();
            // Three four-allocation arrays, plus the original receiver.
            assert_eq!(after.total_allocs - before.total_allocs, 13);
            let freed = match (index, receiver) {
                (0, _) => 1,
                (_, ARRAY) => 7, // receiver plus the six superseded buffers
                _ => 13,
            };
            assert_eq!(after.total_frees - before.total_frees, freed, "{receiver:?} {index}");
            assert_eq!(vm.state.heap.allocated() == live, freed == 13);
        }
    }
}

#[test]
fn borrowed_array_reuse_excludes_only_a_disjoint_scalar_prefix() {
    const PAIR: usize = 2 * OBJECT_HEADER_SIZE + (3 + 64) * size_of::<Value>();
    const CHARGE: usize = 4 * OBJECT_HEADER_SIZE + (3 + 16 + 32 + 64) * size_of::<Value>();
    // Counter setup, three fills with reader and both branches, final Ret.
    const STEPS: u64 = 7 + 3 * (301 + 13 + 2 + 3) + 1;
    for usage in [
        BorrowUse::CounterPrefix,
        BorrowUse::CounterBackedge,
        BorrowUse::CounterAddress,
    ] {
        for (index, mut vm) in borrowed_loop(usage).into_iter().enumerate() {
            let objects = vm.state.heap.object_count();
            let bytes = vm.state.heap.allocated();
            let freed = vm.state.heap.stats().total_frees;
            // Capture every invocation before asserting the live trajectory.
            // A whole-function veto would retain 6, 12, 18, 24 objects.
            let mut samples = [(0, 0, 0); 4];
            for sample in &mut samples {
                let start = vm.state.global_instruction_count;
                let before = vm.state.heap.stats().clone();
                assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(2));
                assert_eq!(vm.state.global_instruction_count - start, STEPS);
                let heap = &vm.state.heap;
                assert_eq!(heap.stats().total_allocs - before.total_allocs, 12);
                assert_eq!(heap.stats().total_bytes - before.total_bytes, 3 * CHARGE as u64);
                *sample = (
                    heap.object_count() - objects,
                    heap.allocated() - bytes,
                    heap.stats().total_frees - freed,
                );
            }
            let expected: [_; 4] = std::array::from_fn(|i| {
                let calls = i + 1;
                if index == 0 {
                    // Validation alone supplies no image-local release authority.
                    (12 * calls, 3 * calls * CHARGE, 0)
                } else {
                    // The first handoff is cold. Each refused invocation
                    // keeps three pairs but retires the superseded buffers.
                    let pairs = if usage == BorrowUse::CounterPrefix { 1 } else { 3 * calls };
                    (2 * pairs, pairs * PAIR, (12 * calls - 2 * pairs) as u64)
                }
            });
            assert_eq!(samples, expected, "{usage:?} image={index}");
        }
    }
}

#[test]
fn a_read_only_call_allows_retirement_at_the_next_constructor_and_exit() {
    for usage in [BorrowUse::Read, BorrowUse::NestedArray, BorrowUse::Rethrow] {
        for (index, mut vm) in borrowed_loop(usage).into_iter().enumerate() {
            for cold in [true, false] {
                let before = vm.state.heap.stats().clone();
                let live = vm.state.heap.allocated();
                assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(2));
                let heap = &vm.state.heap;
                let allocated = if usage == BorrowUse::NestedArray {
                    24
                } else {
                    12
                };
                assert_eq!(heap.stats().total_allocs - before.total_allocs, allocated);
                // A cold site lacks an ordinary direct-call witness until
                // after the first completed invocation.
                let freed = if index == 0 {
                    0
                } else {
                    allocated - 2 * u64::from(cold)
                };
                assert_eq!(
                    heap.stats().total_frees - before.total_frees,
                    freed,
                    "{usage:?}"
                );
                if index != 0 && !cold {
                    assert_eq!(heap.allocated(), live);
                }
            }
        }
    }
}

#[test]
fn returning_an_array_across_scalar_math_still_requires_exclusive_operands() {
    use verum_vbc::instruction::MathSubOpcode::{LogF64, SinF64};
    for (case, op, kept) in [
        (ReturnedArray::ViaLocal, LogF64, 0),
        (ReturnedArray::CallerAlias, LogF64, 6),
        (ReturnedArray::ViaLocal, SinF64, 6),
    ] {
        let prefix = [
            I::LoadF {
                dst: Reg(7),
                value: 3.0,
            },
            I::MathExtended {
                sub_op: op as u8,
                operands: vec![8, 7],
            },
        ];
        for mut vm in module_machines(returned_module(case, &prefix, &[]))
            .into_iter()
            .skip(1)
        {
            for _ in 0..2 {
                let before = vm.state.heap.object_count();
                assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(73));
                assert_eq!(
                    vm.state.heap.object_count(),
                    before + kept,
                    "{case:?} {op:?}"
                );
            }
        }
    }
}

#[test]
fn borrowed_array_guards_separate_math_operands_and_unvisited_call_sites() {
    // Neither an unreachable read of the binding nor an opaque helper
    // has a confinement proof. A cold positional helper needs no history.
    for (alias, intercepted) in [(false, false), (true, false), (false, true)] {
        let usage = BorrowUse::CallerMath { alias, intercepted };
        for mut vm in borrowed_loop(usage).into_iter().skip(1) {
            for cold in [true, false, false] {
                let before = vm.state.heap.object_count();
                assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(2));
                // The first actual handoff still requires its own witness.
                let kept = if alias || intercepted {
                    6
                } else {
                    2 * usize::from(cold)
                };
                assert_eq!(vm.state.heap.object_count(), before + kept, "{usage:?}");
            }
        }
    }
}

#[test]
fn a_cold_nested_call_needs_an_exact_route_for_both_arrays() {
    for intercepted in [false, true] {
        for mut vm in borrowed_loop(BorrowUse::ColdHelper { intercepted })
            .into_iter()
            .skip(1)
        {
            for cold in [true, false, false] {
                let before = vm.state.heap.object_count();
                assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(2));
                // Three outer and three inner pairs. The first outer loan
                // still lacks an observed handoff until the reader is called.
                let kept = if intercepted {
                    12
                } else {
                    2 * usize::from(cold)
                };
                assert_eq!(vm.state.heap.object_count(), before + kept);
            }
        }
    }
}

#[test]
fn a_warm_reader_cannot_authorize_retirement_on_a_replacement_image() {
    for mut vm in borrowed_loop(BorrowUse::Read).into_iter().skip(1) {
        assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(2));
        let warm = vm.state.heap.stats().total_frees;
        assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(2));
        assert_eq!(vm.state.heap.stats().total_frees - warm, 12);

        // Keep even the bytecode and every local ID identical. A host
        // replacement is not an admission of the new image.
        vm.state.module = std::sync::Arc::new((*vm.state.module).clone());
        let before = vm.state.heap.stats().total_frees;
        assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(2));
        assert_eq!(vm.state.heap.stats().total_frees, before);
    }
}

#[test]
fn repeated_loan_fill_preserves_peak_and_skips_only_covered_reservations() {
    for covered in [false, true] {
        for mut vm in borrowed_loop(BorrowUse::Read).into_iter().skip(1) {
            vm.state.config.timeout_ms = 0;
            vm.state.config.max_instructions = 0;
            assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(2));
            if covered {
                let padding = vm.state.heap.alloc(TypeId::UNIT, 4096).unwrap();
                // SAFETY: fresh private bytes never published to the guest.
                unsafe { vm.state.heap.free(padding) };
            }
            let before = vm.state.heap.stats().clone();
            let live = vm.state.heap.allocated();
            assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(2));
            let after = vm.state.heap.stats();
            assert_eq!(after.total_allocs - before.total_allocs, 12);
            assert_eq!(after.total_frees - before.total_frees, 12);
            assert_eq!(after.peak_bytes, before.peak_bytes);
            assert_eq!(vm.state.heap.allocated(), live);
            // The first fill has no predecessor. The remaining two keep
            // their initial backing whenever overlap would set a new peak.
            assert_eq!(
                after.elided_allocs - before.elided_allocs,
                if covered { 6 } else { 4 }
            );
        }
    }
}

#[test]
fn interruption_after_the_read_and_drop_revokes_the_overwrite_grant() {
    for (index, mut vm) in borrowed_loop(BorrowUse::Read).into_iter().enumerate() {
        let before = vm.state.heap.stats().total_frees;
        // Two initial operations. Each pass fills the array (301), then
        // binds, updates, calls the reader and drops (13). Three operations
        // on the first back edge. Stop before the second back edge.
        let limit = 2 + 2 * (301 + 13) + 3;
        vm.state.config.max_instructions = limit;
        assert!(matches!(
            vm.execute_function(ID),
            Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1
        ));
        assert!(vm.state.get_reg(Reg(5)).is_unit());
        let observed = observe_backing(&vm, 49);
        let first = |vm: &Interpreter| {
            let data = vm
                .state
                .heap
                .get_object(observed)
                .expect("observed backing");
            Value::from_bits(u64::from_ne_bytes(
                data.data_slice()[..8].try_into().unwrap(),
            ))
            .try_as_i64()
        };
        assert_eq!(first(&vm), Some(1));
        vm.state.config.max_instructions = 0;
        vm.state.global_instruction_count = limit;
        assert_eq!(
            dispatch_loop_table(&mut vm.state).unwrap().try_as_i64(),
            Some(2)
        );
        assert_eq!(first(&vm), Some(1));
        // Only the last complete pass may release its owner and backing.
        assert_eq!(
            vm.state.heap.stats().total_frees - before,
            if index == 0 { 0 } else { 8 }
        );
    }
}

#[test]
fn only_a_dead_temporary_can_be_retired_at_a_completed_scope() {
    for usage in [
        BorrowUse::ScopeExit,
        BorrowUse::Rebind,
        BorrowUse::OpaqueAfterScope,
        BorrowUse::FormattingAfterScope,
        BorrowUse::IncomingSlot,
    ] {
        for extra in [0, 1] {
            for (index, mut vm) in borrowed_loop(usage).into_iter().enumerate() {
                vm.execute_function(ID).unwrap();
                // Initialization, fill, read and drop, TryBegin/TryEnd,
                // jump, format, text drop. At the immediate limit leave
                // the original frame intact.
                let limit = vm.state.global_instruction_count + 2 + 301 + 13 + 5 + extra;
                vm.state.config.max_instructions = limit;
                assert!(matches!(
                    vm.execute_function(ID),
                    Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1
                ));
                assert!(vm.state.get_reg(Reg(5)).is_unit());
                let retired = index != 0 && usage == BorrowUse::ScopeExit && extra == 1;
                assert_eq!(
                    vm.state.get_reg(ARRAY).is_unit(),
                    retired,
                    "{usage:?} {extra}"
                );
                if !retired {
                    let address = observe_backing(&vm, 49);
                    assert!(vm.state.heap.get_object(address).is_some());
                }
            }
        }
    }
}

#[test]
fn borrowed_storage_survives_an_incoming_reference_across_terminal_cleanup() {
    // Even a Unit return does not justify changing an externally borrowed
    // register. Stop just past the successful text drop to inspect it.
    for mut vm in borrowed_loop(BorrowUse::ScopeExit) {
        vm.execute_function(ID).unwrap();
        vm.state.call_stack.push_frame(ID, 12, 0, Reg(0)).unwrap();
        let base = vm.state.registers.push_frame(12);
        let slot = base + u32::from(ARRAY.0);
        let (generation, _) = vm.state.registers.get_generation_epoch(slot);
        vm.state
            .set_reg(Reg(11), Value::cbgr_regref(slot, generation, false));
        let limit = vm.state.global_instruction_count + 2 + 301 + 13 + 5 + 1;
        vm.state.config.max_instructions = limit;
        assert!(matches!(
            dispatch_loop_table(&mut vm.state),
            Err(InterpreterError::InstructionLimitExceeded { count, .. }) if count == limit + 1
        ));
        let address = observe_backing(&vm, 49);
        assert!(vm.state.heap.get_object(address).is_some());
    }
    // Returning the reference must stabilize the array itself.
    for mut vm in borrowed_loop(BorrowUse::IncomingSlot) {
        vm.execute_function(ID).unwrap();
        vm.state.call_stack.push_frame(ID, 12, 0, Reg(0)).unwrap();
        let base = vm.state.registers.push_frame(12);
        let slot = base + u32::from(ARRAY.0);
        let (generation, _) = vm.state.registers.get_generation_epoch(slot);
        vm.state
            .set_reg(Reg(11), Value::cbgr_regref(slot, generation, false));
        let result = dispatch_loop_table(&mut vm.state).unwrap();
        assert!(result.is_thin_ref());
        let escaped = *vm.state.escape_cells.last_mut().unwrap().get_mut();
        let backing = backing_of(&vm, escaped, 49);
        let bytes = vm.state.heap.get_object(backing).unwrap();
        assert_eq!(
            &bytes.data_slice()[..8],
            &Value::from_i64(0).to_bits().to_ne_bytes()
        );
    }
}

#[test]
fn another_use_opaque_method_or_handler_pins_each_borrowed_array() {
    for usage in [
        BorrowUse::CalleeAlias,
        BorrowUse::CallerAlias,
        BorrowUse::Handler,
        BorrowUse::OpaqueMethod,
        BorrowUse::LaterAddress,
    ] {
        for (index, mut vm) in borrowed_loop(usage).into_iter().enumerate() {
            let before = vm.state.heap.stats().total_frees;
            let value = vm.execute_function(ID).unwrap().try_as_i64().unwrap();
            if usage == BorrowUse::LaterAddress {
                let last = vm.state.heap.get_object(value as *mut u8).unwrap();
                assert_eq!(
                    &last.data_slice()[..8],
                    &Value::from_i64(2).to_bits().to_ne_bytes()
                );
            } else {
                assert_eq!(value, 2);
            }
            assert_eq!(
                vm.state.heap.stats().total_frees - before,
                if index == 0 { 0 } else { 6 },
                "{usage:?}"
            );
        }
    }
}

#[test]
fn a_private_array_and_its_final_storage_die_at_frame_exit() {
    let ops = private_array([
        I::LoadI {
            dst: Reg(3),
            value: 12,
        },
        I::SetE {
            arr: Reg(5),
            idx: Reg(3),
            value: Reg(0),
        },
        I::GetE {
            dst: Reg(4),
            arr: Reg(5),
            idx: Reg(3),
        },
    ]);
    for (index, mut vm) in machines(&ops, TypeId::INT).into_iter().enumerate() {
        for counted in [true, false] {
            vm.state.config.count_instructions = counted;
            let before = vm.state.heap.stats().clone();
            let live = vm.state.heap.allocated();
            assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(49));
            let heap = &vm.state.heap;
            assert_eq!(heap.stats().total_allocs - before.total_allocs, 4);
            assert_eq!(
                heap.stats().total_frees - before.total_frees,
                if index == 0 { 0 } else { 4 }
            );
            let charged = 4 * OBJECT_HEADER_SIZE + (3 + 16 + 32 + 64) * size_of::<Value>();
            assert_eq!(
                heap.stats().total_bytes - before.total_bytes,
                charged as u64
            );
            assert_eq!(
                heap.allocated() - live,
                if index == 0 { charged } else { 0 }
            );
        }
    }
}

#[test]
fn returning_an_independent_copy_does_not_pin_the_private_source() {
    let ops = private_array([
        I::CloneTyped {
            dst: Reg(3),
            src: Reg(5),
            type_ref: fixed_ints(),
        },
        I::GetF {
            dst: Reg(4),
            obj: Reg(3),
            field_idx: 2,
        },
    ]);
    for (index, mut vm) in machines(&ops, TypeId::INT).into_iter().enumerate() {
        let before = vm.state.heap.stats().total_frees;
        let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
        assert_contents(&vm, data, 64, 49);
        assert_eq!(
            vm.state.heap.stats().total_frees - before,
            if index == 0 { 0 } else { 4 }
        );
    }
}

#[test]
fn a_backing_export_or_second_alias_pins_the_final_array() {
    for source in [ARRAY, Reg(5)] {
        for alias in [false, true] {
            let mut tail = List::new();
            if alias {
                tail.push(I::Mov {
                    dst: Reg(3),
                    src: source,
                });
            }
            tail.push(I::GetF {
                dst: Reg(4),
                obj: if alias { Reg(3) } else { source },
                field_idx: 2,
            });
            for (index, mut vm) in machines(&private_array(tail), TypeId::INT)
                .into_iter()
                .enumerate()
            {
                let before = vm.state.heap.stats().total_frees;
                let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
                assert_contents(&vm, data, 64, 49);
                assert_eq!(
                    vm.state.heap.stats().total_frees - before,
                    if index == 0 { 0 } else { 2 }
                );
            }
        }
    }
}

#[test]
fn an_earlier_address_of_either_slot_prevents_final_retirement() {
    for src in [ARRAY, Reg(5)] {
        let mut ops = private_array([I::LoadI {
            dst: Reg(4),
            value: 73,
        }]);
        // Issuing a slot reference predates the allocation. Overwriting the
        // slot later is not evidence that every reference has expired.
        ops.insert(0, I::Ref { dst: Reg(4), src });
        for (index, mut vm) in machines(&ops, TypeId::INT).into_iter().enumerate() {
            let before = vm.state.heap.stats().total_frees;
            assert_eq!(vm.execute_function(ID).unwrap().try_as_i64(), Some(73));
            assert_eq!(
                vm.state.heap.stats().total_frees - before,
                if index == 0 { 0 } else { 2 }
            );
        }
    }
}

#[test]
fn a_caught_throw_can_export_the_backing_before_the_same_cleanup() {
    let mut ops = private_array([
        I::TryBegin { handler_offset: 6 },
        I::JmpNot {
            cond: Reg(0),
            offset: 2,
        },
        I::Throw { error: Reg(2) },
        I::TryEnd,
    ]);
    // The handler lies beyond the normal Ret. After publishing the backing
    // it rejoins the same DropTyped, so the drop alone cannot prove privacy.
    ops.extend([
        I::GetException { dst: Reg(3) },
        I::GetF {
            dst: Reg(4),
            obj: Reg(5),
            field_idx: 2,
        },
        I::Jmp { offset: -4 },
    ]);
    for (index, mut vm) in machines(&ops, TypeId::INT).into_iter().enumerate() {
        let before = vm.state.heap.stats().total_frees;
        let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
        assert_contents(&vm, data, 64, 49);
        assert_eq!(
            vm.state.heap.stats().total_frees - before,
            if index == 0 { 0 } else { 2 }
        );
    }
}

#[test]
fn returning_an_incoming_slot_reference_keeps_the_stabilized_owner_alive() {
    let mut ops = private_array([]);
    *ops.last_mut().unwrap() = I::Ret { value: Reg(6) };
    for (index, mut vm) in machines_with_registers(&ops, TypeId::INT, 7)
        .into_iter()
        .enumerate()
    {
        let before = vm.state.heap.stats().total_frees;
        vm.state.call_stack.push_frame(ID, 7, 0, Reg(0)).unwrap();
        let base = vm.state.registers.push_frame(7);
        let slot = base + u32::from(ARRAY.0);
        let (generation, _) = vm.state.registers.get_generation_epoch(slot);
        // The host supplied a reference to this live slot. No Ref in the body.
        vm.state
            .set_reg(Reg(6), Value::cbgr_regref(slot, generation, false));
        let result = dispatch_loop_table(&mut vm.state).unwrap();
        assert!(result.is_thin_ref());
        let escaped = *vm.state.escape_cells.last_mut().unwrap().get_mut();
        assert_contents(&vm, backing_of(&vm, escaped, 49), 64, 49);
        assert_eq!(
            vm.state.heap.stats().total_frees - before,
            if index == 0 { 0 } else { 2 }
        );
    }
}

#[test]
fn a_reused_slot_cannot_promote_a_stale_reference_to_a_live_array() {
    let mut ops = private_array([]);
    *ops.last_mut().unwrap() = I::Ret { value: Reg(6) };
    for mut vm in machines_with_registers(&ops, TypeId::INT, 7) {
        vm.state.call_stack.push_frame(ID, 7, 0, Reg(0)).unwrap();
        let base = vm.state.registers.push_frame(7);
        let slot = base + u32::from(ARRAY.0);
        let (generation, _) = vm.state.registers.get_generation_epoch(slot);
        let old = generation.wrapping_sub(1);
        let cells = vm.state.escape_cells.len();
        vm.state
            .set_reg(Reg(6), Value::cbgr_regref(slot, old, false));
        let err = dispatch_loop_table(&mut vm.state).unwrap_err();
        assert!(matches!(err, InterpreterError::CbgrPanic { failure, .. }
            if failure.kind == CbgrViolationKind::GenerationMismatch
                && failure.expected == Some(u64::from(old))
                && failure.actual == Some(u64::from(generation))));
        assert_eq!(vm.state.escape_cells.len(), cells);
    }
}

#[test]
fn interruption_after_typed_cleanup_exposes_the_still_live_temporary() {
    let ops = private_array([I::LoadI {
        dst: Reg(4),
        value: 73,
    }]);
    for (index, mut vm) in machines(&ops, TypeId::INT).into_iter().enumerate() {
        let before = vm.state.heap.stats().total_frees;
        // Five initial operations, 49 iterations, two for the exit test,
        // then Mov, LoadI and DropTyped. Stop before the return itself.
        vm.state.config.max_instructions = 304;
        assert!(matches!(
            vm.execute_function(ID),
            Err(InterpreterError::InstructionLimitExceeded {
                count: 305,
                limit: 304
            })
        ));
        assert!(vm.state.get_reg(Reg(5)).is_unit());
        let observed = observe_backing(&vm, 49);
        assert_contents(&vm, observed, 64, 49);
        vm.state.config.max_instructions = 0;
        vm.state.global_instruction_count = 304;
        assert_eq!(
            dispatch_loop_table(&mut vm.state).unwrap().try_as_i64(),
            Some(73)
        );
        assert_contents(&vm, observed, 64, 49);
        assert_eq!(
            vm.state.heap.stats().total_frees - before,
            if index == 0 { 0 } else { 2 }
        );
    }
}

#[test]
fn terminal_glue_runs_and_only_disjoint_arrays_can_retire_before_it() {
    use ReturnedArray::*;
    for (case, frees) in [
        (FinalDrop, 7),
        (GuardedDrop, 7),
        (ExceptionalRead, 5),
        (LeakedResult, 1),
        (SlotInReceiver, 1),
        (OtherLoanInReceiver, 5),
        (ScalarResult, 5),
    ] {
        let mut reference = None;
        for (index, mut vm) in returned_loop(case).into_iter().enumerate() {
            // Establish the direct-call witness before measuring.
            vm.execute_function(ID).unwrap();
            let start = vm.state.global_instruction_count;
            let before = vm.state.heap.stats().clone();
            let result = vm.execute_function(ID).unwrap();
            if case == ScalarResult {
                assert_eq!(result.try_as_i64(), Some(73));
            } else {
                assert!(result.is_unit());
            }
            let steps = vm.state.global_instruction_count - start;
            assert_eq!(*reference.get_or_insert(steps), steps);
            let after = vm.state.heap.stats();
            assert_eq!(after.total_allocs - before.total_allocs, 7);
            // The receiver always retires through its actual Drop.
            assert_eq!(
                after.total_frees - before.total_frees,
                if index == 0 { 1 } else { frees },
                "{case:?} {index}"
            );
        }
    }
}

#[test]
fn terminal_glue_does_not_inherit_permissions_from_an_exposed_entry() {
    for channel in 0..3 {
        for (index, mut vm) in returned_loop(ReturnedArray::GuardedDrop)
            .into_iter()
            .enumerate()
        {
            vm.execute_function(ID).unwrap();
            let alias = Value::cbgr_regref(ARRAY.0.into(), 1, false);
            match channel {
                0 => {
                    vm.state.host_globals.insert("foreign".into(), alias);
                }
                1 => vm.state.context_stack.provide(19, alias, 0),
                _ => vm.state.tls_set(1, alias).unwrap(),
            }
            let before = vm.state.heap.stats().total_frees;
            assert!(vm.execute_function(ID).unwrap().is_unit());
            assert_eq!(
                vm.state.heap.stats().total_frees - before,
                if index == 0 { 1 } else { 5 },
                "{channel} {index}"
            );
        }
    }
}

#[test]
fn terminal_glue_can_end_a_borrowed_constructor_after_its_last_iteration() {
    for (index, mut vm) in borrowed_loop(BorrowUse::FinalDrop).into_iter().enumerate() {
        vm.execute_function(ID).unwrap();
        let before = vm.state.heap.stats().clone();
        assert!(vm.execute_function(ID).unwrap().is_unit());
        let after = vm.state.heap.stats();
        let allocated = after.total_allocs - before.total_allocs;
        assert_eq!(allocated, 13);
        assert_eq!(
            after.total_frees - before.total_frees,
            if index == 0 { 1 } else { allocated },
            "{index}"
        );
    }
}

#[test]
fn direct_counted_seed_preserves_charge_generation_and_non_power_of_two_hints() {
    for (hint, cap, count) in [(0, 64usize, 2u64), (3, 96, 5)] {
        let mut ops = repeat_ops(49, hint);
        ops[2] = I::LoadF {
            dst: Reg(4),
            value: -0.0,
        };
        ops[7] = I::CloneTyped {
            dst: Reg(4),
            src: Reg(2),
            type_ref: TypeRef::Concrete(TypeId::FLOAT),
        };
        let peak = 3 * OBJECT_HEADER_SIZE + (3 + cap / 2 + cap) * size_of::<Value>();
        let initial = if hint == 0 { 16 } else { usize::from(hint) };
        let skipped = count as usize * OBJECT_HEADER_SIZE + (cap - initial) * size_of::<Value>();
        let retained = 2 * OBJECT_HEADER_SIZE + (3 + cap) * size_of::<Value>();
        for threshold in [peak, peak - 1] {
            let mut generation = None;
            for (index, mut vm) in machines(&ops, TypeId::INT).into_iter().enumerate() {
                vm.state.config.timeout_ms = 0;
                vm.state.config.max_instructions = 0;
                vm.state.heap = Heap::with_threshold(threshold);
                let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
                let heap = &vm.state.heap;
                let backing = heap.get_object(data).unwrap();
                let stats = heap.stats();
                let direct = index != 0 && threshold == peak;
                assert_eq!(vm.state.global_instruction_count, 303);
                assert_eq!(
                    *generation.get_or_insert(backing.generation()),
                    backing.generation()
                );
                assert_eq!(stats.total_allocs, count + 2);
                assert_eq!(stats.total_bytes, (skipped + retained) as u64);
                assert_eq!(stats.total_frees, if index == 0 { 0 } else { count });
                assert_eq!(stats.elided_allocs, if direct { count } else { 0 });
                assert_eq!(stats.elided_bytes, if direct { skipped as u64 } else { 0 });
                assert_eq!(
                    stats.peak_bytes,
                    if index == 0 { skipped + retained } else { peak }
                );
                assert_eq!(backing.type_id(), TypeId::UNIT);
                assert_eq!(backing.size() as usize, cap * size_of::<Value>());
                for (i, slot) in backing
                    .data_slice()
                    .chunks_exact(size_of::<Value>())
                    .enumerate()
                {
                    let expected = if i < 49 { (-0.0_f64).to_bits() } else { 0 };
                    assert_eq!(slot, expected.to_ne_bytes());
                }
            }
        }
    }
}

#[test]
fn an_unrepresentable_redefinition_must_not_resurrect_the_old_seed() {
    let mut ops = repeat_ops(49, 0);
    // A later copy would find the previous 73 in the partial seed log.
    // Discard the entire prefix before publishing any of its writes.
    ops.insert(
        3,
        I::LoadF {
            dst: Reg(4),
            value: f64::from_bits(0x7ff9_0000_0000_0042),
        },
    );
    for mut vm in machines(&ops, TypeId::INT) {
        vm.state.config.timeout_ms = 0;
        vm.state.config.max_instructions = 0;
        assert!(matches!(
            vm.execute_function(ID),
            Err(InterpreterError::UnsupportedRuntimeOperation { operation, .. }) if operation == "LoadF"
        ));
        assert_eq!(vm.state.global_instruction_count, 4);
        assert_eq!(vm.state.get_reg(Reg(4)).try_as_i64(), Some(73));
        let data = observe_backing(&vm, 0);
        assert_contents(&vm, data, 16, 0);
        let stats = vm.state.heap.stats();
        assert_eq!(
            (stats.total_allocs, stats.total_frees, stats.elided_allocs),
            (2, 0, 0)
        );
    }
}

#[test]
fn direct_seed_respects_the_last_push_fuel_boundary_and_copy_failure() {
    for (fuel, work, steps, length, capacity, skipped) in [
        (296, 1, 297, 48, 64, 0),
        (297, 1, 298, 49, 64, 2),
        (0, 0, 8, 0, 16, 0),
    ] {
        for warm in [false, true] {
            for mut vm in machines(&repeat_ops(49, 0), TypeId::INT)
                .into_iter()
                .skip(1)
            {
                vm.state.config.timeout_ms = 0;
                // Warm the exact same site without a limit. Interrupt its next entry.
                vm.state.config.max_instructions = 0;
                if warm {
                    vm.execute_function(ID).unwrap();
                }
                vm.state.global_instruction_count = 0;
                let before = vm.state.heap.stats().elided_allocs;
                assert_eq!(before, if warm { 2 } else { 0 });
                vm.state.config.max_instructions = fuel;
                vm.state.config.typed_copy_limits.max_work = work;
                let failure = vm.execute_function(ID).unwrap_err();
                if work == 0 {
                    assert!(matches!(failure, InterpreterError::InvalidOperand { .. }));
                } else {
                    assert!(
                        matches!(failure, InterpreterError::InstructionLimitExceeded { count, .. } if count == steps)
                    );
                }
                assert_eq!(vm.state.global_instruction_count, steps);
                let data = observe_backing(&vm, length);
                assert_contents(&vm, data, capacity, length as usize);
                assert_eq!(vm.state.heap.stats().elided_allocs - before, skipped);
            }
        }
    }
}

#[test]
fn an_ambient_scalar_keeps_the_initial_backing_until_the_first_paid_push() {
    let mut ops = repeat_ops(49, 0);
    // LoadI now precedes NewList. Mov reads an existing register, so the
    // earlier prefix cannot authorize a fill at the constructor.
    ops.swap(1, 2);
    for fuel in [8, 0] {
        for (index, mut vm) in machines(&ops, TypeId::INT).into_iter().enumerate() {
            vm.state.config.timeout_ms = 0;
            vm.state.config.max_instructions = fuel;
            let result = vm.execute_function(ID);
            if fuel == 8 {
                assert!(matches!(
                    result,
                    Err(InterpreterError::InstructionLimitExceeded { count: 9, limit: 8 })
                ));
                let data = observe_backing(&vm, 0);
                assert_contents(&vm, data, 16, 0);
                assert_eq!(vm.state.get_reg(Reg(4)).try_as_i64(), Some(73));
                assert_eq!(vm.state.heap.stats().total_allocs, 2);
                assert_eq!(vm.state.heap.stats().elided_allocs, 0);
            } else {
                let data = result.unwrap().try_as_i64().unwrap() as *mut u8;
                assert_contents(&vm, data, 64, 49);
                assert_eq!(vm.state.global_instruction_count, 303);
                // The validated first push can still elide the middle buffer.
                assert_eq!(vm.state.heap.stats().elided_allocs, u64::from(index != 0));
            }
        }
    }
}

#[test]
fn direct_seed_never_hides_an_exposed_or_changing_buffer() {
    for exposed in [false, true] {
        let mut ops = repeat_ops(49, 0);
        if exposed {
            ops.insert(
                2,
                I::GetF {
                    dst: Reg(6),
                    obj: ARRAY,
                    field_idx: 2,
                },
            );
        } else {
            ops[7] = I::CloneTyped {
                dst: Reg(4),
                src: Reg(3),
                type_ref: TypeRef::Concrete(TypeId::INT),
            };
        }
        for mut vm in machines_with_registers(&ops, TypeId::INT, 7) {
            vm.state.config.timeout_ms = 0;
            vm.state.config.max_instructions = 0;
            let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
            let heap = &vm.state.heap;
            assert_eq!(heap.stats().elided_allocs, 0);
            if exposed {
                assert_eq!(heap.stats().total_frees, 0);
                assert_contents(&vm, data, 64, 49);
            } else {
                let contents = heap.get_object(data).unwrap();
                for (index, slot) in contents
                    .data_slice()
                    .chunks_exact(size_of::<Value>())
                    .take(49)
                    .enumerate()
                {
                    assert_eq!(slot, Value::from_i64(index as i64).to_bits().to_ne_bytes());
                }
            }
        }
    }
}

#[test]
fn counted_literal_requires_the_live_load_k_source_before_new_list_can_fill() {
    use verum_vbc::module::Constant;

    let mut module = VbcModule::new("repeat_literal".into());
    let mut f = FunctionDescriptor::new(module.intern_string("seed"));
    f.id = ID;
    f.register_count = 6;
    f.return_type = TypeRef::Concrete(TypeId::INT);
    let mut ops = repeat_ops(49, 0);
    let id = module.add_constant(Constant::Float(-0.0));
    ops[2] = I::LoadK {
        dst: Reg(4),
        const_id: id.0,
    };
    ops[7] = I::CloneTyped {
        dst: Reg(4),
        src: Reg(2),
        type_ref: TypeRef::Concrete(TypeId::FLOAT),
    };
    f.bytecode_length = encode_instructions_with_fixup(&ops, &mut module.bytecode) as u32;
    module.add_function(f);
    module.header.constant_pool_count = module.constants.len() as u32;
    for cached in [false, true] {
        for warm in [false, true] {
            for (index, mut vm) in module_machines(module.clone()).into_iter().enumerate() {
                vm.state.config.timeout_ms = 0;
                vm.state.config.max_instructions = 0;
                // Install the plan before changing the very same VM's literal cache.
                if warm {
                    vm.execute_function(ID).unwrap();
                }
                vm.state.global_instruction_count = 0;
                let before = vm.state.heap.stats().clone();
                if cached {
                    vm.state.literal_cache.resize(id.0 as usize + 1, None);
                    vm.state.literal_cache[id.0 as usize] = Some(Value::from_f64(3.25));
                }
                let data = vm.execute_function(ID).unwrap().try_as_i64().unwrap() as *mut u8;
                let heap = &vm.state.heap;
                let backing = heap.get_object(data).unwrap();
                let expected = Value::from_f64(if cached { 3.25 } else { -0.0 });
                for slot in backing
                    .data_slice()
                    .chunks_exact(size_of::<Value>())
                    .take(49)
                {
                    assert_eq!(slot, expected.to_bits().to_ne_bytes());
                }
                assert_eq!(vm.state.global_instruction_count, 303);
                let direct = index != 0 && !cached;
                assert_eq!(
                    heap.stats().elided_allocs - before.elided_allocs,
                    if direct { 2 } else { 0 }
                );
                assert_eq!(
                    heap.stats().total_frees - before.total_frees,
                    if direct { 2 } else { 0 }
                );
            }
        }
    }
}

#[test]
fn repeated_fills_rebind_the_limit_and_never_reuse_a_publication_permit() {
    let mut module = VbcModule::new("dynamic_fill".into());
    let mut f = FunctionDescriptor::new(module.intern_string("fill"));
    f.id = ID;
    f.register_count = 6;
    f.params.push(ParamDescriptor {
        name: module.intern_string("length"),
        type_ref: TypeRef::Concrete(TypeId::INT),
        ..Default::default()
    });
    f.return_type = TypeRef::Concrete(TypeId::INT);
    // Use the live argument as the bound in place of the initial LoadI.
    let ops = repeat_ops(49, 0);
    f.bytecode_length = encode_instructions_with_fixup(&ops.as_slice()[1..], &mut module.bytecode) as u32;
    module.add_function(f);
    for mut vm in module_machines(module).into_iter().skip(1) {
        vm.state.config.timeout_ms = 0;
        vm.state.config.max_instructions = 0;
        for (len, cap, skips) in [
            (49, 64, 2),
            (7, 16, 0),
            (0, 16, 0),
            (17, 32, 1),
            (65, 128, 3),
        ] {
            let before = vm.state.heap.stats().elided_allocs;
            let raw = vm
                .execute_function_with_args(ID, &[Value::from_i64(len)])
                .unwrap();
            assert_contents(&vm, raw.try_as_i64().unwrap() as *mut u8, cap, len as usize);
            assert_eq!(vm.state.heap.stats().elided_allocs - before, skips);
        }
    }
}
