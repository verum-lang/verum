//! Differential coverage for checked, image-local scalar prefixes. Compare
//! against instruction counting on the same image, including every fuel edge.
use std::sync::{Arc, atomic::AtomicBool};
use verum_common::{List, Text};
use verum_vbc::{
    FunctionDescriptor, FunctionId, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{BinaryIntOp, CompareOp, Instruction as I, Reg, RegRange},
    interpreter::{InterpreterConfig, InterpreterImage},
    module::ParamDescriptor,
    serialize::serialize_module,
    types::{
        FieldDescriptor, ProtocolId, ProtocolImpl, TypeDescriptor, TypeId, TypeKind, TypeRef,
        VariantDescriptor,
    },
};

const CELL: TypeId = TypeId(TypeId::FIRST_USER);
const SOURCE: TypeId = TypeId(TypeId::FIRST_USER + 1);
const INT: TypeRef = TypeRef::Concrete(TypeId::INT);

#[derive(Clone, Copy, Debug)]
enum Body {
    Advance,
    ReadOther,
    Reversed,
    Changed,
    Boxed,
    Alias,
    OutOfBounds,
    Borrow,
    StopAfterPrefix,
    Relation(CompareOp, bool, bool, bool, bool),
}

fn add(module: &mut VbcModule, mut f: FunctionDescriptor, ops: &[I]) {
    f.id = FunctionId(module.functions.len() as u32);
    f.has_source_body = true;
    f.return_type = INT;
    f.semantic_return = Some(INT);
    f.semantic_params = Some(f.params.iter().map(|p| Some(p.type_ref.clone())).collect());
    f.register_count = 6;
    f.bytecode_offset = module.bytecode.len() as u32;
    encode_instructions_with_fixup(ops, &mut module.bytecode);
    f.bytecode_length = module.bytecode.len() as u32 - f.bytecode_offset;
    module.add_function(f);
    module.header.function_table_count = module.functions.len() as u32;
}

fn image(body: Body) -> VbcModule {
    let mut m = VbcModule::new("meter".into());
    let mut cell = TypeDescriptor {
        id: CELL,
        name: m.intern_string("Cell"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    for name in ["position", "stop"] {
        cell.fields.push(FieldDescriptor {
            name: m.intern_string(name),
            type_ref: INT,
            declaration_type: Some(INT),
            ..Default::default()
        });
    }
    cell.protocols.push(ProtocolImpl {
        protocol: ProtocolId(SOURCE.0),
        methods: vec![1],
        source_implementation: None,
        application: None,
        associated_types: Default::default(),
        protocol_args_text: Default::default(),
        type_param_fn_bounds: Default::default(),
    });
    m.types.push(cell);
    let mut source = TypeDescriptor {
        id: SOURCE,
        name: m.intern_string("Step"),
        kind: TypeKind::Protocol,
        ..Default::default()
    };
    source.variants.push(VariantDescriptor {
        name: m.intern_string("read"),
        ..Default::default()
    });
    m.types.push(source);
    m.header.type_table_count = m.types.len() as u32;
    let main = FunctionDescriptor::new(m.intern_string("meter.main"));
    let mut setup = vec![
        I::LoadI {
            dst: Reg(0),
            value: 17,
        },
        I::LoadI {
            dst: Reg(1),
            value: if matches!(body, Body::Boxed) {
                1_i64 << 50
            } else if matches!(body, Body::Relation(_, _, _, _, true)) {
                17
            } else {
                20
            },
        },
        I::New {
            dst: Reg(2),
            type_id: CELL.0,
            field_count: 2,
        },
        I::SetF {
            obj: Reg(2),
            field_idx: 0,
            value: Reg(0),
        },
        I::SetF {
            obj: Reg(2),
            field_idx: 1,
            value: Reg(1),
        },
    ];
    if matches!(body, Body::Borrow) {
        setup.push(I::RefMut {
            dst: Reg(5),
            src: Reg(2),
        });
    }
    for dst in [Reg(3), Reg(4)] {
        setup.push(I::BindMethodReceiver {
            type_ref: TypeRef::Concrete(CELL),
        });
        setup.push(I::CallM {
            dst,
            receiver: if matches!(body, Body::Borrow) {
                Reg(5)
            } else {
                Reg(2)
            },
            method_id: m.intern_string("dyn:meter.Step.read").0,
            args: RegRange::default(),
        });
    }
    setup.push(I::BinaryI {
        op: BinaryIntOp::Add,
        dst: Reg(5),
        a: Reg(3),
        b: Reg(4),
    });
    setup.push(I::Ret { value: Reg(5) });
    add(&mut m, main, &setup);

    let mut selected = FunctionDescriptor::new(m.intern_string("Cell.read"));
    selected.parent_type = Some(CELL);
    selected.params.push(ParamDescriptor {
        name: m.intern_string("self"),
        type_ref: TypeRef::Concrete(CELL),
        ..Default::default()
    });
    let mut ops = vec![
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        I::GetF {
            dst: Reg(2),
            obj: Reg(0),
            field_idx: 1,
        },
        I::CmpI {
            op: CompareOp::Lt,
            dst: Reg(3),
            a: Reg(1),
            b: Reg(2),
        },
        I::JmpNot {
            cond: Reg(3),
            offset: 9,
        },
        I::GetF {
            dst: Reg(3),
            obj: Reg(0),
            field_idx: 0,
        },
        I::CloneTyped {
            dst: Reg(2),
            src: Reg(3),
            type_ref: INT,
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(2),
        },
        I::GetF {
            dst: Reg(1),
            obj: Reg(0),
            field_idx: 0,
        },
        I::LoadI {
            dst: Reg(5),
            value: 53,
        },
        I::CloneTyped {
            dst: Reg(2),
            src: Reg(1),
            type_ref: INT,
        },
        I::SetF {
            obj: Reg(0),
            field_idx: 0,
            value: Reg(5),
        },
        I::Ret { value: Reg(4) },
        I::Ret { value: Reg(1) },
    ];
    match body {
        Body::Advance | Body::Boxed | Body::Borrow => {}
        Body::Relation(op, polarity, swap, reverse, _) => {
            ops[0] = I::GetF {
                dst: Reg(1),
                obj: Reg(0),
                field_idx: u32::from(swap),
            };
            ops[1] = I::GetF {
                dst: Reg(2),
                obj: Reg(0),
                field_idx: u32::from(!swap),
            };
            let (a, b) = if reverse {
                (Reg(2), Reg(1))
            } else {
                (Reg(1), Reg(2))
            };
            ops[2] = I::CmpI {
                op,
                dst: Reg(3),
                a,
                b,
            };
            if polarity {
                ops[3] = I::JmpIf {
                    cond: Reg(3),
                    offset: 9,
                };
            }
        }
        Body::StopAfterPrefix => {
            // This is the first operation beyond the six prepared transfers.
            // The dynamic receiver is a plain Int, so this unrelated write
            // must still raise NullPointer at its own PC.
            ops[10] = I::SetF {
                obj: Reg(2),
                field_idx: 0,
                value: Reg(5),
            };
        }
        Body::ReadOther => {
            ops[4] = I::GetF {
                dst: Reg(3),
                obj: Reg(0),
                field_idx: 1,
            }
        }
        Body::Reversed => {
            ops[2] = I::CmpI {
                op: CompareOp::Lt,
                dst: Reg(3),
                a: Reg(2),
                b: Reg(1),
            }
        }
        Body::Changed => {
            ops[4] = I::LoadI {
                dst: Reg(3),
                value: 97,
            }
        }
        Body::Alias => {
            ops[9] = I::CloneTyped {
                dst: Reg(0),
                src: Reg(1),
                type_ref: INT,
            }
        }
        Body::OutOfBounds => {
            ops[4] = I::GetF {
                dst: Reg(3),
                obj: Reg(0),
                field_idx: 2,
            }
        }
    }
    add(&mut m, selected, &ops);
    m
}

#[derive(Debug, PartialEq)]
struct ResultRow {
    value: Result<i64, Text>,
    pc: List<(FunctionId, u32)>,
    steps: u64,
    live: usize,
    bytes: usize,
    allocs: u64,
    frees: u64,
    next: u32,
}

fn compare(body: Body, fuel: u64, poll: u64, zero_work: bool) -> ResultRow {
    let bytes = serialize_module(&image(body)).unwrap();
    let run = |count| {
        let mut vm = InterpreterImage::decode(&bytes)
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap();
        vm.run_global_ctors().unwrap();
        vm.state.config.count_instructions = count;
        vm.state.config.max_instructions = fuel;
        if poll != 0 {
            vm.state.global_instruction_count = 256 - poll;
            vm.state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
        }
        if zero_work {
            vm.state.config.typed_copy_limits.max_work = 0;
        }
        let value = vm
            .execute_function(FunctionId(0))
            .map(|v| v.try_as_i64().unwrap())
            .map_err(|e| Text::from(format!("{e:?}")));
        let heap = &mut vm.state.heap;
        ResultRow {
            value,
            pc: vm
                .state
                .call_stack
                .iter()
                .map(|f| (f.function, f.pc))
                .collect(),
            steps: vm.state.global_instruction_count,
            live: heap.object_count(),
            bytes: heap.allocated(),
            allocs: heap.stats().total_allocs,
            frees: heap.stats().total_frees,
            next: heap.next_generation(),
        }
    };
    let ordinary = run(true);
    assert_eq!(run(false), ordinary, "{body:?} fuel {fuel} poll {poll}");
    ordinary
}

#[test]
fn selected_body_and_live_fields_decide_each_turn() {
    for (body, result) in [
        (Body::Advance, 70),
        (Body::ReadOther, 73),
        (Body::Changed, 150),
        (Body::Reversed, 34),
        (Body::Boxed, 70),
        (Body::Borrow, 70),
    ] {
        let row = compare(body, 0, 0, false);
        assert_eq!(row.value, Ok(result), "{body:?}");
        if matches!(body, Body::Advance) {
            assert_eq!(row.steps, 26);
        }
    }
}

#[test]
fn polling_and_fuel_remain_instruction_precise() {
    for edge in 1..=26 {
        let row = compare(Body::Advance, edge, 0, false);
        assert_eq!(row.value.is_ok(), edge == 26);
        let stopped = compare(Body::Advance, 0, edge, false);
        assert!(stopped.value.is_err());
        assert_eq!(stopped.steps, 256);
    }
}

#[test]
fn copy_work_limits_field_bounds_and_receiver_overwrites_remain_observable() {
    assert!(compare(Body::Advance, 0, 0, true).value.is_err());
    for body in [Body::Alias, Body::OutOfBounds] {
        assert!(compare(body, 0, 0, false).value.is_err(), "{body:?}");
    }
}

#[test]
fn both_branch_polarities_compare_the_actual_operands() {
    for op in [CompareOp::Lt, CompareOp::Le, CompareOp::Gt, CompareOp::Ge] {
        for mask in 0..16 {
            let (polarity, swap, reverse, equal) =
                (mask & 1 != 0, mask & 2 != 0, mask & 4 != 0, mask & 8 != 0);
            let body = Body::Relation(op, polarity, swap, reverse, equal);
            let mut position = 17;
            let stop = if equal { 17 } else { 20 };
            let mut result = 0;
            for _ in 0..2 {
                let (x, y) = if swap {
                    (stop, position)
                } else {
                    (position, stop)
                };
                let (a, b) = if reverse { (y, x) } else { (x, y) };
                let flag = match op {
                    CompareOp::Lt => a < b,
                    CompareOp::Le => a <= b,
                    CompareOp::Gt => a > b,
                    CompareOp::Ge => a >= b,
                    _ => unreachable!(),
                };
                if flag == polarity {
                    result += x
                } else {
                    result += position;
                    position = 53;
                }
            }
            assert_eq!(compare(body, 0, 0, false).value, Ok(result), "{body:?}");
        }
    }
}

#[test]
fn a_fault_after_the_region_keeps_its_instruction_and_pc() {
    let row = compare(Body::StopAfterPrefix, 0, 0, false);
    assert!(row.value.unwrap_err().contains("NullPointer"));
    assert_eq!(row.steps, 17);
    let boundary = compare(Body::Advance, 16, 0, false);
    assert!(boundary.value.is_err());
    assert_eq!(boundary.steps, 17);
}
