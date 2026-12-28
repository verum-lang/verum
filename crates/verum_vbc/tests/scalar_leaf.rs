//! Scalar leaves are compiled only for verified images. Compare every
//! instruction-budget boundary with the unbatched counting interpreter.
use std::sync::{Arc, atomic::AtomicBool};
use verum_common::{List, Text};
use verum_vbc::{
    FunctionDescriptor, FunctionId, Value, VbcModule,
    bytecode::encode_instructions_with_fixup,
    instruction::{ArithSubOpcode, BinaryIntOp, CompareOp, Instruction as I, Reg, RegRange},
    interpreter::{Interpreter, InterpreterConfig, InterpreterImage},
    module::ParamDescriptor,
    serialize::serialize_module,
    types::{TypeId, TypeParamDescriptor, TypeParamId, TypeRef},
};
const INT: TypeRef = TypeRef::Concrete(TypeId::INT);

fn add(m: &mut VbcModule, name: &str, ty: TypeRef, ops: &[I]) -> FunctionId {
    let mut f = FunctionDescriptor::new(m.intern_string(name));
    f.id = FunctionId(m.functions.len() as u32);
    if let TypeRef::Generic(id) = &ty {
        f.is_generic = true;
        f.type_params.push(TypeParamDescriptor {
            id: *id,
            name: m.intern_string("T"),
            ..Default::default()
        });
    }
    f.params.push(ParamDescriptor {
        name: m.intern_string("x"),
        type_ref: ty.clone(),
        ..Default::default()
    });
    f.semantic_params = Some(List::from_elem(Some(ty), 1));
    f.has_source_body = true;
    f.return_type = INT;
    f.semantic_return = Some(INT);
    f.register_count = 5;
    f.bytecode_offset = m.bytecode.len() as u32;
    f.bytecode_length = encode_instructions_with_fixup(ops, &mut m.bytecode) as u32;
    let id = m.add_function(f);
    m.header.function_table_count = m.functions.len() as u32;
    id
}

fn image(ops: &[I]) -> List<u8> {
    let mut m = VbcModule::new("bounds".into());
    add(&mut m, "bounds.project", INT, ops);
    serialize_module(&m).unwrap().into()
}

fn switch(invert: bool) -> List<u8> {
    let branch = if invert {
        I::JmpIf {
            cond: Reg(3),
            offset: 4,
        }
    } else {
        I::JmpNot {
            cond: Reg(3),
            offset: 4,
        }
    };
    image(&[
        I::LoadI {
            dst: Reg(2),
            value: 5,
        },
        I::CmpI {
            op: CompareOp::Gt,
            dst: Reg(3),
            a: Reg(0),
            b: Reg(2),
        },
        I::DropTyped {
            src: Reg(2),
            type_ref: INT,
        },
        branch,
        I::LoadI {
            dst: Reg(3),
            value: 3,
        },
        I::BinaryI {
            op: BinaryIntOp::Sub,
            dst: Reg(0),
            a: Reg(0),
            b: Reg(3),
        },
        I::Jmp { offset: 3 },
        I::LoadI {
            dst: Reg(2),
            value: 1,
        },
        I::BinaryI {
            op: BinaryIntOp::Add,
            dst: Reg(0),
            a: Reg(0),
            b: Reg(2),
        },
        I::Ret { value: Reg(0) },
    ])
}

#[derive(Debug, PartialEq)]
struct Row {
    value: Result<i64, Text>,
    steps: u64,
    frames: List<(FunctionId, u32)>,
    live: usize,
    generations: [(u32, u16); 10],
}

fn observe(vm: &mut Interpreter, id: FunctionId, arg: Value) -> Row {
    let value = vm
        .execute_function_with_args(id, &[arg])
        .map(|v| v.as_i64())
        .map_err(|e| Text::from(format!("{e:?}")));
    // The caller and leaf each own five slots. A normal return retires
    // both frames, while an interrupt can expose either or both. Compare
    // the live prefix in place and the retired suffix at its next reuse.
    // Reading generations of retired slots directly violates the CBGR API.
    let slots = &mut vm.state.registers;
    let live = slots.top();
    assert!(matches!(live, 0 | 5 | 10));
    let next = (live < 10).then(|| slots.try_push_frame((10 - live) as u16).unwrap());
    let generations = std::array::from_fn(|i| slots.get_generation_epoch(i as u32));
    if let Some(base) = next {
        slots.pop_frame(base);
        for (i, &(generation, epoch)) in generations.iter().enumerate().skip(live) {
            assert!(!slots.validate_ref(i as u32, generation, epoch));
        }
    }
    assert_eq!(slots.top(), live);
    Row {
        value,
        steps: vm.state.global_instruction_count,
        frames: vm
            .state
            .call_stack
            .iter()
            .map(|f| (f.function, f.pc))
            .collect(),
        live,
        generations,
    }
}

fn compare(image: &[u8], x: i64, fuel: u64, poll: u64, zero: bool) -> Row {
    let run = |count| {
        let mut vm = InterpreterImage::decode(&image)
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap();
        vm.state.config.count_instructions = count;
        vm.state.config.max_instructions = fuel;
        if zero {
            vm.state.config.typed_copy_limits.max_work = 0
        }
        if poll != 0 {
            vm.state.global_instruction_count = 256 - poll;
            vm.state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
        }
        observe(&mut vm, FunctionId(0), Value::from_i64(x))
    };
    let row = run(false);
    assert_eq!(row, run(true), "{x} fuel={fuel} cancel={poll} zero={zero}");
    row
}

#[test]
fn callg_resolves_typed_cleanup_for_each_invocation_of_one_leaf() {
    let mut m = VbcModule::new("bounds".into());
    let generic = TypeRef::Generic(TypeParamId(7));
    let leaf = add(
        &mut m,
        "bounds.consume",
        generic.clone(),
        &[
            I::LoadI {
                dst: Reg(1),
                value: 6,
            },
            I::LoadI {
                dst: Reg(2),
                value: 7,
            },
            I::BinaryI {
                op: BinaryIntOp::Mul,
                dst: Reg(3),
                a: Reg(1),
                b: Reg(2),
            },
            I::DropTyped {
                src: Reg(0),
                type_ref: generic,
            },
            I::Ret { value: Reg(3) },
        ],
    );
    let mut caller = |name, ty: TypeRef| {
        add(
            &mut m,
            name,
            ty.clone(),
            &[
                I::CallG {
                    dst: Reg(1),
                    func_id: leaf.0,
                    type_args: vec![ty],
                    args: RegRange::new(Reg(0), 1),
                },
                I::Ret { value: Reg(1) },
            ],
        )
    };
    let int = caller("bounds.integer", INT);
    let text = caller("bounds.text", TypeRef::Concrete(TypeId::TEXT));
    let wire = serialize_module(&m).unwrap();
    let run = |count| {
        let mut vm = InterpreterImage::decode(&wire)
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap();
        vm.state.config.count_instructions = count;
        let x = Value::from_i64(23);
        // The last call deliberately passes the same integer bits with the
        // Text witness. Reusing the previous Int drop would falsely succeed.
        [
            observe(&mut vm, int, x),
            observe(&mut vm, text, Value::from_small_string("ok").unwrap()),
            observe(&mut vm, int, x),
            observe(&mut vm, text, x),
        ]
    };
    let rows = run(false);
    assert_eq!(rows, run(true));
    for row in &rows[..3] {
        assert_eq!(row.value, Ok(42));
    }
    let error = rows[3].value.as_ref().unwrap_err();
    assert!(
        error.contains("Text requires a live record allocation"),
        "{error}"
    );
}

#[test]
fn both_successors_respect_reassignment_and_current_operands() {
    for invert in [false, true] {
        let image = switch(invert);
        let mut vm = InterpreterImage::decode(&image)
            .unwrap()
            .instantiate(InterpreterConfig::default())
            .unwrap();
        for x in [5, 7, 2, 9, 1 << 55, -(1 << 55), (1 << 47) - 1, -(1 << 47)] {
            let expected = if (x > 5) ^ invert { x - 3 } else { x + 1 };
            assert_eq!(compare(&image, x, 0, 0, false).value, Ok(expected));
            assert_eq!(
                vm.execute_function_with_args(FunctionId(0), &[Value::from_i64(x)])
                    .unwrap()
                    .as_i64(),
                expected
            );
        }
    }
}

#[test]
fn every_interrupt_boundary_preserves_pc_frame_and_slot_lifetimes() {
    let image = switch(false);
    for x in [4, 9] {
        for n in 1..=9 {
            compare(&image, x, n, 0, false);
            compare(&image, x, 0, n, false);
        }
        assert!(compare(&image, x, 0, 0, true).value.is_err());
    }
}

#[test]
fn balanced_handler_cannot_hide_fuel_failure_or_drop_errors() {
    let image = image(&[
        I::TryBegin { handler_offset: 7 },
        I::Mov {
            dst: Reg(2),
            src: Reg(0),
        },
        I::ArithExtended {
            sub_op: ArithSubOpcode::PolyMul.to_byte(),
            operands: vec![3, 2, 0],
        },
        I::DropTyped {
            src: Reg(2),
            type_ref: INT,
        },
        I::Mov {
            dst: Reg(4),
            src: Reg(3),
        },
        I::DropTyped {
            src: Reg(0),
            type_ref: INT,
        },
        I::TryEnd,
        I::Ret { value: Reg(4) },
    ]);
    for x in [-2, 1 << 28] {
        for n in 1..=9 {
            compare(&image, x, n, 0, false);
        }
        assert_eq!(compare(&image, x, 0, 0, false).value, Ok(x * x));
        compare(&image, x, 0, 0, true);
    }
}
