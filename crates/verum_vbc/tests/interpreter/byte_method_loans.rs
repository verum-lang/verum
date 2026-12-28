//! The selector, signatures and caller are identical for the escape control.
//! A reader may store the fold, but cannot publish its byte argument.
use super::*;
use verum_vbc::{
    instruction::{ArithSubOpcode, RegRange},
    types::{FieldDescriptor, TypeDescriptor, TypeKind},
};

const CELL: TypeId = TypeId(TypeId::FIRST_USER);
const UNIT: TypeRef = TypeRef::Concrete(TypeId::UNIT);

fn fixture(verified: bool, publish: bool) -> (Interpreter, Value) {
    let mut m = VbcModule::new("loan".into());
    let cell = TypeRef::Concrete(CELL);
    let mut ty = TypeDescriptor {
        id: CELL,
        name: m.intern_string("Accumulator"),
        kind: TypeKind::Record,
        ..Default::default()
    };
    for (name, ty_ref) in [("sum", INT), ("saved", borrowed())] {
        ty.fields.push(FieldDescriptor {
            name: m.intern_string(name),
            type_ref: ty_ref.clone(),
            declaration_type: Some(ty_ref),
            ..Default::default()
        });
    }
    m.types.push(ty);
    m.header.type_table_count = 1;
    let method_id = m.intern_string("Accumulator.feed").0;
    let mut add = |name: &str, params: [(&str, TypeRef); 2], body: &[I]| {
        let mut f = FunctionDescriptor::new(m.intern_string(name));
        f.id = FunctionId(m.functions.len() as u32);
        f.register_count = 5;
        f.has_source_body = true;
        f.return_type = UNIT;
        f.semantic_return = Some(UNIT);
        if f.id == FunctionId(1) {
            f.parent_type = Some(CELL);
        }
        for (name, type_ref) in params {
            f.params.push(ParamDescriptor {
                name: m.intern_string(name),
                type_ref,
                ..Default::default()
            });
        }
        f.semantic_params = Some(f.params.iter().map(|p| Some(p.type_ref.clone())).collect());
        f.bytecode_offset = m.bytecode.len() as u32;
        encode_instructions_with_fixup(body, &mut m.bytecode);
        f.bytecode_length = m.bytecode.len() as u32 - f.bytecode_offset;
        m.add_function(f);
    };
    add(
        "loan.consume",
        [("source", TEXT), ("target", cell.clone())],
        &[
            text(TextSubOpcode::AsBytes, 2, 0),
            I::Mov {
                dst: Reg(3),
                src: Reg(2),
            },
            I::CallM {
                dst: Reg(2),
                receiver: Reg(1),
                method_id,
                args: RegRange::new(Reg(3), 1),
            },
            I::RetV,
        ],
    );
    add(
        "Accumulator.feed",
        [
            (
                "self",
                TypeRef::reference(cell, Mutability::Mutable, CbgrTier::Tier0),
            ),
            ("input", borrowed()),
        ],
        &[
            I::GetF {
                dst: Reg(3),
                obj: Reg(0),
                field_idx: 0,
            },
            I::Mov {
                dst: Reg(4),
                src: Reg(1),
            },
            I::ArithExtended {
                sub_op: ArithSubOpcode::FxHashBytes as u8,
                operands: vec![2, 3, 4],
            },
            I::SetF {
                obj: Reg(0),
                field_idx: if publish { 1 } else { 0 },
                value: if publish { Reg(4) } else { Reg(2) },
            },
            I::RetV,
        ],
    );
    m.header.function_table_count = 2;
    let mut vm = if verified {
        let mut image = InterpreterImage::decode(&serialize_module(&m).unwrap()).unwrap();
        image.prepare_dispatch();
        image.instantiate(InterpreterConfig::default()).unwrap()
    } else {
        Interpreter::try_new(m.into()).unwrap()
    };
    vm.run_global_ctors().unwrap();
    let owner = vm
        .state
        .heap
        .alloc_with_init(CELL, 16, |payload| {
            payload[..8].copy_from_slice(&Value::from_i64(5).to_bits().to_ne_bytes());
            payload[8..].copy_from_slice(&Value::unit().to_bits().to_ne_bytes());
        })
        .unwrap();
    (vm, Value::from_ptr(owner.as_ptr()))
}

#[test]
fn selected_body_may_store_a_fold_but_not_the_view() {
    for verified in [false, true] {
        for publish in [false, true] {
            let (mut vm, owner) = fixture(verified, publish);
            for sample in ["aΩ", "long\0string", "again"] {
                let source = arg(&mut vm, sample);
                let before = vm.state.heap.stats().clone();
                let result = vm
                    .execute_function_with_args(FunctionId(0), &[source, owner])
                    .unwrap();
                assert!(result.is_unit());
                let retire = verified && !publish;
                let after = vm.state.heap.stats();
                assert_eq!(after.total_allocs - before.total_allocs, 1);
                assert_eq!(
                    after.total_frees - before.total_frees,
                    u64::from(retire),
                    "verified={verified} publish={publish} {sample:?}"
                );
                for reg in [Reg(1), Reg(4)] {
                    let value = vm.state.registers.get(5, reg);
                    if retire {
                        assert!(value.is_unit());
                    } else {
                        assert!(vm.state.heap.contains(value.as_ptr()));
                        assert_eq!(vm.state.read_text(value).as_deref(), Some(sample));
                    }
                }
            }
        }
    }
}

#[test]
fn suspension_inside_selected_body_revokes_its_loan() {
    use std::sync::{Arc, atomic::AtomicBool};
    use verum_vbc::interpreter::{InterpreterError, dispatch_loop_table};

    let (mut vm, owner) = fixture(true, false);
    let source = arg(&mut vm, "preserved");
    vm.state.global_instruction_count = 251;
    vm.state.config.cancel_flag = Some(Arc::new(AtomicBool::new(true)));
    let before = vm.state.heap.stats().total_frees;
    assert!(matches!(
        vm.execute_function_with_args(FunctionId(0), &[source, owner]),
        Err(InterpreterError::InstructionLimitExceeded {
            count: 256,
            limit: 0
        })
    ));
    let descriptor = vm.state.get_reg(Reg(1));
    assert_eq!(vm.state.read_text(descriptor).as_deref(), Some("preserved"));
    vm.state.config.cancel_flag = None;
    assert!(dispatch_loop_table(&mut vm.state).unwrap().is_unit());
    assert_eq!(vm.state.heap.stats().total_frees, before);
    assert!(vm.state.heap.contains(descriptor.as_ptr()));
    assert_eq!(vm.state.read_text(descriptor).as_deref(), Some("preserved"));
}

#[test]
fn replacing_the_image_never_reuses_a_grant_for_the_same_method_id() {
    let (mut vm, owner) = fixture(true, false);
    let (other, _) = fixture(true, true);
    let original = vm.state.module.clone();
    let source = arg(&mut vm, "image");
    for (image, publishes) in [
        (original.clone(), false),
        (other.state.module.clone(), true),
        (original, false),
        (other.state.module.clone(), true),
    ] {
        vm.state.module = image;
        let before = vm.state.heap.stats().total_frees;
        vm.execute_function_with_args(FunctionId(0), &[source, owner])
            .unwrap();
        if publishes {
            let value = vm.state.registers.get(5, Reg(1));
            assert_eq!(vm.state.heap.stats().total_frees, before);
            assert!(vm.state.heap.contains(value.as_ptr()));
            assert_eq!(vm.state.read_text(value).as_deref(), Some("image"));
        }
    }
}
