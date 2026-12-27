//! Observable rights on array storage across replacement and typed cleanup.
//! A dead register alone cannot identify the lifetime of the backing.
use verum_common::List;
use verum_vbc::{
    FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeId, TypeRef, Value, VbcModule,
    bytecode::encode_instructions,
    instruction::MemSubOpcode as Mem,
    interpreter::{
        CbgrTarget, CbgrViolationKind, Interpreter, InterpreterConfig, InterpreterError,
        InterpreterImage,
    },
    serialize::serialize_module,
};

const ID: FunctionId = FunctionId(0);
const ARRAY: Reg = Reg(1);

fn array_type() -> TypeRef {
    TypeRef::Array {
        element: Box::new(TypeRef::Concrete(TypeId::INT)),
        length: 2,
    }
}

fn machines(ops: &[I], result: TypeId) -> [Interpreter; 2] {
    let mut m = VbcModule::new("owners".into());
    let mut f = FunctionDescriptor::new(m.intern_string("observe"));
    f.id = ID;
    f.register_count = 6;
    f.return_type = TypeRef::Concrete(result);
    f.bytecode_length = encode_instructions(ops, &mut m.bytecode) as u32;
    m.add_function(f);
    m.header.function_table_count = 1;
    let wire = serialize_module(&m).unwrap();
    [
        Interpreter::try_new_validated(m.into()).unwrap(),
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
