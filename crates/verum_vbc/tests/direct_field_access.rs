//! Exercise one GetF site repeatedly, changing its live receiver and authority.
use verum_vbc::{
    bytecode::encode_instruction,
    instruction::{Instruction, Reg},
    interpreter::{Interpreter, InterpreterError, Object},
    module::{FunctionDescriptor, FunctionId, VbcModule},
    types::TypeId,
    value::{Capabilities, FatRef, Value},
};

const OWNER: TypeId = TypeId(36_161);

#[test]
fn field_index_width_is_shared_by_structured_and_table_decoding() {
    use verum_vbc::{bytecode::decode_instruction, encoding::encode_varint, instruction::Opcode};
    for get in [true, false] {
        let mut module = VbcModule::new("field_operands".into());
        if get {
            module
                .bytecode
                .extend_from_slice(&[Opcode::GetF as u8, 1, 0]);
        } else {
            module.bytecode.extend_from_slice(&[Opcode::SetF as u8, 0]);
        }
        let start = module.bytecode.len();
        for index in [
            Some(u64::from(u32::MAX)),
            Some(1u64 << 32),
            Some(u64::MAX),
            None,
        ] {
            module.bytecode.truncate(start);
            if let Some(n) = index {
                encode_varint(n, &mut module.bytecode);
                if !get {
                    module.bytecode.push(1);
                }
            } else {
                module.bytecode.push(0x80);
            }
            let decoded = decode_instruction(&module.bytecode, &mut 0);
            if index == Some(u64::from(u32::MAX)) {
                assert!(matches!(
                    decoded.unwrap(),
                    Instruction::GetF {
                        field_idx: u32::MAX,
                        ..
                    } | Instruction::SetF {
                        field_idx: u32::MAX,
                        ..
                    }
                ));
                continue;
            }
            assert!(decoded.is_err());
            let mut image = module.clone();
            let mut f = FunctionDescriptor::new(image.intern_string("main"));
            f.register_count = 2;
            f.bytecode_length = image.bytecode.len() as u32;
            image.add_function(f);
            image.header.function_table_count = 1;
            assert!(Interpreter::try_new_validated(image.clone().into()).is_err());
            let mut vm = Interpreter::new(image.into());
            assert!(matches!(
                vm.execute_function(FunctionId(0)),
                Err(InterpreterError::InvalidBytecode { pc, .. }) if pc == start
            ));
        }
    }
}

fn reader(field_idx: u32, borrowed: bool) -> Interpreter {
    let mut module = VbcModule::new("field_access".into());
    let mut entry = FunctionDescriptor::new(module.intern_string("read"));
    entry.id = FunctionId(0);
    entry.register_count = 2;
    let obj = if borrowed {
        encode_instruction(
            &Instruction::Ref {
                dst: Reg(1),
                src: Reg(0),
            },
            &mut module.bytecode,
        );
        Reg(1)
    } else {
        Reg(0)
    };
    // Overwrite the receiver itself, including when it holds a register reference.
    encode_instruction(
        &Instruction::GetF {
            dst: obj,
            obj,
            field_idx,
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: obj }, &mut module.bytecode);
    entry.bytecode_length = module.bytecode.len() as u32;
    module.functions.push(entry);
    Interpreter::new(module.into())
}

fn slots(vm: &mut Interpreter, owner: TypeId, values: &[Value]) -> Object {
    vm.state
        .heap
        .alloc_with_init(owner, std::mem::size_of_val(values), |data| {
            for (slot, value) in data.chunks_exact_mut(size_of::<Value>()).zip(values) {
                slot.copy_from_slice(&value.bits().to_ne_bytes());
            }
        })
        .unwrap()
}

fn ptr(object: &Object) -> Value {
    Value::from_ptr(object.as_ptr())
}

fn read(vm: &mut Interpreter, value: Value) -> Result<Value, InterpreterError> {
    vm.execute_function_with_args(FunctionId(0), &[value])
}

#[test]
fn one_site_observes_representation_changes_even_with_the_same_type_id() {
    for borrowed in [false, true] {
        let mut vm = reader(1, borrowed);
        let first = slots(&mut vm, OWNER, &[Value::unit(), Value::from_i64(37)]);
        let second = slots(
            &mut vm,
            TypeId(36_162),
            &[Value::unit(), Value::from_i64(43)],
        );
        let variant = vm.state.heap.alloc_variant(OWNER, 0, 1).unwrap();
        // SAFETY: the fresh variant has one Value slot following its tag/count prefix.
        unsafe {
            variant
                .data_ptr()
                .add(8)
                .cast::<Value>()
                .write(ptr(&second))
        };
        let shared = slots(&mut vm, TypeId::SHARED, &[Value::from_i64(1), ptr(&first)]);
        for (receiver, expected) in [
            (&first, 37),
            (&variant, 43),
            (&shared, 37),
            (&second, 43),
            (&first, 37),
        ] {
            assert_eq!(
                read(&mut vm, ptr(receiver)).unwrap().try_as_i64(),
                Some(expected)
            );
        }
    }
}

#[test]
fn a_stale_register_does_not_inherit_the_new_occupants_authority() {
    let mut vm = reader(1, false);
    let record = slots(&mut vm, OWNER, &[Value::unit(), Value::from_i64(73)]);
    assert_eq!(read(&mut vm, ptr(&record)).unwrap().try_as_i64(), Some(73));
    // The stale reference names a live slot containing an otherwise valid receiver.
    for mutable in [false, true] {
        let stale = Value::cbgr_regref(1, 1234, mutable);
        let error = vm
            .execute_function_with_args(FunctionId(0), &[stale, ptr(&record)])
            .unwrap_err();
        assert!(
            matches!(error, InterpreterError::CbgrPanic { .. }),
            "{error}"
        );
    }
}

#[test]
fn fat_tickets_cannot_outlive_permission_revocation_or_heap_reuse() {
    let mut vm = reader(1, false);
    let mut first = slots(&mut vm, OWNER, &[Value::unit(), Value::from_i64(73)]);
    let address = first.as_ptr();
    let generation = first.generation();
    let reference = Value::from_fat_ref(FatRef::new(
        address.cast(),
        generation,
        first.epoch(),
        Capabilities::READ_ONLY,
        1,
    ));
    assert_eq!(read(&mut vm, ptr(&first)).unwrap().try_as_i64(), Some(73));
    assert_eq!(read(&mut vm, reference).unwrap().try_as_i64(), Some(73));
    // SAFETY: exclusive access to the live header between instructions. Revoke all capabilities.
    unsafe { first.header_mut() }.set_capabilities(0);
    assert!(matches!(
        read(&mut vm, reference),
        Err(InterpreterError::CapabilityDenied { .. })
    ));
    // SAFETY: no outstanding borrows. Retire this allocation exactly once.
    unsafe { vm.state.heap.free(first) };
    let next = slots(&mut vm, OWNER, &[Value::unit(), Value::from_i64(91)]);
    assert_eq!(next.as_ptr(), address);
    assert_ne!(next.generation(), generation);
    assert_eq!(read(&mut vm, ptr(&next)).unwrap().try_as_i64(), Some(91));
    assert!(matches!(
        read(&mut vm, reference),
        Err(InterpreterError::CbgrViolation { .. })
    ));
}

#[test]
fn bounds_diagnostics_follow_the_current_receiver_and_extent() {
    let mut vm = reader(1, false);
    let full = slots(&mut vm, OWNER, &[Value::unit(), Value::from_i64(53)]);
    let short = vm.state.heap.alloc(OWNER, 15).unwrap();
    assert_eq!(read(&mut vm, ptr(&full)).unwrap().try_as_i64(), Some(53));
    let error = read(&mut vm, ptr(&short)).unwrap_err();
    assert!(
        matches!(&error, InterpreterError::Panic { message }
        if message.contains("field index 1") && message.contains("size 15")),
        "{error}"
    );
    // A registered raw extent has priority, even at a managed allocation base.
    // It ends before the requested field, so no header bytes may be read as data.
    let address = full.as_ptr() as usize;
    vm.state.cbgr_bridge_extents.insert(address, 8);
    let error = read(&mut vm, ptr(&full)).unwrap_err();
    vm.state.cbgr_bridge_extents.remove(&address);
    assert!(
        matches!(&error, InterpreterError::InvalidOperand { message }
        if message.contains("record field at byte offset 8") && message.contains("8 bytes remaining")),
        "{error}"
    );
    assert_eq!(read(&mut vm, ptr(&full)).unwrap().try_as_i64(), Some(53));
}

#[test]
fn container_backing_slots_still_export_the_first_element_address() {
    let mut vm = reader(2, false);
    let backing = slots(&mut vm, TypeId::LIST, &[Value::from_i64(19)]);
    let words = [Value::from_i64(1), Value::from_i64(1), ptr(&backing)];
    let record = slots(&mut vm, OWNER, &words);
    let list = slots(&mut vm, TypeId::LIST, &words);
    assert_eq!(
        read(&mut vm, ptr(&record)).unwrap().bits(),
        ptr(&backing).bits()
    );
    assert_eq!(
        read(&mut vm, ptr(&list)).unwrap().try_as_i64(),
        Some(backing.data_ptr() as i64)
    );
}

#[test]
fn an_interior_slot_is_followed_on_every_read_even_through_a_register_borrow() {
    for borrowed in [false, true] {
        let mut vm = reader(1, borrowed);
        let first = slots(&mut vm, OWNER, &[Value::unit(), Value::from_i64(73)]);
        let second = slots(&mut vm, OWNER, &[Value::unit(), Value::from_i64(17)]);
        let cell = slots(&mut vm, OWNER, &[ptr(&first)]);
        let interior = Value::from_ptr(cell.data_ptr());
        let address = cell.data_ptr() as usize;
        vm.state.cbgr_mutable_ptrs.insert(address);
        assert_eq!(read(&mut vm, ptr(&first)).unwrap().try_as_i64(), Some(73));
        assert_eq!(read(&mut vm, interior).unwrap().try_as_i64(), Some(73));
        // SAFETY: the VM is idle and this owned, tracked slot holds exactly one Value.
        unsafe { cell.data_ptr().cast::<Value>().write(ptr(&second)) };
        assert_eq!(read(&mut vm, interior).unwrap().try_as_i64(), Some(17));
        vm.state.cbgr_mutable_ptrs.remove(&address);
        let error = read(&mut vm, interior).unwrap_err();
        assert!(
            matches!(&error, InterpreterError::InvalidOperand { message }
                if message.contains("field receiver has no live object")),
            "{error}"
        );
    }
}
