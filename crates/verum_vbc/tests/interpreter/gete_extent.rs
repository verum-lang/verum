//! Scalar GetE must validate the same live List storage as ListStorageRead.
use crate::{
    bytecode::encode_instruction,
    instruction::{Instruction, MemSubOpcode, Opcode, Reg},
    interpreter::{Interpreter, InterpreterError, Object, dispatch_table::DISPATCH_TABLE},
    module::{FunctionDescriptor, FunctionId, VbcModule},
    types::TypeId,
    value::Value,
};
use std::mem::size_of_val;

#[path = "sete_extent.rs"]
mod sete_extent;

fn reader(borrowed: bool) -> Interpreter {
    let mut module = VbcModule::new("index_extent".into());
    let mut entry = FunctionDescriptor::new(module.intern_string("read"));
    entry.id = FunctionId(0);
    entry.register_count = 3;
    let arr = if borrowed {
        encode_instruction(
            &Instruction::Ref {
                dst: Reg(2),
                src: Reg(0),
            },
            &mut module.bytecode,
        );
        Reg(2)
    } else {
        Reg(0)
    };
    encode_instruction(
        &Instruction::GetE {
            dst: arr,
            arr,
            idx: Reg(1),
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: arr }, &mut module.bytecode);
    entry.bytecode_length = module.bytecode.len() as u32;
    module.functions.push(entry);
    let mut raw = FunctionDescriptor::new(module.intern_string("storage"));
    raw.id = FunctionId(1);
    raw.register_count = 3;
    raw.bytecode_offset = module.bytecode.len() as u32;
    encode_instruction(
        &Instruction::MemExtended {
            sub_op: MemSubOpcode::ListStorageRead as u8,
            operands: [2, 0, 1].into(),
        },
        &mut module.bytecode,
    );
    encode_instruction(&Instruction::Ret { value: Reg(2) }, &mut module.bytecode);
    raw.bytecode_length = module.bytecode.len() as u32 - raw.bytecode_offset;
    module.functions.push(raw);
    use crate::instruction::HeapSlotAction;
    for action in [
        HeapSlotAction::SharedInit(Reg(1)),
        HeapSlotAction::SharedTake,
    ] {
        let mut entry = FunctionDescriptor::new(module.intern_string("shared_slot"));
        entry.id = FunctionId(module.functions.len() as u32);
        entry.register_count = 3;
        entry.bytecode_offset = module.bytecode.len() as u32;
        encode_instruction(
            &Instruction::HeapSlot {
                dst: Reg(2),
                address: Reg(0),
                action,
                type_ref: crate::types::TypeRef::Concrete(TypeId::LIST),
            },
            &mut module.bytecode,
        );
        encode_instruction(&Instruction::Ret { value: Reg(2) }, &mut module.bytecode);
        entry.bytecode_length = module.bytecode.len() as u32 - entry.bytecode_offset;
        module.functions.push(entry);
    }
    Interpreter::new(module.into())
}

fn list(vm: &mut Interpreter, kind: TypeId, len: i64, cap: i64, backing: Value) -> Value {
    slots(
        vm,
        kind,
        &[Value::from_i64(len), Value::from_i64(cap), backing],
    )
}

fn slots(vm: &mut Interpreter, kind: TypeId, words: &[Value]) -> Value {
    let list = vm
        .state
        .heap
        .alloc_with_init(kind, size_of_val(words), |bytes| {
            for (slot, word) in bytes.chunks_exact_mut(size_of::<Value>()).zip(words) {
                slot.copy_from_slice(&word.bits().to_ne_bytes());
            }
        })
        .unwrap();
    Value::from_ptr(list.as_ptr())
}

fn one_element(vm: &mut Interpreter, kind: TypeId) -> Object {
    let width = kind.list_storage_stride().unwrap() as usize;
    let bytes = Value::from_i64(73).bits().to_ne_bytes();
    vm.state
        .heap
        .alloc_with_init(TypeId::UNIT, width, |data| {
            if width == 1 {
                data[0] = 73;
            } else {
                data.copy_from_slice(&bytes);
            }
        })
        .unwrap()
}

fn read(vm: &mut Interpreter, receiver: Value, index: i64) -> Result<Value, InterpreterError> {
    vm.execute_function_with_args(FunctionId(0), &[receiver, Value::from_i64(index)])
}

fn malformed(vm: &mut Interpreter, receiver: Value, reason: &str) {
    let error = read(vm, receiver, 0).expect_err("invalid storage admitted");
    assert!(
        matches!(&error, InterpreterError::Panic { message } if message.contains(reason)),
        "{error}"
    );
}

#[test]
fn declared_capacity_must_fit_before_even_the_first_element_is_read() {
    for borrowed in [false, true] {
        for kind in [TypeId::LIST, TypeId::BYTE_LIST] {
            let mut vm = reader(borrowed);
            let backing = one_element(&mut vm, kind);
            let data = Value::from_ptr(backing.as_ptr());
            let valid = list(&mut vm, kind, 1, 1, data);
            assert_eq!(read(&mut vm, valid, 0).unwrap().try_as_i64(), Some(73));
            // Even an unchecked decoder stays inside the backing in this probe.
            let oversized = list(&mut vm, kind, 1, 2, data);
            malformed(&mut vm, oversized, "capacity exceeds its allocation extent");
            let bad_len = list(&mut vm, kind, 2, 1, data);
            malformed(&mut vm, bad_len, "length exceeds capacity");
        }
    }
}

#[test]
fn direct_reads_bind_only_the_live_value_prefix_of_managed_storage() {
    use super::DirectList;

    let mut vm = reader(false);
    let object = one_element(&mut vm, TypeId::LIST);
    let data = Value::from_ptr(object.as_ptr());
    for backing in [data, Value::from_ptr(object.data_ptr())] {
        let owner = list(&mut vm, TypeId::LIST, 1, 1, backing);
        let values = DirectList::borrow(&vm.state, owner).unwrap();
        assert_eq!(values.get(0).unwrap().try_as_i64(), Some(73));
        for invalid in [-1, 1, i64::MAX] {
            assert!(values.get(invalid).is_none());
        }
        let empty = list(&mut vm, TypeId::LIST, 0, 1, backing);
        assert!(
            DirectList::borrow(&vm.state, empty)
                .unwrap()
                .get(0)
                .is_none()
        );
    }

    // The general GetE supports these two encodings. Neither is a managed
    // array of full Value slots carried by a regular backing pointer.
    let bytes = one_element(&mut vm, TypeId::BYTE_LIST);
    let packed = list(
        &mut vm,
        TypeId::BYTE_LIST,
        1,
        1,
        Value::from_ptr(bytes.as_ptr()),
    );
    let raw = list(
        &mut vm,
        TypeId::LIST,
        1,
        1,
        Value::from_i64(object.data_ptr() as i64),
    );
    for owner in [packed, raw] {
        assert!(DirectList::borrow(&vm.state, owner).is_none());
        assert_eq!(read(&mut vm, owner, 0).unwrap().try_as_i64(), Some(73));
    }
    let wide = Value::from_u128((1u128 << 64) | 1);
    let one = Value::from_i64(1);
    for fields in [[wide, one, data], [one, wide, data]] {
        let bad = slots(&mut vm, TypeId::LIST, &fields);
        assert!(DirectList::borrow(&vm.state, bad).is_none());
    }
}

#[test]
fn index_diagnostics_and_element_width_follow_the_current_owner() {
    for borrowed in [false, true] {
        let mut vm = reader(borrowed);
        for kind in [TypeId::LIST, TypeId::BYTE_LIST] {
            let object = one_element(&mut vm, kind);
            for backing in [
                Value::from_ptr(object.as_ptr()),
                Value::from_i64(object.data_ptr() as i64),
            ] {
                let receiver = list(&mut vm, kind, 1, 1, backing);
                assert_eq!(read(&mut vm, receiver, 0).unwrap().try_as_i64(), Some(73));
                for i in [-1, 1] {
                    assert!(
                        matches!(read(&mut vm, receiver, i), Err(InterpreterError::IndexOutOfBounds {index, length: 1}) if index == i)
                    );
                }
            }
            let empty = list(&mut vm, kind, 0, 0, Value::from_i64(0));
            assert!(matches!(
                read(&mut vm, empty, 0),
                Err(InterpreterError::IndexOutOfBounds {
                    index: 0,
                    length: 0
                })
            ));
        }
    }
}

#[test]
fn registered_backing_respects_the_remaining_extent() {
    let mut vm = reader(false);
    let words = [Value::from_i64(53), Value::from_i64(89)];
    let base = words.as_ptr() as usize;
    let tail = std::ptr::addr_of!(words[1]) as usize;
    vm.state
        .cbgr_bridge_extents
        .insert(base, size_of_val(&words));
    let receiver = list(&mut vm, TypeId::LIST, 1, 1, Value::from_i64(tail as i64));
    assert_eq!(read(&mut vm, receiver, 0).unwrap().try_as_i64(), Some(89));
    let oversized = list(&mut vm, TypeId::LIST, 1, 2, Value::from_i64(tail as i64));
    malformed(&mut vm, oversized, "capacity exceeds its allocation extent");
    vm.state.cbgr_bridge_extents.remove(&base);
    malformed(&mut vm, receiver, "no live allocation extent");
}

#[test]
fn capacity_product_cannot_wrap() {
    let mut vm = reader(false);
    let allocation = one_element(&mut vm, TypeId::LIST);
    let receiver = list(
        &mut vm,
        TypeId::LIST,
        1,
        i64::MAX,
        Value::from_ptr(allocation.as_ptr()),
    );
    malformed(&mut vm, receiver, "capacity byte extent overflow");
}

#[test]
fn both_reads_reject_a_retired_bridge_even_before_physical_release() {
    use super::super::ffi_extended::{
        cbgr_user_allocate, cbgr_user_deallocate, cbgr_user_invalidate,
    };
    let mut vm = reader(false);
    let base = cbgr_user_allocate(&mut vm.state, 16, 8);
    assert_ne!(base, 0);
    // The CBGR allocator zeroes all sixteen bytes. Use a packed interior
    // subslice so a lookup at the supplied address would miss the header.
    let owner = list(&mut vm, TypeId::BYTE_LIST, 2, 8, Value::from_i64(base + 8));
    let args = [owner, Value::from_i64(1)];
    for index in [0, 1] {
        let value = vm
            .execute_function_with_args(FunctionId(index), &args)
            .unwrap();
        assert_eq!(value.try_as_i64(), Some(0));
    }
    cbgr_user_invalidate(&mut vm.state, base).unwrap();
    assert_eq!(
        vm.state.cbgr_bridge_extents.get(&(base as usize)),
        Some(&16)
    );
    for index in [0, 1] {
        let error = vm
            .execute_function_with_args(FunctionId(index), &args)
            .unwrap_err();
        assert!(
            matches!(&error, InterpreterError::InvalidOperand {message}
            if message.contains("retired bridge allocation")),
            "{error}"
        );
    }
    cbgr_user_deallocate(&mut vm.state, base);
}

#[test]
fn logical_index_stops_at_length_even_when_storage_has_an_initialized_spare_slot() {
    let mut vm = reader(false);
    let data = slots(
        &mut vm,
        TypeId::UNIT,
        &[Value::from_i64(41), Value::from_i64(59)],
    );
    let owner = list(&mut vm, TypeId::LIST, 1, 2, data);
    assert!(matches!(
        read(&mut vm, owner, 1),
        Err(InterpreterError::IndexOutOfBounds {
            index: 1,
            length: 1
        })
    ));
    let spare = vm
        .execute_function_with_args(FunctionId(1), &[owner, Value::from_i64(1)])
        .unwrap();
    assert_eq!(spare.try_as_i64(), Some(59));
}

#[test]
fn truncated_header_and_oversized_words_do_not_alias_valid_storage() {
    let mut vm = reader(false);
    let one = Value::from_i64(1);
    let wide = Value::from_u128((1u128 << 64) | 1);
    let data = slots(&mut vm, TypeId::UNIT, &[Value::from_i64(3)]);
    let short = slots(&mut vm, TypeId::LIST, &[one, one]);
    malformed(&mut vm, short, "truncated header");
    let cap = slots(&mut vm, TypeId::LIST, &[one, wide, data]);
    malformed(&mut vm, cap, "capacity is not a nonnegative Int");
    let len = slots(&mut vm, TypeId::LIST, &[wide, one, data]);
    malformed(&mut vm, len, "length exceeds capacity");
    let address = data.as_ptr::<u8>() as usize;
    let pointer = Value::from_u128((1u128 << 64) | address as u128);
    let owner = list(&mut vm, TypeId::LIST, 1, 1, pointer);
    malformed(&mut vm, owner, "exceeds pointer width");
    let valid = list(&mut vm, TypeId::LIST, 1, 1, data);
    let result = vm
        .execute_function_with_args(FunctionId(0), &[valid, Value::from_i128(0)])
        .unwrap();
    assert_eq!(result.try_as_i64(), Some(3));
    let invalid =
        vm.execute_function_with_args(FunctionId(0), &[valid, Value::from_u128(1u128 << 64)]);
    assert!(
        matches!(invalid, Err(InterpreterError::Panic {message}) if message.contains("representable Int"))
    );
}

#[test]
fn value_slot_read_binds_the_selected_hessian_coordinate_even_if_dst_is_the_owner() {
    let mut vm = reader(false);
    let data = slots(
        &mut vm,
        TypeId::UNIT,
        &[Value::from_f64(2.0), Value::from_f64(5.0)],
    );
    let owner = list(&mut vm, TypeId::LIST, 2, 2, data);
    let s = &mut vm.state;
    s.call_stack
        .push_frame(FunctionId(0), 3, 0, Reg(0))
        .unwrap();
    s.registers.push_frame(3);
    s.set_reg(Reg(0), owner);
    s.set_reg(Reg(1), Value::from_i64(1));
    super::begin_hessian(s, owner).unwrap();
    let coordinate = s.grad_tape.current_scope().unwrap().wrt[1];
    s.set_pc(1);
    DISPATCH_TABLE[Opcode::GetE as usize](s).unwrap();
    assert_eq!(s.get_reg(Reg(0)).try_as_f64(), Some(5.0));
    assert_eq!(
        s.grad_reg_nodes.get(&0),
        Some(&(coordinate, 5.0f64.to_bits()))
    );
}

#[test]
fn a_live_replacement_cannot_renew_a_register_borrow() {
    use crate::interpreter::{CbgrTarget, CbgrViolationKind};
    for (function, opcode, wrapped) in [
        (0, Opcode::GetE, false),
        (0, Opcode::GetE, true),
        (1, Opcode::MemExtended, false),
    ] {
        let mut vm = reader(false);
        let initial = slots(&mut vm, TypeId::UNIT, &[Value::from_i64(41)]);
        let original = list(&mut vm, TypeId::LIST, 1, 1, initial);
        let next = slots(&mut vm, TypeId::UNIT, &[Value::from_i64(73)]);
        let replacement = list(&mut vm, TypeId::LIST, 1, 1, next);
        vm.state
            .call_stack
            .push_frame(FunctionId(function), 3, 0, Reg(0))
            .unwrap();
        vm.state.registers.push_frame(3);
        vm.state.set_reg(Reg(2), original);
        let reference = Value::cbgr_regref(2, vm.state.registers.get_generation(2), false);
        let receiver = if wrapped {
            let inner = slots(&mut vm, TypeId::SHARED, &[Value::from_i64(1), reference]);
            slots(&mut vm, TypeId::SHARED, &[Value::from_i64(1), inner])
        } else {
            reference
        };
        let s = &mut vm.state;
        s.config.cbgr_enabled = true;
        s.set_reg(Reg(0), receiver);
        s.set_reg(Reg(1), Value::from_i64(0));
        s.set_pc(1);
        DISPATCH_TABLE[opcode as usize](s).unwrap();
        let dst = if function == 0 { Reg(0) } else { Reg(2) };
        assert_eq!(s.get_reg(dst).try_as_i64(), Some(41));
        s.registers.bump_generation(2);
        s.set_reg(Reg(2), replacement);
        s.set_reg(Reg(0), receiver);
        s.set_pc(1);
        let before = s.get_reg(dst);
        assert!(matches!(DISPATCH_TABLE[opcode as usize](s),
            Err(InterpreterError::CbgrPanic {failure,..})
                if failure.kind == CbgrViolationKind::GenerationMismatch
                    && failure.target == CbgrTarget::Register(2)));
        assert_eq!(s.get_reg(dst).bits(), before.bits());
    }
}

#[test]
fn source_shared_requires_the_live_allocation_and_initialized_payload() {
    use super::super::ffi_extended::{
        cbgr_user_allocate, cbgr_user_deallocate, cbgr_user_header_generation,
    };
    use crate::interpreter::CbgrViolationKind;
    let mut vm = reader(false);
    let backing = one_element(&mut vm, TypeId::LIST);
    let owner = list(
        &mut vm,
        TypeId::LIST,
        1,
        1,
        Value::from_ptr(backing.as_ptr()),
    );
    let base = cbgr_user_allocate(&mut vm.state, 24, 8);
    assert_ne!(base, 0);
    let (generation, epoch) = cbgr_user_header_generation(&vm.state, base).unwrap();
    let address = Value::from_i64(base);
    let carrier = |vm: &mut Interpreter, gen_id: u32, stamp: u16| {
        slots(
            vm,
            TypeId::SHARED,
            &[
                address,
                Value::from_i64(gen_id.into()),
                Value::from_i64(stamp.into()),
            ],
        )
    };
    let valid = carrier(&mut vm, generation, epoch);
    vm.execute_function_with_args(FunctionId(2), &[address, owner])
        .unwrap();
    assert_eq!(read(&mut vm, valid, 0).unwrap().try_as_i64(), Some(73));
    let old = carrier(&mut vm, generation.wrapping_add(1), epoch);
    assert!(matches!(
        read(&mut vm, old, 0),
        Err(InterpreterError::CbgrViolation {
            kind: CbgrViolationKind::GenerationMismatch,
            ..
        })
    ));
    let old = carrier(&mut vm, generation, epoch.wrapping_add(1));
    assert!(matches!(
        read(&mut vm, old, 0),
        Err(InterpreterError::CbgrViolation {
            kind: CbgrViolationKind::EpochExpired,
            ..
        })
    ));
    let taken = vm
        .execute_function_with_args(FunctionId(3), &[address])
        .unwrap();
    assert_eq!(taken.bits(), owner.bits());
    assert!(matches!(
        read(&mut vm, valid, 0),
        Err(InterpreterError::InvalidOperand { .. })
    ));
    cbgr_user_deallocate(&mut vm.state, base);
}

#[test]
fn short_shared_owners_and_unbounded_nesting_are_rejected() {
    let mut vm = reader(false);
    let one = Value::from_i64(1);
    let truncated = slots(&mut vm, TypeId::SHARED, &[one]);
    assert!(matches!(
        read(&mut vm, truncated, 0),
        Err(InterpreterError::InvalidOperand { .. })
    ));
    let data = slots(&mut vm, TypeId::UNIT, &[Value::from_i64(41)]);
    let mut owner = list(&mut vm, TypeId::LIST, 1, 1, data);
    for _ in 0..16 {
        owner = slots(&mut vm, TypeId::SHARED, &[one, owner]);
    }
    assert_eq!(read(&mut vm, owner, 0).unwrap().try_as_i64(), Some(41));
    owner = slots(&mut vm, TypeId::SHARED, &[one, owner]);
    assert!(matches!(
        read(&mut vm, owner, 0),
        Err(InterpreterError::InvalidOperand { .. })
    ));
}

fn raw_view(ptr: *mut u8, len: u64, format: u32) -> Value {
    let mut view = crate::FatRef::slice(ptr, 0, 0, crate::Capabilities::READ_ONLY, len);
    view.reserved = format;
    Value::from_fat_ref(view)
}

#[test]
fn raw_gete_and_reslicing_reject_retirement_before_bridge_release() {
    use super::super::ffi_extended::{
        cbgr_user_allocate, cbgr_user_deallocate, cbgr_user_invalidate,
    };

    for borrowed in [false, true] {
        let mut vm = reader(borrowed);
        let base = cbgr_user_allocate(&mut vm.state, 16, 8);
        assert_ne!(base, 0);
        let tail = (base + 8) as *mut u8;
        let bytes = vm.state.heap.alloc_byte_slice(tail, 8).unwrap();
        let whole = Value::from_ptr(bytes.as_ptr());
        let range = slots(
            &mut vm,
            TypeId::RANGE,
            &[
                Value::from_i64(1),
                Value::from_i64(4),
                Value::from_bool(false),
            ],
        );
        let part = vm
            .execute_function_with_args(FunctionId(0), &[whole, range])
            .unwrap();
        let views = [
            (whole, 8),
            (part, 3),
            (raw_view(base as *mut u8, 16, 1), 16),
            (raw_view(tail, 8, 1), 8),
            (raw_view(tail, 4, 2), 4),
        ];
        for (view, len) in views {
            assert_eq!(read(&mut vm, view, len - 1).unwrap().try_as_i64(), Some(0));
            assert!(matches!(
                read(&mut vm, view, len),
                Err(InterpreterError::Panic { .. })
            ));
        }
        cbgr_user_invalidate(&mut vm.state, base).unwrap();
        assert_eq!(
            vm.state.cbgr_bridge_extents.get(&(base as usize)),
            Some(&16)
        );
        for (view, _) in views {
            assert!(matches!(
                read(&mut vm, view, 0),
                Err(InterpreterError::InvalidOperand { message }) if message.contains("retired bridge allocation")
            ));
        }
        assert!(matches!(
            vm.execute_function_with_args(FunctionId(0), &[whole, range]),
            Err(InterpreterError::InvalidOperand { message }) if message.contains("retired bridge allocation")
        ));
        cbgr_user_deallocate(&mut vm.state, base);
    }
}

#[test]
fn raw_gete_checks_the_whole_registered_view_in_physical_bytes() {
    let mut storage = [Value::from_i64(19), Value::from_i64(31)];
    let mut vm = reader(false);
    let base = storage.as_mut_ptr().cast::<u8>();
    let tail = base.wrapping_add(size_of::<Value>());
    let bytes = vm.state.heap.alloc_byte_slice(tail, 9).unwrap();
    vm.state
        .cbgr_bridge_extents
        .insert(base.addr(), size_of_val(&storage));
    for malformed in [
        Value::from_ptr(bytes.as_ptr()),
        raw_view(tail, 9, 1),
        raw_view(tail, 5, 2),
        raw_view(tail, 3, 4),
        raw_view(tail, 2, 8),
        raw_view(tail, 3, 0x84),
        raw_view(tail, 2, 0x88),
        raw_view(tail, 2, 0),
        raw_view(tail, 2, 3),
    ] {
        assert!(matches!(
            read(&mut vm, malformed, 0),
            Err(InterpreterError::InvalidOperand { message }) if message.contains("bridge allocation extent")
        ));
    }
    assert!(matches!(
        read(&mut vm, raw_view(tail, u64::MAX, 0), 0),
        Err(InterpreterError::InvalidOperand { message }) if message.contains("extent overflow")
    ));
    assert!(matches!(
        read(&mut vm, raw_view(tail.wrapping_add(1), 1, 0), 0),
        Err(InterpreterError::InvalidOperand { message }) if message.contains("aligned Value")
    ));
    assert!(matches!(
        read(&mut vm, raw_view(tail, 0, 1), 0),
        Err(InterpreterError::Panic { .. })
    ));
    let word = raw_view(tail, 1, 0);
    assert_eq!(read(&mut vm, word, 0).unwrap().try_as_i64(), Some(31));
    vm.state.cbgr_bridge_extents.remove(&base.addr());
    // Caller-owned, unregistered raw views keep their original contract.
    assert_eq!(read(&mut vm, word, 0).unwrap().try_as_i64(), Some(31));

    // Supply actual packed floats. The upper word of a tagged Int can be a NaN.
    let mut floats = [1.0f32, 2.0, 3.0, -4.25];
    let first = floats.as_mut_ptr();
    vm.state
        .cbgr_bridge_extents
        .insert(first.addr(), size_of_val(&floats));
    let span = raw_view(first.wrapping_add(2).cast(), 2, 0x84);
    let last = read(&mut vm, span, 1).unwrap();
    assert!(last.is_float());
    assert_eq!(last.try_as_f64(), Some(-4.25));
    vm.state.cbgr_bridge_extents.remove(&first.addr());
}

#[test]
fn raw_gete_checks_do_not_replace_the_array_incarnation_check() {
    let mut vm = reader(true);
    let array = vm
        .state
        .heap
        .alloc_with_init(TypeId::U16, 4, |data| {
            data[2..].copy_from_slice(&0x7fa1u16.to_ne_bytes());
        })
        .unwrap();
    let mut view = crate::FatRef::slice(
        array.data_ptr().wrapping_add(2),
        array.generation(),
        array.epoch(),
        crate::Capabilities::READ_ONLY,
        1,
    );
    view.offset = crate::interpreter::heap::OBJECT_HEADER_SIZE as u32 + 2;
    view.reserved = 2;
    assert_eq!(
        read(&mut vm, Value::from_fat_ref(view), 0)
            .unwrap()
            .try_as_i64(),
        Some(0x7fa1)
    );
    view.thin.generation ^= 1;
    assert!(matches!(
        read(&mut vm, Value::from_fat_ref(view), 0),
        Err(InterpreterError::CbgrViolation {
            kind: crate::interpreter::CbgrViolationKind::UseAfterFree,
            ..
        })
    ));
}

const START: FunctionId = FunctionId(0);
const NEXT: FunctionId = FunctionId(1);
const GET: FunctionId = FunctionId(2);
const UNCHECKED: FunctionId = FunctionId(3);
const FROM_SLICE: FunctionId = FunctionId(4);

fn slice_readers() -> Interpreter {
    use crate::instruction::{CbgrSubOpcode, TensorSubOpcode};
    let mut module = VbcModule::new("slice_readers".into());
    let dst = Reg(3);
    for (id, op) in [
        (
            START,
            Instruction::IterNew {
                dst,
                iterable: Reg(0),
            },
        ),
        (
            NEXT,
            Instruction::IterNext {
                dst,
                has_next: Reg(2),
                iter: Reg(0),
            },
        ),
        (
            GET,
            Instruction::CbgrExtended {
                sub_op: CbgrSubOpcode::SliceGet as u8,
                operands: [3, 0, 1].into(),
            },
        ),
        (
            UNCHECKED,
            Instruction::CbgrExtended {
                sub_op: CbgrSubOpcode::SliceGetUnchecked as u8,
                operands: [3, 0, 1].into(),
            },
        ),
        (
            FROM_SLICE,
            Instruction::TensorExtended {
                sub_op: TensorSubOpcode::FromSliceArgs as u8,
                operands: [3, 0, 1, 2].into(),
            },
        ),
    ] {
        let mut entry = FunctionDescriptor::new(module.intern_string("probe"));
        entry.id = id;
        entry.register_count = 4;
        entry.bytecode_offset = module.bytecode.len() as u32;
        encode_instruction(&op, &mut module.bytecode);
        encode_instruction(&Instruction::Ret { value: dst }, &mut module.bytecode);
        entry.bytecode_length = module.bytecode.len() as u32 - entry.bytecode_offset;
        module.functions.push(entry);
    }
    Interpreter::new(module.into())
}

#[test]
fn raw_slice_readers_recheck_a_live_bridge_after_retirement() {
    use super::super::ffi_extended::{
        cbgr_user_allocate, cbgr_user_deallocate, cbgr_user_invalidate,
    };
    let mut vm = slice_readers();
    let base = cbgr_user_allocate(&mut vm.state, 16, 8);
    assert_ne!(base, 0);
    let tail = (base + 8) as *mut u8;
    let bytes = Value::from_ptr(vm.state.heap.alloc_byte_slice(tail, 2).unwrap().as_ptr());
    let fat = raw_view(tail, 2, 4);
    let tensor = [
        fat,
        Value::from_i64(2),
        Value::from_i64(crate::dtype::DType::F64 as i64),
    ];
    let live = vm.execute_function_with_args(FROM_SLICE, &tensor).unwrap();
    vm.state.heap.tensor_owner(live).unwrap();
    let views = [bytes, fat, raw_view(base as *mut u8, 2, 8)];
    let cursors = views.map(|view| {
        for op in [GET, UNCHECKED] {
            let last = vm
                .execute_function_with_args(op, &[view, Value::from_i64(1)])
                .unwrap();
            assert_eq!(last.try_as_i64(), Some(0));
        }
        let iter = vm.execute_function_with_args(START, &[view]).unwrap();
        assert_eq!(
            vm.execute_function_with_args(NEXT, &[iter])
                .unwrap()
                .try_as_i64(),
            Some(0)
        );
        iter
    });
    cbgr_user_invalidate(&mut vm.state, base).unwrap();
    assert_eq!(
        vm.state.cbgr_bridge_extents.get(&(base as usize)),
        Some(&16)
    );
    let retired = |result| {
        assert!(
            matches!(result,
                Err(InterpreterError::InvalidOperand { ref message }) if message.contains("retired bridge allocation")
            ),
            "{result:?}"
        )
    };
    retired(vm.execute_function_with_args(FROM_SLICE, &tensor));
    for (view, cursor) in views.into_iter().zip(cursors) {
        for op in [GET, UNCHECKED] {
            retired(vm.execute_function_with_args(op, &[view, Value::from_i64(1)]));
        }
        // A failed read cannot consume the second element.
        for _ in 0..2 {
            retired(vm.execute_function_with_args(NEXT, &[cursor]));
        }
        assert!(matches!(
            vm.execute_function_with_args(GET, &[view, Value::from_i64(2)]),
            Err(InterpreterError::IndexOutOfBounds {
                index: 2,
                length: 2
            })
        ));
    }
    cbgr_user_deallocate(&mut vm.state, base);
}

#[test]
fn raw_slice_readers_require_the_complete_registered_extent() {
    let mut vm = slice_readers();
    // Even a regression would read initialized host memory. Only the first
    // four floats are registered, leaving two visible floats from the tail.
    let mut host = [1.0f32, 2.0, 3.0, 4.0, 5.0];
    let ptr = host.as_mut_ptr();
    let tail = ptr.wrapping_add(2).cast();
    vm.state.cbgr_bridge_extents.insert(ptr.addr(), 16);
    let fat = raw_view(tail, 3, 0x84);
    let bytes = Value::from_ptr(vm.state.heap.alloc_byte_slice(tail, 9).unwrap().as_ptr());
    let truncated = |result| {
        assert!(
            matches!(result,
                Err(InterpreterError::InvalidOperand { ref message }) if message.contains("bridge allocation extent")
            ),
            "{result:?}"
        )
    };
    for view in [fat, bytes] {
        let cursor = vm.execute_function_with_args(START, &[view]).unwrap();
        truncated(vm.execute_function_with_args(NEXT, &[cursor]));
        for op in [GET, UNCHECKED] {
            truncated(vm.execute_function_with_args(op, &[view, Value::from_i64(0)]));
        }
    }
    let tensor = [
        fat,
        Value::from_i64(3),
        Value::from_i64(crate::dtype::DType::F64 as i64),
    ];
    truncated(vm.execute_function_with_args(FROM_SLICE, &tensor));
    vm.state.cbgr_bridge_extents.remove(&ptr.addr());
    let live = vm.execute_function_with_args(FROM_SLICE, &tensor).unwrap();
    vm.state.heap.tensor_owner(live).unwrap();
}
