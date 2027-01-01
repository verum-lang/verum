use super::*;
use crate::{VbcModule, interpreter::Interpreter};

fn vm() -> Interpreter { Interpreter::new(VbcModule::new("text_lifecycle".into()).into()) }

fn owned(vm: &mut Interpreter, bytes: &[u8], capacity: usize) -> Value {
    assert!(bytes.len() <= capacity);
    let address = super::super::ffi_extended::cbgr_user_allocate(&mut vm.state, capacity as i64 + 1, 1);
    assert_ne!(address, 0);
    // SAFETY: this real allocator supplied capacity+1 writable bytes.
    unsafe {
        std::ptr::write_bytes(address as *mut u8, 0x7f, capacity + 1);
        std::ptr::copy_nonoverlapping(bytes.as_ptr(), address as *mut u8, bytes.len());
    }
    let value = adopt_owned(&mut vm.state, Value::from_i64(address), Value::from_i64(bytes.len() as i64),
        Value::from_i64(capacity as i64)).unwrap();
    // SAFETY: adoption retains the complete live byte allocation in value.
    assert_eq!(unsafe { *((address as *const u8).add(bytes.len())) }, 0);
    value
}

#[test]
fn private_reads_revalidate_the_owned_buffer_even_for_empty_text() {
    use super::super::{byte_ops::BorrowedBytes, ffi_extended::cbgr_user_invalidate};
    use std::sync::atomic::{AtomicU16, Ordering};
    use verum_common::layout::{ALLOCATION_HEADER_CAPABILITIES_OFFSET, ALLOCATION_HEADER_SIZE};

    let mut vm = vm();
    for bytes in [b"".as_slice(), b"real\0bytes"] {
        let value = owned(&mut vm, bytes, 24);
        let storage = TextStorage::checked(&vm.state, value).unwrap();
        let address = storage.data.addr();
        let view = |vm: &Interpreter| {
            BorrowedBytes::from_text(&vm.state, value).map(|v| {
                assert_eq!(v.bytes(), bytes);
                v.charge()
            })
        };
        assert_eq!(view(&vm), Some(heap::OBJECT_HEADER_SIZE + 16));
        // A shorter extent still holds all used bytes, but no longer
        // authenticates the complete allocation including its terminator.
        assert_eq!(vm.state.cbgr_bridge_extents.get(&address), Some(&25));
        vm.state.cbgr_bridge_extents.insert(address, 24);
        assert_eq!(view(&vm), None);
        vm.state.cbgr_bridge_extents.insert(address, 25);
        vm.state.cbgr_mutable_ptrs.insert(address);
        assert_eq!(view(&vm), None);
        vm.state.cbgr_mutable_ptrs.remove(&address);

        let header = address - ALLOCATION_HEADER_SIZE as usize;
        assert!(vm.state.cbgr_allocations.contains(&header));
        let caps = header + ALLOCATION_HEADER_CAPABILITIES_OFFSET as usize;
        // SAFETY: the allocator above owns this live aligned header until
        // destroy. Use the same atomic capability field as bridge readers.
        let caps = unsafe { &*(caps as *const AtomicU16) };
        let saved = caps.swap(Capabilities::WRITE, Ordering::SeqCst);
        assert_eq!(view(&vm), None);
        caps.store(saved, Ordering::SeqCst);
        assert_eq!(view(&vm), Some(heap::OBJECT_HEADER_SIZE + 16));

        assert!(cbgr_user_invalidate(&mut vm.state, address as i64).is_some());
        // Invalidation revokes reads but keeps the release receipt live.
        assert!(storage.validate_release(&vm.state).is_ok());
        assert_eq!(view(&vm), None);
        storage.destroy(&mut vm.state).unwrap();
        assert_eq!(view(&vm), None);
        assert!(!vm.state.cbgr_allocations.contains(&header));
    }
}

#[test]
fn owned_buffer_and_descriptor_are_retired_exactly_once() {
    let mut vm = vm();
    let initial = (vm.state.heap.object_count(), vm.state.cbgr_bridge_extents.len());
    for bytes in [b"".as_slice(), b"retained bytes"] {
        let value = owned(&mut vm, bytes, bytes.len());
        let storage = TextStorage::checked(&vm.state, value).unwrap();
        let data = storage.data as usize;
        storage.destroy(&mut vm.state).unwrap();
        assert!(!vm.state.heap.contains(value.as_ptr()));
        assert!(!vm.state.cbgr_bridge_extents.contains_key(&data));
        assert!(TextStorage::checked(&vm.state, value).is_err());
        assert_eq!((vm.state.heap.object_count(), vm.state.cbgr_bridge_extents.len()), initial);
    }
}

#[test]
fn explicit_release_then_automatic_storage_cleanup_does_not_double_free() {
    let mut vm = vm();
    let value = owned(&mut vm, b"payload", 64);
    TextStorage::checked(&vm.state, value).unwrap().release_contents(&mut vm.state).unwrap();
    assert!(vm.state.heap.contains(value.as_ptr()));
    assert!(vm.state.cbgr_bridge_extents.is_empty());
    let empty = TextStorage::checked(&vm.state, value).unwrap();
    assert_eq!((empty.len, empty.capacity), (0, 0));
    empty.destroy(&mut vm.state).unwrap();
    assert_eq!(vm.state.heap.object_count(), 0);
    assert_eq!(vm.state.heap.stats().total_frees, 1);
}

#[test]
fn inline_storage_releases_its_record_without_treating_interior_bytes_as_cbgr() {
    let mut vm = vm();
    for capacity in [None, Some(64)] {
        let object = match capacity {
            Some(capacity) => vm.state.heap.alloc_text_with_capacity(b"owned inline", capacity),
            None => vm.state.heap.alloc_text(b"owned inline"),
        }.unwrap();
        let value = Value::from_ptr(object.as_ptr().cast::<u8>());
        TextStorage::checked(&vm.state, value).unwrap().destroy(&mut vm.state).unwrap();
        assert!(vm.state.cbgr_bridge_extents.is_empty());
        assert_eq!(vm.state.heap.object_count(), 0);
    }
}

#[test]
fn erasure_respects_access_to_the_original_cbgr_extent() {
    use super::super::cbgr_helpers::{encode_cbgr_ref, encode_cbgr_ref_mut};
    let mut vm = vm();
    let value = owned(&mut vm, b"secret", 17);
    let data = TextStorage::checked(&vm.state, value).unwrap().data;
    let slot = vm.state.registers.push_frame(1);
    vm.state.registers.set_absolute(slot, value);
    let generation = vm.state.registers.get_generation(slot);
    let read = encode_cbgr_ref(slot, generation);
    assert!(matches!(try_zero_owned(&mut vm.state, read), Err(InterpreterError::CapabilityDenied { .. })));
    let write = encode_cbgr_ref_mut(slot, generation);
    assert!(try_zero_owned(&mut vm.state, write).unwrap());
    let storage = TextStorage::checked(&vm.state, value).unwrap();
    assert_eq!((storage.data, storage.len, storage.capacity), (data, 6, 17));
    // SAFETY: this original CBGR allocation remains live, with capacity+1 bytes.
    assert_eq!(unsafe { std::slice::from_raw_parts(data, 8) }, &[0, 0, 0, 0, 0, 0, 0, 0x7f]);
    storage.destroy(&mut vm.state).unwrap();
}

#[test]
fn cached_literal_ownership_survives_local_cleanup() {
    let mut vm = vm();
    let object = vm.state.heap.alloc_text(b"module literal").unwrap();
    // SAFETY: this fixture acts as the module-cache producer on its own object.
    unsafe { (*object.as_ptr()).flags.insert(heap::ObjectFlags::MODULE_LITERAL); }
    let value = Value::from_ptr(object.as_ptr().cast::<u8>());
    TextStorage::checked(&vm.state, value).unwrap().destroy(&mut vm.state).unwrap();
    let live = TextStorage::checked(&vm.state, value).unwrap();
    assert_eq!(live.len, 14);
    assert!(live.release_contents(&mut vm.state).is_err());
    assert_eq!(vm.state.heap.stats().total_frees, 0);
}

#[test]
fn admission_refuses_forged_interior_or_mismatched_allocation_without_consuming_it() {
    let mut vm = vm();
    let address = super::super::ffi_extended::cbgr_user_allocate(&mut vm.state, 17, 1);
    for (pointer, len, cap) in [(address + 1, 9, 15), (address, 9, 15),
        (address, 17, 16), (address, -1, 16), (address, 0, -1), (4096, 0, 0)]
    {
        assert!(adopt_owned(&mut vm.state, Value::from_i64(pointer), Value::from_i64(len),
            Value::from_i64(cap)).is_err());
        assert_eq!(vm.state.heap.object_count(), 0);
        assert_eq!(vm.state.cbgr_bridge_extents.len(), 1);
    }
    super::super::ffi_extended::cbgr_user_deallocate(&mut vm.state, address);
}

#[test]
fn a_text_tag_and_capacity_do_not_authorize_destruction() {
    let mut vm = vm();
    let object = vm.state.heap.alloc(TypeId::TEXT, heap::TEXT_RECORD_SIZE).unwrap();
    // SAFETY: a complete initialized but unreceipted Text-shaped record.
    unsafe {
        let fields = object.data_ptr().cast::<Value>();
        fields.write(Value::nil());
        fields.add(1).write(Value::from_i64(0));
        fields.add(2).write(Value::from_i64(0));
    }
    let value = Value::from_ptr(object.as_ptr().cast::<u8>());
    let storage = TextStorage::checked(&vm.state, value).unwrap();
    assert!(storage.destroy(&mut vm.state).is_err());
    assert!(vm.state.heap.contains(value.as_ptr()));
}

#[test]
fn refused_replacement_preserves_the_owner_and_reclaims_the_unpublished_buffer() {
    use crate::value::{Capabilities, ThinRef};
    let mut vm = vm();
    let previous = owned(&mut vm, b"previous", 16);
    let before = (vm.state.heap.object_count(), vm.state.cbgr_bridge_extents.len());
    let replacement = owned(&mut vm, b"replacement", 32);
    let mut slot = previous;
    let readonly = Value::from_thin_ref(ThinRef::new(
        (&mut slot as *mut Value).cast(), 1, 0, Capabilities::READ_ONLY,
    ));
    assert!(matches!(replace(&mut vm.state, previous, readonly, replacement),
        Err(InterpreterError::CapabilityDenied { .. })));
    assert_eq!(slot, previous);
    assert_eq!((vm.state.heap.object_count(), vm.state.cbgr_bridge_extents.len()), before);
    assert!(!vm.state.heap.contains(replacement.as_ptr()));
    let storage = TextStorage::checked(&vm.state, previous).unwrap();
    // SAFETY: the preserved descriptor still owns the complete checked prefix.
    assert_eq!(unsafe { std::slice::from_raw_parts(storage.data, storage.len) }, b"previous");
    storage.destroy(&mut vm.state).unwrap();
}

#[test]
fn replacement_publishes_before_retiring_old_storage_and_allows_identity() {
    use crate::value::{Capabilities, ThinRef};
    let mut vm = vm();
    let previous = owned(&mut vm, b"previous", 16);
    let replacement = owned(&mut vm, b"replacement", 32);
    let mut slot = previous;
    let writable = Value::from_thin_ref(ThinRef::new(
        (&mut slot as *mut Value).cast(), 1, 0, Capabilities::MUT_EXCLUSIVE,
    ));
    assert!(replace(&mut vm.state, previous, writable, replacement).unwrap());
    assert_eq!(slot, replacement);
    assert!(!vm.state.heap.contains(previous.as_ptr()));
    assert_eq!(vm.state.cbgr_bridge_extents.len(), 1);
    assert!(replace(&mut vm.state, replacement, writable, replacement).unwrap());
    assert_eq!(vm.state.heap.object_count(), 1);
    TextStorage::checked(&vm.state, replacement).unwrap().destroy(&mut vm.state).unwrap();
    assert!(vm.state.cbgr_bridge_extents.is_empty());
}

fn assert_storage(vm: &Interpreter, owner: Value, expected: &[u8], capacity: usize) {
    let live = TextStorage::checked(&vm.state, owner).unwrap();
    assert_eq!((live.len, live.capacity), (expected.len(), capacity));
    // SAFETY: the live reserved buffer includes the terminator slot.
    let bytes = unsafe { std::slice::from_raw_parts(live.data, live.len + 1) };
    assert_eq!(&bytes[..live.len], expected);
    assert_eq!(bytes[live.len], 0);
}

#[test]
fn text_clones_retain_independent_owners_across_typed_drops() {
    use crate::{
        FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeRef, bytecode::encode_instruction,
    };

    let text = TypeRef::Concrete(TypeId::TEXT);
    for op in [
        I::Clone { dst: Reg(2), src: Reg(1) },
        I::CloneTyped { dst: Reg(2), src: Reg(1), type_ref: text.clone() },
    ] {
        let mut module = VbcModule::new("text_copy".into());
        let mut entry = FunctionDescriptor::new(module.intern_string("rotate"));
        entry.id = FunctionId(0);
        entry.register_count = 3;
        entry.return_type = text.clone();
        for instruction in [
            op,
            I::DropTyped { src: Reg(0), type_ref: text.clone() },
            I::Ret { value: Reg(2) },
        ] {
            encode_instruction(&instruction, &mut module.bytecode);
        }
        entry.bytecode_length = module.bytecode.len() as u32;
        let id = module.add_function(entry);
        module.header.function_table_count = 1;
        let mut vm = Interpreter::new(module.into());
        let baseline = (vm.state.heap.object_count(), vm.state.heap.allocated());
        let bytes = "independent\0文本".as_bytes();
        let tiny = Value::from_small_string("x").unwrap();
        let mut previous = tiny;
        let mut current = owned(&mut vm, bytes, 64);
        let mut stable_bytes = None;
        for round in 0..32 {
            // Keep the source and its copy live together until the next call.
            let copy = vm.execute_function_with_args(id, &[previous, current]).unwrap();
            assert_ne!(copy.to_bits(), current.to_bits());
            let source = TextStorage::checked(&vm.state, current).unwrap();
            let result = TextStorage::checked(&vm.state, copy).unwrap();
            assert_ne!(result.data, source.data);
            assert!(result.object.header().flags.contains(heap::ObjectFlags::TEXT_INLINE));
            assert_storage(&vm, current, bytes, if round == 0 { 64 } else { bytes.len() });
            assert_storage(&vm, copy, bytes, bytes.len());
            assert_eq!(vm.state.heap.object_count(), baseline.0 + 2);
            // The initial CBGR buffer retires on the second call.
            if round > 0 {
                assert!(vm.state.cbgr_bridge_extents.is_empty());
                let live = vm.state.heap.allocated();
                assert_eq!(*stable_bytes.get_or_insert(live), live);
            }
            (previous, current) = (current, copy);
        }
        for owner in [previous, current] {
            let immediate = vm.execute_function_with_args(id, &[owner, tiny]).unwrap();
            assert_eq!(immediate.to_bits(), tiny.to_bits());
        }
        assert_eq!((vm.state.heap.object_count(), vm.state.heap.allocated()), baseline);
        assert!(vm.state.cbgr_bridge_extents.is_empty());
    }
}

#[test]
fn direct_concat_preserves_bytes_and_owns_its_result() {
    for (left, right) in [
        ("", ""),
        ("é", "🚀"),
        ("é!", "🚀"),
        ("a\0", "b\0"),
        ("a longer line", ""),
        ("", "a longer line"),
        ("prefix 🦀", " suffix"),
    ] {
        let mut vm = vm();
        let mut input = |s: &str| Value::from_small_string(s)
            .unwrap_or_else(|| owned(&mut vm, s.as_bytes(), s.len() + 4));
        let a = input(left);
        let b = input(right);
        let before = vm.state.heap.stats().total_allocs;
        let out = concat_direct(&mut vm.state, a, b).unwrap().unwrap();
        let expected = format!("{left}{right}");
        let small = Value::from_small_string(&expected);
        assert_eq!(out.is_small_string(), small.is_some());
        assert_eq!(vm.state.heap.stats().total_allocs - before, if small.is_some() { 0 } else { 1 });
        for src in [a, b] {
            if !src.is_small_string() {
                TextStorage::checked(&vm.state, src).unwrap().destroy(&mut vm.state).unwrap();
            }
        }
        assert_eq!(CheckedTextBytes::resolve(&vm.state, out).unwrap().as_slice(), expected.as_bytes());
        if !out.is_small_string() {
            let storage = TextStorage::checked(&vm.state, out).unwrap();
            assert_eq!(storage.capacity, 0);
            storage.destroy(&mut vm.state).unwrap();
        }
        assert!(vm.state.cbgr_bridge_extents.is_empty());
        assert_eq!(vm.state.heap.object_count(), 0);
    }
}

#[test]
fn direct_concat_allows_overlapping_reads_and_preserves_formatter_boundaries() {
    let mut vm = vm();
    let text = Value::from_ptr(vm.state.heap.alloc_text(b"repeated").unwrap().as_ptr());
    let result = concat_direct(&mut vm.state, text, text).unwrap().unwrap();
    assert_ne!(result.to_bits(), text.to_bits());
    TextStorage::checked(&vm.state, text).unwrap().destroy(&mut vm.state).unwrap();
    assert_eq!(CheckedTextBytes::resolve(&vm.state, result).unwrap().as_slice(), b"repeatedrepeated");
    let left = owned(&mut vm, &[0xc3], 1);
    let right = owned(&mut vm, &[0xa9], 1);
    let before = vm.state.heap.stats().total_allocs;
    // Concatenating the raw fragments would incorrectly turn two malformed
    // inputs into a single printable character.
    assert!(concat_direct(&mut vm.state, left, right).unwrap().is_none());
    assert!(concat_direct(&mut vm.state, result, Value::from_bool(true)).unwrap().is_none());
    let storage = TextStorage::checked(&vm.state, left).unwrap();
    assert!(super::super::ffi_extended::cbgr_user_invalidate(
        &mut vm.state, storage.data as i64,
    ).is_some());
    assert!(concat_direct(&mut vm.state, result, left).is_err());
    assert!(concat_direct(&mut vm.state, left, result).is_err());
    assert_eq!(vm.state.heap.stats().total_allocs, before);
    for src in [left, right, result] {
        TextStorage::checked(&vm.state, src).unwrap().destroy(&mut vm.state).unwrap();
    }
    assert_eq!(vm.state.heap.object_count(), 0);
}

fn string_vm(op: crate::Instruction) -> (Interpreter, crate::FunctionId) {
    use crate::{FunctionDescriptor, FunctionId, Instruction, Reg, bytecode::encode_instruction};

    let mut module = VbcModule::new("text_fallback".into());
    let mut entry = FunctionDescriptor::new(module.intern_string("entry"));
    entry.id = FunctionId(0);
    entry.register_count = 2;
    encode_instruction(&op, &mut module.bytecode);
    encode_instruction(&Instruction::Ret { value: Reg(0) }, &mut module.bytecode);
    entry.bytecode_length = module.bytecode.len() as u32;
    let id = module.add_function(entry);
    module.header.function_table_count = 1;
    (Interpreter::new(module.into()), id)
}

fn concat_vm() -> (Interpreter, crate::FunctionId) {
    use crate::{Instruction, Reg};
    string_vm(Instruction::Concat { dst: Reg(0), a: Reg(0), b: Reg(1) })
}

#[test]
fn to_string_replaces_its_source_with_an_independent_snapshot() {
    use crate::{Instruction, Reg};

    let (mut vm, id) = string_vm(Instruction::ToString { dst: Reg(0), src: Reg(0) });
    let source = owned(&mut vm, b"original\0text", 32);
    let storage = TextStorage::checked(&vm.state, source).unwrap();
    let first = vm.execute_function_with_args(id, &[source]).unwrap();
    assert_ne!(first.to_bits(), source.to_bits());
    // SAFETY: the original owned allocation is live and writable. The
    // formatted value must not retain any view of these initialized bytes.
    unsafe { storage.data.cast_mut().write(b'O') };
    let second = vm.execute_function_with_args(id, &[source]).unwrap();
    assert_ne!(second.to_bits(), source.to_bits());
    assert_ne!(second.to_bits(), first.to_bits());
    storage.destroy(&mut vm.state).unwrap();
    for (value, bytes) in [(first, b"original\0text"), (second, b"Original\0text")] {
        assert_eq!(CheckedTextBytes::resolve(&vm.state, value).unwrap().as_slice(), bytes);
        TextStorage::checked(&vm.state, value).unwrap().destroy(&mut vm.state).unwrap();
    }

    let invalid = owned(&mut vm, &[0xc3], 1);
    for (value, expected) in [
        (invalid, "<invalid string>"),
        (Value::from_small_string("é").unwrap(), "é"),
        (Value::from_bool(false), "false"),
    ] {
        let out = vm.execute_function_with_args(id, &[value]).unwrap();
        assert_eq!(CheckedTextBytes::resolve(&vm.state, out).unwrap().as_slice(), expected.as_bytes());
        assert_eq!(out.is_small_string(), Value::from_small_string(expected).is_some());
        if !out.is_small_string() {
            TextStorage::checked(&vm.state, out).unwrap().destroy(&mut vm.state).unwrap();
        }
    }
    TextStorage::checked(&vm.state, invalid).unwrap().destroy(&mut vm.state).unwrap();
    assert_eq!(vm.state.heap.object_count(), 0);
}

#[test]
fn char_to_string_preserves_nul_replacement_and_multibyte_encoding() {
    use crate::{Instruction, Reg};

    let (mut vm, id) = string_vm(Instruction::CharToStr { dst: Reg(0), src: Reg(0) });
    for (code, expected) in [(0, "\0"), (0xd800, "�"), (0x1f600, "😀")] {
        let out = vm.execute_function_with_args(id, &[Value::from_i64(code)]).unwrap();
        assert_eq!(CheckedTextBytes::resolve(&vm.state, out).unwrap().as_slice(), expected.as_bytes());
        assert_eq!(out.is_small_string(), Value::from_small_string(expected).is_some());
        if !out.is_small_string() {
            TextStorage::checked(&vm.state, out).unwrap().destroy(&mut vm.state).unwrap();
        }
    }
    assert_eq!(vm.state.heap.object_count(), 0);
}

#[test]
fn display_revalidates_the_borrow_and_backing_before_allocating() {
    use super::super::{cbgr_helpers::encode_cbgr_ref, ffi_extended::cbgr_user_invalidate};

    let mut vm = vm();
    vm.state.config.cbgr_enabled = true;
    let source = owned(&mut vm, b"live text", 32);
    let storage = TextStorage::checked(&vm.state, source).unwrap();
    let slot = vm.state.registers.push_frame(1);
    vm.state.registers.set_absolute(slot, source);
    let borrow = encode_cbgr_ref(slot, vm.state.registers.get_generation(slot));
    let out = display_value(&mut vm.state, borrow).unwrap();
    assert_ne!(out.to_bits(), source.to_bits());
    let before = vm.state.heap.stats().total_allocs;
    vm.state.registers.bump_generation(slot);
    assert!(display_value(&mut vm.state, borrow).is_err());
    let fresh = encode_cbgr_ref(slot, vm.state.registers.get_generation(slot));
    assert!(cbgr_user_invalidate(&mut vm.state, storage.data as i64).is_some());
    assert!(matches!(display_value(&mut vm.state, fresh), Err(InterpreterError::CbgrViolation { .. })));
    assert_eq!(vm.state.heap.stats().total_allocs, before);
    assert_eq!(vm.state.registers.get_absolute(slot).to_bits(), source.to_bits());
    storage.destroy(&mut vm.state).unwrap();
    assert_eq!(CheckedTextBytes::resolve(&vm.state, out).unwrap().as_slice(), b"live text");
    TextStorage::checked(&vm.state, out).unwrap().destroy(&mut vm.state).unwrap();
    assert_eq!(vm.state.heap.object_count(), 0);
}

#[test]
fn erased_text_addition_owns_its_result_and_checks_borrowed_inputs() {
    use super::super::ffi_extended::cbgr_user_invalidate;
    use crate::{Instruction, Reg, instruction::{BinaryGenericOp, BinaryIntOp}};

    let (dst, a, b) = (Reg(0), Reg(0), Reg(1));
    for op in [
        Instruction::BinaryI { op: BinaryIntOp::Add, dst, a, b },
        Instruction::BinaryG { op: BinaryGenericOp::Add, dst, a, b, protocol_id: 0 },
    ] {
        let (mut vm, id) = string_vm(op);
        let prefix = Value::from_small_string("docs/").unwrap();
        let part = owned(&mut vm, b"long\0part", 16);
        let out = vm.execute_function_with_args(id, &[prefix, part]).unwrap();
        TextStorage::checked(&vm.state, part).unwrap().destroy(&mut vm.state).unwrap();
        assert_eq!(CheckedTextBytes::resolve(&vm.state, out).unwrap().as_slice(), b"docs/long\0part");
        TextStorage::checked(&vm.state, out).unwrap().destroy(&mut vm.state).unwrap();

        let mixed = vm.execute_function_with_args(id, &[prefix, Value::from_i64(2)]).unwrap();
        assert_eq!(mixed.as_small_string().as_bytes(), b"docs/2");
        let blocked = owned(&mut vm, b"blocked", 7);
        let storage = TextStorage::checked(&vm.state, blocked).unwrap();
        assert!(cbgr_user_invalidate(&mut vm.state, storage.data as i64).is_some());
        let before = vm.state.heap.stats().total_allocs;
        let err = vm.execute_function_with_args(id, &[prefix, blocked]).unwrap_err();
        assert!(matches!(err, InterpreterError::CbgrViolation { .. }));
        assert_eq!(vm.state.get_reg(dst).to_bits(), prefix.to_bits());
        assert_eq!(vm.state.heap.stats().total_allocs, before);
        storage.destroy(&mut vm.state).unwrap();
    }
}

#[test]
fn concat_wire_formats_fallback_operands_independently_before_overwriting_input() {
    let (mut vm, id) = concat_vm();
    let a = owned(&mut vm, &[0xc3], 1);
    let b = owned(&mut vm, &[0xa9], 1);
    let flag = Value::from_bool(true);
    for (args, expected) in [
        ([a, b], "<invalid string><invalid string>"),
        ([flag, b], "true<invalid string>"),
        ([flag, Value::from_small_string("é").unwrap()], "trueé"),
        ([Value::from_i64(-7), flag], "-7true"),
    ] {
        let out = vm.execute_function_with_args(id, &args).unwrap();
        assert_eq!(CheckedTextBytes::resolve(&vm.state, out).unwrap().as_slice(), expected.as_bytes());
        assert_eq!(out.is_small_string(), Value::from_small_string(expected).is_some());
        if !out.is_small_string() {
            TextStorage::checked(&vm.state, out).unwrap().destroy(&mut vm.state).unwrap();
        }
    }
    for src in [a, b] {
        TextStorage::checked(&vm.state, src).unwrap().destroy(&mut vm.state).unwrap();
    }
    assert_eq!(vm.state.heap.object_count(), 0);
}

#[test]
fn concat_wire_checks_direct_text_even_when_the_other_operand_needs_display() {
    use crate::Reg;
    use super::super::ffi_extended::cbgr_user_invalidate;

    for peer in [Value::from_bool(true), Value::from_small_string("suffix").unwrap()] {
        for reverse in [false, true] {
            for revoke_buffer in [false, true] {
                let (mut vm, id) = concat_vm();
                // Even the empty descriptor can own a one-byte allocation.
                let bytes = if revoke_buffer { b"".as_slice() } else { b"blocked" };
                let source = owned(&mut vm, bytes, bytes.len());
                let storage = TextStorage::checked(&vm.state, source).unwrap();
                let saved = storage.object.header().capabilities;
                if revoke_buffer {
                    assert!(cbgr_user_invalidate(&mut vm.state, storage.data as i64).is_some());
                } else {
                    // SAFETY: temporarily restrict this fixture's own live descriptor.
                    unsafe { (*storage.object.as_ptr()).capabilities = Capabilities::WRITE };
                }
                let args = if reverse { [peer, source] } else { [source, peer] };
                let before = vm.state.heap.stats().total_allocs;
                let error = vm.execute_function_with_args(id, &args).unwrap_err();
                if revoke_buffer {
                    assert!(matches!(error, InterpreterError::CbgrViolation { .. }));
                } else {
                    assert!(matches!(error, InterpreterError::CapabilityDenied { .. }));
                    // SAFETY: restore the rights on the same retained descriptor.
                    unsafe { (*storage.object.as_ptr()).capabilities = saved };
                }
                assert_eq!(vm.state.get_reg(Reg(0)).to_bits(), args[0].to_bits());
                assert_eq!(vm.state.get_reg(Reg(1)).to_bits(), args[1].to_bits());
                assert_eq!(vm.state.heap.stats().total_allocs, before);
                storage.destroy(&mut vm.state).unwrap();
            }
        }
    }
}

#[test]
fn concat_wire_preserves_interior_slot_display_and_empty_text_encodings() {
    let (mut vm, id) = concat_vm();
    let text = owned(&mut vm, b"x\0y", 8);
    let empty = Value::from_ptr(vm.state.heap.alloc_text(b"").unwrap().as_ptr());
    let zero = Value::from_i64(0);
    let absent = adopt_owned(&mut vm.state, zero, zero, zero).unwrap();
    let owner = vm.state.heap.alloc_array(TypeId::TUPLE, 1).unwrap();
    let slot = owner.data_ptr().cast::<Value>();
    // SAFETY: initialize the single Value slot in the live tuple allocation.
    unsafe { slot.write(text) };
    vm.state.cbgr_mutable_ptrs.insert(slot.addr());
    let reference = Value::from_ptr(slot);
    assert!(concat_direct(&mut vm.state, reference, empty).unwrap().is_none());
    for args in [[text, empty], [absent, text], [reference, absent], [empty, reference]] {
        let out = vm.execute_function_with_args(id, &args).unwrap();
        assert!(!out.is_small_string());
        assert_ne!(out.to_bits(), text.to_bits());
        assert_eq!(CheckedTextBytes::resolve(&vm.state, out).unwrap().as_slice(), b"x\0y");
        TextStorage::checked(&vm.state, out).unwrap().destroy(&mut vm.state).unwrap();
    }
    vm.state.cbgr_mutable_ptrs.remove(&slot.addr());
    // SAFETY: the tuple owns only the slot, its borrowed Text stays live.
    unsafe { vm.state.heap.free(owner) };
    for source in [text, absent, empty] {
        TextStorage::checked(&vm.state, source).unwrap().destroy(&mut vm.state).unwrap();
    }
    assert_eq!(vm.state.heap.object_count(), 0);
}

#[test]
fn reserved_append_never_materializes_the_source_or_replaces_the_owner() {
    let mut vm = vm();
    for text in ["", "\n", "é", "abc", "🚀", "abcde", "ééé", "ééé!", "a\0b\0"] {
        let capacity = 1 + text.len();
        let destination = owned(&mut vm, b">", capacity);
        let source = Value::from_small_string(text).unwrap_or_else(|| {
            let object = vm.state.heap.alloc_text(text.as_bytes()).unwrap();
            Value::from_ptr(object.as_ptr())
        });
        let initial = TextStorage::checked(&vm.state, destination).unwrap().data;
        let allocations = vm.state.heap.stats().total_allocs;
        let frees = vm.state.heap.stats().total_frees;
        append_reserved(&vm.state, destination, source).unwrap();
        assert_eq!(vm.state.heap.stats().total_allocs, allocations);
        assert_eq!(vm.state.heap.stats().total_frees, frees);
        assert_eq!(vm.state.cbgr_bridge_extents.len(), 1);
        assert_storage(&vm, destination, format!(">{text}").as_bytes(), capacity);
        let live = TextStorage::checked(&vm.state, destination).unwrap();
        assert_eq!(live.data, initial);
        live.destroy(&mut vm.state).unwrap();
        if !source.is_small_string() {
            let live = TextStorage::checked(&vm.state, source).unwrap();
            // SAFETY: checked confirms the source's initialized byte prefix.
            assert_eq!(unsafe { std::slice::from_raw_parts(live.data, live.len) }, text.as_bytes());
            live.destroy(&mut vm.state).unwrap();
        }
        assert!(vm.state.cbgr_bridge_extents.is_empty());
        assert_eq!(vm.state.heap.object_count(), 0);
    }
}

#[test]
fn reserved_append_checks_the_whole_storage_and_never_writes_on_refusal() {
    let mut vm = vm();
    let destination = owned(&mut vm, b"seed", 12);
    let short = Value::from_small_string("x").unwrap();
    let empty = Value::from_small_string("").unwrap();
    append_reserved(&vm.state, empty, empty).unwrap();
    let source = owned(&mut vm, b"", 9);
    append_reserved(&vm.state, source, source).unwrap();
    assert_storage(&vm, source, b"", 9);
    let too_long = owned(&mut vm, b"123456789", 9);
    let literal = Value::from_ptr(vm.state.heap.alloc_text(b"borrowed").unwrap().as_ptr());
    for (out, input) in [(destination, destination), (destination, too_long), (literal, short),
                         (short, short), (destination, Value::from_i64(7)), (Value::nil(), empty)] {
        assert!(append_reserved(&vm.state, out, input).is_err());
    }
    let storage = TextStorage::checked(&vm.state, destination).unwrap();
    let view = vm.state.heap.alloc(TypeId::TEXT, heap::TEXT_RECORD_SIZE).unwrap();
    // SAFETY: a complete borrowed descriptor pointing into the destination's
    // spare bytes, disjoint from the actual write but inside its reservation.
    let fields = view.data_ptr().cast::<Value>();
    unsafe {
        fields.write(Value::from_ptr(storage.data.add(10).cast_mut()));
        fields.add(1).write(Value::from_i64(2));
        fields.add(2).write(Value::from_i64(0));
        (*view.as_ptr()).flags.insert(heap::ObjectFlags::TEXT_BORROWED);
    }
    let view = Value::from_ptr(view.as_ptr());
    let error = append_reserved(&vm.state, destination, view).unwrap_err();
    assert!(matches!(error, InterpreterError::InvalidOperand { message } if message.contains("disjoint")));
    // SAFETY: only the length of the live descriptor is forged. The source
    // would exceed the backing by one byte and must fail before any read.
    unsafe { fields.add(1).write(Value::from_i64(4)) };
    assert!(append_reserved(&vm.state, destination, view).is_err());
    assert_storage(&vm, destination, b"seed", 12);
    assert_storage(&vm, too_long, b"123456789", 9);
    for owner in [destination, source, too_long] {
        TextStorage::checked(&vm.state, owner).unwrap().destroy(&mut vm.state).unwrap();
    }
}

#[test]
fn reserved_append_validates_both_borrows_before_publishing_any_byte() {
    use super::super::cbgr_helpers::{encode_cbgr_ref, encode_cbgr_ref_mut};
    let mut vm = vm();
    vm.state.config.cbgr_enabled = true;
    let destination = owned(&mut vm, b"seed", 12);
    let source = owned(&mut vm, b"!", 1);
    let slot = vm.state.registers.push_frame(2);
    vm.state.registers.set_absolute(slot, destination);
    vm.state.registers.set_absolute(slot + 1, source);
    let readonly = encode_cbgr_ref(slot, vm.state.registers.get_generation(slot));
    let writable = encode_cbgr_ref_mut(slot, vm.state.registers.get_generation(slot));
    let old = encode_cbgr_ref(slot + 1, vm.state.registers.get_generation(slot + 1));
    vm.state.registers.bump_generation(slot + 1);
    let projection_owner = vm.state.heap.alloc_array(TypeId::TUPLE, 1).unwrap();
    // SAFETY: the fixture initializes one Value in its fresh tuple.
    unsafe { projection_owner.data_ptr().cast::<Value>().write(source) };
    let projection = vm.state.heap.project_object_field(
        projection_owner.as_ptr() as usize, 0, Capabilities::READ_ONLY,
    ).unwrap();
    // SAFETY: retire the container, retaining its old projection only for rejection.
    unsafe { vm.state.heap.free(projection_owner) };
    assert!(matches!(append_reserved(&vm.state, readonly, source), Err(InterpreterError::CapabilityDenied { .. })));
    for stale in [old, projection] {
        assert!(append_reserved(&vm.state, writable, stale).is_err());
    }
    let original = TextStorage::checked(&vm.state, source).unwrap();
    let rights = original.object.header().capabilities;
    // SAFETY: the fixture temporarily restricts its own live descriptor.
    unsafe { (*original.object.as_ptr()).capabilities = Capabilities::WRITE };
    assert!(matches!(append_reserved(&vm.state, writable, source), Err(InterpreterError::CapabilityDenied { .. })));
    // SAFETY: restore the descriptor before testing the backing separately.
    unsafe { (*original.object.as_ptr()).capabilities = rights };
    assert!(super::super::ffi_extended::cbgr_user_invalidate(&mut vm.state, original.data as i64).is_some());
    assert!(append_reserved(&vm.state, writable, source).is_err());
    assert_storage(&vm, destination, b"seed", 12);
    original.destroy(&mut vm.state).unwrap();
    TextStorage::checked(&vm.state, destination).unwrap().destroy(&mut vm.state).unwrap();
}

#[test]
fn trim_bytes_borrows_exact_ranges_until_the_owner_is_required() {
    use super::super::byte_ops::BorrowedBytes;

    let cases: &[(&[u8], i64, usize, &[u8])] = &[
        (b"", 0, 0, b""),
        (b"\t \r\n", 0, 4, b""),
        (b"\t\x0c\x0bX\x0b ", 0, 2, b"\x0bX"),
        (b"\t\x0c\x0bX\x0b ", 1, 2, b"\x0bX\x0b "),
        (b"\t\x0c\x0bX\x0b ", 2, 0, b"\t\x0c\x0bX"),
        (" \u{3000}é\u{2007}".as_bytes(), 0, 1, "\u{3000}é".as_bytes()),
        (b" a\0 \t", 0, 1, b"a\0"),
        (b" \xc3 ", 0, 1, b"\xc3"),
        (b" \x80\x80\xc2\x85", 0, 1, b"\x80\x80"),
        (b" 123456 ", 0, 1, b"123456"),
        (b" 1234567 ", 0, 1, b"1234567"),
        (b"untouched", 0, 0, b"untouched"),
    ];
    for &(bytes, mode, start, expected) in cases {
        let mut vm = vm();
        let source = owned(&mut vm, bytes, bytes.len() + 1);
        let mode = Value::from_i64(mode);
        let before = vm.state.heap.stats().total_allocs;
        {
            let input = BorrowedBytes::from_text(&vm.state, source).unwrap();
            let span = trim_bytes(input.bytes(), mode).unwrap();
            assert_eq!(span, expected);
            assert_eq!(span.as_ptr(), input.bytes()[start..].as_ptr());
            assert_eq!(vm.state.heap.stats().total_allocs, before);
        }
        let out = trim_checked(&mut vm.state, source, mode).unwrap();
        let small = std::str::from_utf8(expected).ok().and_then(Value::from_small_string);
        assert_eq!(out.is_small_string(), small.is_some());
        assert_eq!(vm.state.heap.stats().total_allocs - before, if small.is_some() { 0 } else { 1 });
        assert_ne!(out.to_bits(), source.to_bits());
        TextStorage::checked(&vm.state, source).unwrap().destroy(&mut vm.state).unwrap();
        assert_eq!(CheckedTextBytes::resolve(&vm.state, out).unwrap().as_slice(), expected);
        if !out.is_small_string() {
            TextStorage::checked(&vm.state, out).unwrap().destroy(&mut vm.state).unwrap();
        }
        assert_eq!(vm.state.heap.object_count(), 0);
    }
}

#[test]
fn trim_validates_storage_before_mode_and_never_materializes_an_error() {
    use super::super::{byte_ops::BorrowedBytes, ffi_extended::cbgr_user_invalidate};

    let mut vm = vm();
    let source = owned(&mut vm, b"blocked", 12);
    let before = vm.state.heap.stats().total_allocs;
    for mode in [Value::unit(), Value::from_i64(-1), Value::from_i64(3)] {
        assert!(matches!(trim_checked(&mut vm.state, source, mode),
            Err(InterpreterError::InvalidOperand { .. })));
    }
    let storage = TextStorage::checked(&vm.state, source).unwrap();
    assert!(cbgr_user_invalidate(&mut vm.state, storage.data as i64).is_some());
    assert!(BorrowedBytes::from_text(&vm.state, source).is_none());
    assert!(matches!(trim_checked(&mut vm.state, source, Value::unit()),
        Err(InterpreterError::CbgrViolation { .. })));
    assert_eq!(vm.state.heap.stats().total_allocs, before);
    storage.destroy(&mut vm.state).unwrap();
}

#[test]
fn trim_drop_after_gete_cannot_consume_the_list_element() {
    use crate::{
        FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeRef,
        bytecode::encode_instruction, instruction::TextSubOpcode,
    };

    let mut module = VbcModule::new("borrowed_trim".into());
    let mut entry = FunctionDescriptor::new(module.intern_string("read"));
    entry.id = FunctionId(0);
    entry.register_count = 5;
    for op in [
        I::GetE { dst: Reg(2), arr: Reg(0), idx: Reg(1) },
        I::TextExtended { sub_op: TextSubOpcode::Trim as u8, operands: vec![3, 2, 1] },
        I::Mov { dst: Reg(4), src: Reg(3) },
        I::DropTyped { src: Reg(4), type_ref: TypeRef::Concrete(TypeId::TEXT) },
        I::RetV,
    ] {
        encode_instruction(&op, &mut module.bytecode);
    }
    entry.bytecode_length = module.bytecode.len() as u32;
    let id = module.add_function(entry);
    module.header.function_table_count = 1;
    let mut vm = Interpreter::new(module.into());
    let source = vm.alloc_string("untouched/another").unwrap();
    let sep = Value::from_small_string("/").unwrap();
    let list = split_checked(&mut vm.state, source, sep).unwrap();
    let first = vm.state.list_elements(list).unwrap()[0];
    let before = vm.state.heap.object_count();
    for _ in 0..2 {
        vm.execute_function_with_args(id, &[list, Value::from_i64(0)]).unwrap();
        let again = vm.state.list_elements(list).unwrap()[0];
        assert_eq!(again.to_bits(), first.to_bits());
        assert_eq!(CheckedTextBytes::resolve(&vm.state, again).unwrap().as_slice(), b"untouched");
        assert_eq!(vm.state.heap.object_count(), before);
    }
    // At a refused Drop the frame and both copies of the independent
    // temporary are visible. Neither may refer to the list's element.
    vm.state.config.typed_copy_limits.max_work = 0;
    let err = vm.execute_function_with_args(id, &[list, Value::from_i64(0)]).unwrap_err();
    assert!(matches!(err, InterpreterError::InvalidOperand { message }
        if message.contains("typed destruction")));
    let temp = vm.state.get_reg(Reg(4));
    assert_eq!(vm.state.get_reg(Reg(3)).to_bits(), temp.to_bits());
    assert_ne!(temp.to_bits(), first.to_bits());
    assert_eq!(CheckedTextBytes::resolve(&vm.state, temp).unwrap().as_slice(), b"untouched");
    assert_eq!(vm.state.heap.object_count(), before + 1);
    assert_eq!(vm.state.list_elements(list).unwrap()[0].to_bits(), first.to_bits());
}

fn generic_comparison_vm(eq: bool) -> (Interpreter, crate::FunctionId) {
    use crate::{Instruction, Reg};
    string_vm(Instruction::CmpG {
        eq,
        dst: Reg(0),
        a: Reg(0),
        b: Reg(1),
        protocol_id: 0,
    })
}

#[test]
fn structural_equality_borrows_split_and_trim_results_across_calls() {
    let (mut vm, id) = generic_comparison_vm(true);
    let input = vm
        .alloc_string("one/two/   longer name /longer name/a\0b")
        .unwrap();
    let sep = Value::from_small_string("/").unwrap();
    let list = split_checked(&mut vm.state, input, sep).unwrap();
    let fields = vm.state.list_elements(list).unwrap();
    let [one, two, padded, long, nul] = fields.as_slice() else {
        panic!()
    };
    let (one, two, padded, long, nul) = (*one, *two, *padded, *long, *nul);
    let trimmed = trim_checked(&mut vm.state, padded, Value::from_i64(0)).unwrap();
    let short = owned(&mut vm, b"one", 12);
    let other = owned(&mut vm, b"a\0b", 3);
    assert_ne!(trimmed.to_bits(), long.to_bits());
    let before = vm.state.heap.stats().total_allocs;
    for (a, b, want) in [
        (one, two, false),
        (short, one, true),
        (trimmed, long, true),
        (padded, long, false),
        (nul, other, true),
        (nul, Value::from_small_string("a").unwrap(), false),
    ] {
        for [left, right] in [[a, b], [b, a]] {
            // The direct result distinguishes a borrowed comparison from
            // getting the same answer through two host allocations.
            assert_eq!(
                structural_text_eq(&vm.state, left, right).unwrap(),
                Some(want)
            );
            let result = vm.execute_function_with_args(id, &[left, right]).unwrap();
            assert!(result.is_bool());
            assert_eq!(result.as_bool(), want);
        }
    }
    assert_eq!(vm.state.heap.stats().total_allocs, before);
    TextStorage::checked(&vm.state, trimmed)
        .unwrap()
        .destroy(&mut vm.state)
        .unwrap();
    let field = vm.state.list_elements(list).unwrap()[3];
    assert_eq!(field.to_bits(), long.to_bits());
    assert_eq!(
        CheckedTextBytes::resolve(&vm.state, field)
            .unwrap()
            .as_slice(),
        b"longer name"
    );
}

#[test]
fn structural_equality_preserves_non_text_and_malformed_rendering() {
    let (mut vm, id) = generic_comparison_vm(true);
    let malformed = owned(&mut vm, b"\xff", 1);
    let another = owned(&mut vm, b"\xff", 1);
    let replacement = Value::from_small_string("\u{fffd}").unwrap();
    let view = Value::from_ptr(vm.state.heap.alloc_byte_literal(b"\xff").unwrap().as_ptr());
    let name = Value::from_small_string("entry").unwrap();
    let table_id = Value::from_i64(i64::from(vm.state.module.get_function(id).unwrap().name.0));
    for (left, right, want) in [
        (malformed, another, false),
        (malformed, replacement, false),
        (view, replacement, true),
        (name, table_id, true),
    ] {
        assert_eq!(structural_text_eq(&vm.state, left, right).unwrap(), None);
        let result = vm.execute_function_with_args(id, &[left, right]).unwrap();
        assert!(result.is_bool());
        assert_eq!(result.as_bool(), want);
    }
}

#[test]
fn generic_order_borrows_utf8_split_and_trim_fields_and_keeps_rendered_order() {
    let (mut vm, id) = generic_comparison_vm(false);
    let input = vm.alloc_string("a/aa/猫猫/  longer name  /longer name/a\0b/").unwrap();
    let sep = Value::from_small_string("/").unwrap();
    let list = split_checked(&mut vm.state, input, sep).unwrap();
    let fields = vm.state.list_elements(list).unwrap();
    let [a, aa, cats, padded, long, nul, empty] = fields.as_slice() else {
        panic!()
    };
    let (a, aa, cats, padded, long, nul, empty) = (*a, *aa, *cats, *padded, *long, *nul, *empty);
    let trimmed = trim_checked(&mut vm.state, padded, Value::from_i64(0)).unwrap();
    let on_heap = owned(&mut vm, "猫猫".as_bytes(), 8);
    let before = vm.state.heap.stats().total_allocs;
    for (left, right, sign) in [
        (empty, a, -1_i64),
        (a, aa, -1),
        (a, nul, -1),
        (aa, nul, 1),
        (cats, on_heap, 0),
        (cats, long, 1),
        (long, trimmed, 0),
        (padded, long, -1),
    ] {
        for (l, r, expected) in [(left, right, sign), (right, left, -sign)] {
            assert_eq!(
                with_direct_utf8(&vm.state, l, r, str::cmp).unwrap(),
                Some(expected.cmp(&0))
            );
            let result = vm.execute_function_with_args(id, &[l, r]).unwrap();
            assert_eq!(result.try_as_i64(), Some(expected));
        }
    }
    assert_eq!(vm.state.heap.stats().total_allocs, before);
    assert_eq!(vm.state.list_elements(list).unwrap()[4].to_bits(), long.to_bits());

    // Generic order uses replacement characters for malformed UTF-8.
    // Byte-exact comparison would order 0xff after the replacement.
    let malformed = owned(&mut vm, b"\xff", 1);
    let view = Value::from_ptr(vm.state.heap.alloc_byte_literal(b"\xff").unwrap().as_ptr());
    let replacement = Value::from_small_string("\u{fffd}").unwrap();
    for left in [malformed, view] {
        assert_eq!(with_direct_utf8(&vm.state, left, replacement, str::cmp).unwrap(), None);
        let result = vm.execute_function_with_args(id, &[left, replacement]).unwrap();
        assert_eq!(result.try_as_i64(), Some(0));
    }
}

#[test]
fn direct_text_requires_exact_header_and_complete_physical_record() {
    let mut vm = vm();
    let value = owned(&mut vm, b"value", 10);
    let storage = TextStorage::checked(&vm.state, value).unwrap();
    let payload = Value::from_ptr(storage.object.data_ptr());
    assert!(CheckedTextBytes::direct(&vm.state, payload).unwrap().is_none());
    assert!(TextStorage::checked(&vm.state, payload).is_err());

    // Model a physically short extent without corrupting the allocator header.
    let mut record = RecordAllocation::lookup(&vm.state, value.as_ptr::<u8>()).unwrap();
    assert_eq!(record.payload_size, storage.object.header().size as usize);
    record.payload_size -= 1;
    assert!(matches!(
        TextStorage::from_record(record),
        Err(InterpreterError::InvalidOperand { message })
            if message.contains("complete declared record")
    ));
    storage.destroy(&mut vm.state).unwrap();
}

#[test]
fn direct_text_reclassifies_live_headers_before_each_pair() {
    let mut vm = vm();
    let value = owned(&mut vm, b"value", 10);
    let peer = Value::from_small_string("value").unwrap();
    let storage = TextStorage::checked(&vm.state, value).unwrap();
    let header = storage.object.as_ptr();
    let saved = *storage.object.header();
    for (left, right) in [(value, peer), (peer, value)] {
        let compare = || structural_text_eq(&vm.state, left, right);
        assert_eq!(compare().unwrap(), Some(true));
        // SAFETY: this fixture owns the descriptor. Change only its classification
        // and read rights between calls and restore it before destruction.
        unsafe { (*header).generation = 0 };
        assert_eq!(compare().unwrap(), None);
        // SAFETY: same live record, presenting a legacy descriptor without a receipt.
        unsafe {
            (*header).generation = saved.generation;
            (*header).flags.remove(heap::ObjectFlags::TEXT_STORAGE);
        }
        assert_eq!(compare().unwrap(), None);
        // SAFETY: revoke READ for this fixture's legacy descriptor.
        unsafe { (*header).capabilities = Capabilities::WRITE };
        assert!(matches!(compare(), Err(InterpreterError::CapabilityDenied { .. })));
        // SAFETY: no allocation or retirement occurred during the comparisons.
        unsafe { *header = saved };
    }
    storage.destroy(&mut vm.state).unwrap();
}

#[test]
fn structural_equality_rechecks_both_read_grants_after_success() {
    recheck_comparison_grants(true);
}

#[test]
fn generic_order_rechecks_both_read_grants_after_success() {
    recheck_comparison_grants(false);
}

fn recheck_comparison_grants(eq: bool) {
    use crate::Reg;
    for reverse in [false, true] {
        for buffer in [false, true] {
            let (mut vm, id) = generic_comparison_vm(eq);
            let subject = owned(&mut vm, b"value", 10);
            let peer = Value::from_small_string("value").unwrap();
            let args = if reverse {
                [peer, subject]
            } else {
                [subject, peer]
            };
            let result = vm.execute_function_with_args(id, &args).unwrap();
            if eq {
                assert!(result.as_bool());
            } else {
                assert_eq!(result.try_as_i64(), Some(0));
            }
            let storage = TextStorage::checked(&vm.state, subject).unwrap();
            let caps = storage.object.header().capabilities;
            if buffer {
                assert!(
                    super::super::ffi_extended::cbgr_user_invalidate(
                        &mut vm.state,
                        storage.data as i64
                    )
                    .is_some()
                );
            } else {
                // SAFETY: this fixture owns the live descriptor until cleanup.
                unsafe { (*storage.object.as_ptr()).capabilities = Capabilities::WRITE };
            }
            let error = vm.execute_function_with_args(id, &args).unwrap_err();
            if buffer {
                assert!(matches!(error, InterpreterError::CbgrViolation { .. }));
            } else {
                assert!(matches!(error, InterpreterError::CapabilityDenied { .. }));
                // SAFETY: restore the same live descriptor's original rights.
                unsafe { (*storage.object.as_ptr()).capabilities = caps };
            }
            assert_eq!(vm.state.get_reg(Reg(0)).to_bits(), args[0].to_bits());
            assert_eq!(vm.state.get_reg(Reg(1)).to_bits(), args[1].to_bits());
            storage.destroy(&mut vm.state).unwrap();
        }
    }
}

fn unbound_text_vm(method: &str, arity: u8) -> (Interpreter, crate::FunctionId) {
    use crate::{
        FunctionDescriptor, FunctionId, Instruction as I, Reg, bytecode::encode_instruction,
        instruction::RegRange,
    };

    let mut module = VbcModule::new("unbound_text".into());
    let mut entry = FunctionDescriptor::new(module.intern_string("entry"));
    entry.id = FunctionId(0);
    entry.register_count = 4;
    for op in [
        I::Ref { dst: Reg(2), src: Reg(1) },
        I::CallM {
            dst: Reg(3),
            receiver: Reg(0),
            method_id: module.intern_string(method).0,
            args: RegRange::new(Reg(2), arity),
        },
        I::Ret { value: Reg(3) },
    ] {
        encode_instruction(&op, &mut module.bytecode);
    }
    entry.bytecode_length = module.bytecode.len() as u32;
    let id = module.add_function(entry);
    module.header.function_table_count = 1;
    (Interpreter::new(module.into()), id)
}

#[test]
fn split_and_trim_preserve_inline_utf8_and_own_every_nul_bearing_field() {
    use crate::{TypeRef, value::nanbox::NAN_SMALL_STRING_HEADER};

    let (mut vm, id) = unbound_text_vm("split", 1);
    let list = TypeRef::Instantiated {
        base: TypeId::LIST,
        args: vec![TypeRef::Concrete(TypeId::TEXT)],
    };
    let drop_list = crate::drop_plan::build(&vm.state.module, &list).unwrap();
    let baseline = vm.state.heap.object_count();
    let samples = [
        "", "a", "ab", "abc", "abcd", "abcde", "abcdef", "é", "界", "😀", "a😀",
        "β😀", "abcdefg", " \tβ😀\u{00a0}", " \0 ", "a\0b", "\0b", "a\0", "",
    ];
    let check = |vm: &Interpreter, word: Value, expected: &str| {
        let raw = expected.as_bytes();
        let inline = raw.len() <= 6 && !raw.contains(&0);
        assert_eq!(word.is_small_string(), inline);
        if inline {
            let mut bytes = [0; 8];
            bytes[..raw.len()].copy_from_slice(raw);
            assert_eq!(word.to_bits(), NAN_SMALL_STRING_HEADER | u64::from_le_bytes(bytes));
        }
        assert_eq!(CheckedTextBytes::resolve(&vm.state, word).unwrap().as_slice(), raw);
    };
    for sep in ["/", "↔"] {
        let input = samples.join(sep);
        let source = owned(&mut vm, input.as_bytes(), input.len());
        let delimiter = Value::from_small_string(sep).unwrap();
        let result = vm.execute_function_with_args(id, &[source, delimiter]).unwrap();
        TextStorage::checked(&vm.state, source).unwrap().destroy(&mut vm.state).unwrap();
        let fields = vm.state.list_elements(result).unwrap();
        assert_eq!(fields.len(), samples.len());
        let mut trimmed = samples.map(|_| Value::unit());
        for ((&src, slot), expected) in fields.iter().zip(&mut trimmed).zip(samples) {
            check(&vm, src, expected);
            *slot = trim_checked(&mut vm.state, src, Value::from_i64(0)).unwrap();
            if !slot.is_small_string() {
                assert_ne!(src.to_bits(), slot.to_bits());
            }
        }
        super::super::cbgr::execute_typed_drop(&mut vm.state, result, &drop_list).unwrap();
        for (word, expected) in trimmed.into_iter().zip(samples) {
            check(&vm, word, expected.trim());
            if !word.is_small_string() {
                TextStorage::checked(&vm.state, word).unwrap().destroy(&mut vm.state).unwrap();
            }
        }
        assert_eq!(vm.state.heap.object_count(), baseline);
        assert!(vm.state.cbgr_bridge_extents.is_empty());
    }
}

#[test]
fn unbound_split_has_independent_fields_and_preserves_the_checked_byte_domain() {
    use crate::TypeRef;

    let (mut vm, id) = unbound_text_vm("split", 1);
    let list = TypeRef::Instantiated {
        base: TypeId::LIST,
        args: vec![TypeRef::Concrete(TypeId::TEXT)],
    };
    let plan = crate::drop_plan::build(&vm.state.module, &list).unwrap();
    let baseline = vm.state.heap.object_count();
    const INPUT: &[u8] = b" extended /a\0\xfe//";
    for sep in ["", "/", "", "/"] {
        let source = owned(&mut vm, INPUT, INPUT.len());
        let delimiter = Value::from_small_string(sep).unwrap();
        let result = vm.execute_function_with_args(id, &[source, delimiter]).unwrap();
        // Discard the input before reading any of the returned pieces.
        TextStorage::checked(&vm.state, source).unwrap().destroy(&mut vm.state).unwrap();
        let fields = vm.state.list_elements(result).unwrap();
        let expected: &[&[u8]] = if sep.is_empty() {
            &[INPUT]
        } else {
            &[b" extended ", b"a\0\xfe", b"", b""]
        };
        assert_eq!(fields.len(), expected.len());
        for (&field, &want) in fields.iter().zip(expected) {
            assert_eq!(CheckedTextBytes::resolve(&vm.state, field).unwrap().as_slice(), want);
        }
        super::super::cbgr::execute_typed_drop(&mut vm.state, result, &plan).unwrap();
        assert_eq!(vm.state.heap.object_count(), baseline);
        assert!(vm.state.cbgr_bridge_extents.is_empty());
    }
}

fn assert_unbound_text_rejects_revoked_inputs(method: &str) {
    use super::super::ffi_extended::cbgr_user_invalidate;

    for revoked_receiver in [false, true] {
        let (mut vm, id) = unbound_text_vm(method, 1);
        vm.state.config.cbgr_enabled = true;
        let invalid = owned(&mut vm, b"revoked", 16);
        let storage = TextStorage::checked(&vm.state, invalid).unwrap();
        assert!(cbgr_user_invalidate(&mut vm.state, storage.data as i64).is_some());
        let live = Value::from_small_string("/").unwrap();
        let args = if revoked_receiver { [invalid, live] } else { [live, invalid] };
        let before = vm.state.heap.stats().total_allocs;
        let error = vm.execute_function_with_args(id, &args).unwrap_err();
        assert!(matches!(error, InterpreterError::CbgrViolation { .. }), "{error}");
        assert_eq!(vm.state.heap.stats().total_allocs, before);
        storage.destroy(&mut vm.state).unwrap();
    }
}

#[test]
fn unbound_split_rejects_revoked_inputs_before_allocating_any_output() {
    assert_unbound_text_rejects_revoked_inputs("split");
}

#[test]
fn unbound_split_cannot_read_a_separator_outside_its_argument_range() {
    let (mut vm, id) = unbound_text_vm("split", 0);
    let source = Value::from_small_string("a/b").unwrap();
    let adjacent = Value::from_small_string("/").unwrap();
    assert!(vm.execute_function_with_args(id, &[source, adjacent]).is_err());
}

#[test]
fn unbound_search_retains_the_maybe_layout_and_byte_offsets() {
    use verum_common::well_known_types::{maybe_none_tag, maybe_success_tag};

    for method in ["find", "rfind", "contains"] {
        let (mut vm, id) = unbound_text_vm(method, 1);
        let input = vm.alloc_string("猫🙂xy\0xyz").unwrap();
        for (pattern, first, last) in [
            ("xy", Some(7), Some(10)),
            ("\0xyz", Some(9), Some(9)),
            ("犬", None, None),
            ("", Some(0), Some(13)),
            ("🙂xy\0xyz", Some(3), Some(3)),
        ] {
            let offset = if method == "rfind" { last } else { first };
            let needle = vm.alloc_string(pattern).unwrap();
            // A miss must count as an answered search even when no
            // Maybe payload will be allocated.
            assert_eq!(
                with_direct_utf8(&vm.state, input, needle, |s, n| {
                    if method == "rfind" { s.rfind(n) } else { s.find(n) }
                }).unwrap(),
                Some(offset),
            );
            let before = vm.state.heap.stats().total_allocs;
            let value = vm.execute_function_with_args(id, &[input, needle]).unwrap();
            if method == "contains" {
                assert_eq!(value.try_as_bool(), Some(offset.is_some()));
                assert_eq!(vm.state.heap.stats().total_allocs, before);
                continue;
            }
            assert_eq!(vm.state.heap.stats().total_allocs, before + 1);
            let ptr = value.as_ptr::<u8>();
            let variant = vm.state.heap.get_object(ptr.wrapping_add(heap::OBJECT_HEADER_SIZE)).unwrap();
            assert_eq!(variant.type_id(), TypeId::MAYBE);
            assert!(variant.header().flags.contains(heap::ObjectFlags::VARIANT));
            let (tag, count) = if offset.is_some() { (maybe_success_tag(), 1) } else { (maybe_none_tag(), 0) };
            assert_eq!(variant.size() as usize, 8 + count as usize * size_of::<Value>());
            // SAFETY: this live Maybe allocation contains the complete header.
            assert_eq!(unsafe { heap::variant_header_pair(ptr) }, (tag, count));
            if let Some(expected) = offset {
                // SAFETY: the variant has exactly one initialized payload slot.
                assert_eq!(unsafe { heap::variant_payload(ptr, 0) }.try_as_i64(), Some(expected as i64));
            }
        }
    }
}

#[test]
fn unbound_reverse_search_includes_overlapping_matches() {
    let (mut vm, id) = unbound_text_vm("rfind", 1);
    let text = vm.alloc_string("ababa").unwrap();
    let needle = vm.alloc_string("aba").unwrap();
    let result = vm.execute_function_with_args(id, &[text, needle]).unwrap();
    let offset = super::super::method_dispatch::unwrap_maybe_some(result).unwrap();
    assert_eq!(offset.try_as_i64(), Some(2));
}

#[test]
fn unbound_search_rejects_revoked_reads_and_wrong_arity() {
    for method in ["find", "rfind", "contains"] {
        assert_unbound_text_rejects_revoked_inputs(method);
        let (mut vm, id) = unbound_text_vm(method, 0);
        let source = Value::from_small_string("a/b").unwrap();
        let adjacent = Value::from_small_string("/").unwrap();
        assert!(vm.execute_function_with_args(id, &[source, adjacent]).is_err());
    }
}

#[test]
fn unbound_search_keeps_the_existing_lossy_renderer_for_malformed_heap_text() {
    let (mut vm, id) = unbound_text_vm("find", 1);
    let input = owned(&mut vm, b"\xffx", 2);
    let needle = Value::from_small_string("x").unwrap();
    assert_eq!(with_direct_utf8(&vm.state, input, needle, |s, n| s.find(n)).unwrap(), None);
    let result = vm.execute_function_with_args(id, &[input, needle]).unwrap();
    let payload = super::super::method_dispatch::unwrap_maybe_some(result).unwrap();
    assert_eq!(payload.try_as_i64(), Some(3)); // U+FFFD then x
}

#[test]
fn unbound_text_queries_preserve_unicode_and_rendered_hash_bits() {
    // Independent byte recurrence, including the signed high bits of Int.
    let hash = |input: &[u8]| {
        input.iter().fold(0u64, |acc, &byte| {
            (acc.rotate_left(5) ^ u64::from(byte)).wrapping_mul(0x517c_c1b7_2722_0a95)
        }) as i64
    };
    for method in ["char_len", "hash_value"] {
        let (mut vm, id) = unbound_text_vm(method, 0);
        for (bytes, spelling, count) in [
            (&b""[..], "", 0),
            ("é😀".as_bytes(), "é😀", 2),
            ("a\0e\u{301}😀".as_bytes(), "a\0e\u{301}😀", 5),
            (&b"\xffx"[..], "\u{fffd}x", 2),
        ] {
            let expected = if method == "char_len" {
                count
            } else {
                hash(spelling.as_bytes())
            };
            let source = Value::from_ptr(vm.state.heap.alloc_text(bytes).unwrap().as_ptr());
            let storage = TextStorage::checked(&vm.state, source).unwrap();
            let view = vm
                .state
                .heap
                .alloc_byte_slice(storage.data.cast_mut(), storage.len as u64)
                .unwrap();
            let legacy = vm
                .state
                .heap
                .alloc(TypeId::TEXT, heap::TEXT_RECORD_SIZE)
                .unwrap();
            // SAFETY: this complete record points at the immovable source
            // above, which stays live for the entire sequence of queries.
            unsafe {
                legacy.data_ptr().cast::<[Value; 3]>().write([
                    Value::from_ptr(storage.data.cast_mut()),
                    Value::from_i64(storage.len as i64),
                    Value::from_i64(0),
                ]);
            }
            let legacy = Value::from_ptr(legacy.as_ptr());
            assert!(
                CheckedTextBytes::direct(&vm.state, legacy)
                    .unwrap()
                    .is_none()
            );
            // The exact-byte opcode must keep its own semantics on malformed input.
            assert_eq!(fxhash_checked(&vm.state, source).unwrap(), hash(bytes));
            let small = std::str::from_utf8(bytes)
                .ok()
                .and_then(Value::from_small_string);
            for input in [
                Some(source),
                Some(Value::from_ptr(view.as_ptr())),
                Some(legacy),
                small,
            ]
            .into_iter()
            .flatten()
            {
                let before = vm.state.heap.stats().total_allocs;
                let value = vm
                    .execute_function_with_args(id, &[input, Value::unit()])
                    .unwrap();
                assert_eq!(value.try_as_i64(), Some(expected));
                assert_eq!(vm.state.heap.stats().total_allocs, before);
            }
        }
    }
}

#[test]
fn unbound_text_queries_reject_revoked_storage_and_extra_arguments() {
    use super::super::ffi_extended::cbgr_user_invalidate;

    for method in ["char_len", "hash_value"] {
        for payload in [&b""[..], &b"readable"[..]] {
            let (mut vm, id) = unbound_text_vm(method, 0);
            vm.state.config.cbgr_enabled = true;
            let input = owned(&mut vm, payload, 16);
            let storage = TextStorage::checked(&vm.state, input).unwrap();
            assert!(cbgr_user_invalidate(&mut vm.state, storage.data as i64).is_some());
            let before = vm.state.heap.stats().total_allocs;
            let err = vm
                .execute_function_with_args(id, &[input, Value::unit()])
                .unwrap_err();
            assert!(
                matches!(err, InterpreterError::CbgrViolation { .. }),
                "{err}"
            );
            assert_eq!(vm.state.heap.stats().total_allocs, before);
            storage.destroy(&mut vm.state).unwrap();
        }
        let (mut vm, id) = unbound_text_vm(method, 1);
        let input = Value::from_small_string("a").unwrap();
        assert!(vm.execute_function_with_args(id, &[input, input]).is_err());
    }
}

#[test]
fn char_len_opcode_checks_the_borrow_on_every_visit() {
    use super::super::ffi_extended::cbgr_user_invalidate;
    use crate::{
        FunctionDescriptor, FunctionId, Instruction as I, Reg, bytecode::encode_instruction,
        instruction::TextSubOpcode,
    };

    let mut module = VbcModule::new("borrowed_char_len".into());
    let mut entry = FunctionDescriptor::new(module.intern_string("entry"));
    entry.id = FunctionId(0);
    entry.register_count = 3;
    for op in [
        I::Ref {
            dst: Reg(1),
            src: Reg(0),
        },
        I::TextExtended {
            sub_op: TextSubOpcode::CharLen as u8,
            operands: [2, 1].into(),
        },
        I::Ret { value: Reg(2) },
    ] {
        encode_instruction(&op, &mut module.bytecode);
    }
    entry.bytecode_length = module.bytecode.len() as u32;
    let id = module.add_function(entry);
    module.header.function_table_count = 1;
    let mut vm = Interpreter::new(module.into());
    vm.state.config.cbgr_enabled = true;
    let input = owned(&mut vm, "a\0e\u{301}😀".as_bytes(), 16);
    let storage = TextStorage::checked(&vm.state, input).unwrap();
    let value = vm.execute_function_with_args(id, &[input]).unwrap();
    assert_eq!(value.try_as_i64(), Some(5));
    assert!(cbgr_user_invalidate(&mut vm.state, storage.data as i64).is_some());
    let err = vm.execute_function_with_args(id, &[input]).unwrap_err();
    assert!(
        matches!(err, InterpreterError::CbgrViolation { .. }),
        "{err}"
    );
    storage.destroy(&mut vm.state).unwrap();
}

#[test]
fn split_preserves_checked_bytes_and_allocates_only_the_exact_result() {
    let mut vm = vm();
    // A storage receipt does not authenticate UTF-8. Neither operand may
    // be lossily transcoded or unchecked-cast to str by the searcher.
    let source = owned(&mut vm, b"\xfe\0\xff\xfe\xff\xfe\xfe\0", 8);
    let sep = owned(&mut vm, b"\xff\xfe", 2);
    let before = vm.state.heap.stats().total_allocs;
    let result = split_checked(&mut vm.state, source, sep).unwrap();
    // Two non-small segments, one inline empty string, list and backing.
    assert_eq!(vm.state.heap.stats().total_allocs - before, 4);
    let object = |v: Value| {
        let header = vm.state.heap.get_live_header(v.as_ptr::<u8>().addr()).unwrap();
        // SAFETY: exact membership in this heap was checked above.
        unsafe { heap::Object::from_raw(header.as_ptr()) }.unwrap()
    };
    let list = object(result);
    assert_eq!(list.type_id(), TypeId::LIST);
    assert_eq!(list.size() as usize, 3 * size_of::<Value>());
    // SAFETY: the checked list has three initialized Value slots.
    let [len, cap, storage] = unsafe { list.data_ptr().cast::<[Value; 3]>().read() };
    assert_eq!(len.try_as_i64(), Some(3));
    assert_eq!(cap, len);
    let backing = object(storage);
    assert!(backing.header().has_unit_slots());
    assert_eq!(backing.size() as usize, 3 * size_of::<Value>());
    // SAFETY: the exact UNIT backing has three initialized Value slots.
    let fields = unsafe { backing.data_ptr().cast::<[Value; 3]>().read() };
    assert_ne!(fields[0], fields[2]);
    for (field, expected) in fields.into_iter().zip([b"\xfe\0".as_slice(), b"", b"\xfe\0"]) {
        let value = CheckedTextBytes::resolve(&vm.state, field).unwrap();
        assert_eq!(value.as_slice(), expected);
    }
}

#[test]
fn split_cursor_resumes_without_losing_empty_fields_or_overlapping_matches() {
    let mut vm = vm();
    for delimiter in ["/", "αβ", "aa"] {
        let sep = vm.alloc_string(delimiter).unwrap();
        for count in [0, 1, 7, 8, 9, 16, 513] {
            let input = format!("{}a", delimiter.repeat(count));
            let source = vm.alloc_string(&input).unwrap();
            let result = split_checked(&mut vm.state, source, sep).unwrap();
            let fields = vm.state.list_elements(result).unwrap();
            assert_eq!(fields.len(), count + 1);
            for (field, expected) in fields.into_iter().zip(input.split(delimiter)) {
                assert_eq!(vm.read_text(field).as_deref(), Some(expected));
            }
        }
    }
}

#[test]
fn split_long_common_prefix_includes_the_last_possible_match() {
    let mut vm = vm();
    let prefix = "a".repeat(4096);
    let sep = vm.alloc_string(&format!("{}b", "a".repeat(512))).unwrap();
    let no_match = vm.alloc_string(&prefix).unwrap();
    let match_at_end = vm.alloc_string(&format!("{prefix}b")).unwrap();
    for (input, count, size) in [(no_match, 1, 4096), (match_at_end, 2, 3584)] {
        let value = split_checked(&mut vm.state, input, sep).unwrap();
        let fields = vm.state.list_elements(value).unwrap();
        assert_eq!(fields.len(), count);
        assert_eq!(vm.read_text(fields[0]).as_deref(), Some(&prefix[..size]));
        if count == 2 {
            assert_eq!(vm.read_text(fields[1]).as_deref(), Some(""));
        }
    }
}

#[test]
fn split_failed_allocation_retires_only_the_unpublished_prefix() {
    fn fail(state: &mut InterpreterState, value: Value, stop: usize) -> InterpreterResult<()> {
        let source = CheckedTextBytes::resolve(state, value)?;
        let mut out = SplitOutput::new(state, 5)?;
        for (start, end) in [(0, 7), (7, 8), (8, 10), (10, 10)].into_iter().take(stop) {
            out.push(&source, start, end)?;
        }
        // Force a real allocator refusal without exhausting host memory.
        // Propagate it with the prefix still pending, as on a failed push.
        out.state.heap.alloc(TypeId::TEXT, heap::MAX_ALLOCATION_SIZE + 1)?;
        unreachable!("oversized allocations must fail")
    }

    let mut vm = vm();
    let src = owned(&mut vm, b"1234567a\0b", 16);
    let live = (vm.state.heap.object_count(), vm.state.heap.allocated());
    for (stop, expected) in [2, 3, 3, 4, 4].into_iter().enumerate() {
        let before = vm.state.heap.stats().clone();
        let error = fail(&mut vm.state, src, stop).unwrap_err();
        assert!(matches!(error, InterpreterError::OutOfMemory { .. }));
        let after = vm.state.heap.stats();
        assert_eq!(after.total_allocs - before.total_allocs, expected);
        assert_eq!(after.total_frees - before.total_frees, expected);
        assert_eq!((vm.state.heap.object_count(), vm.state.heap.allocated()), live);
        assert_eq!(vm.state.cbgr_bridge_extents.len(), 1);
        assert_storage(&vm, src, b"1234567a\0b", 16);
    }
    let source = CheckedTextBytes::resolve(&vm.state, src).unwrap();
    let mut out = SplitOutput::new(&mut vm.state, 2).unwrap();
    out.push(&source, 0, 7).unwrap();
    assert!(out.publish().is_err());
    assert_eq!((vm.state.heap.object_count(), vm.state.heap.allocated()), live);
    assert_storage(&vm, src, b"1234567a\0b", 16);
}

#[test]
fn split_refuses_incomplete_publication_then_reenters_trim_at_exact_budget() {
    use crate::{
        FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeRef,
        bytecode::encode_instruction, instruction::TextSubOpcode, interpreter::InterpreterConfig,
    };

    let mut module = VbcModule::new("split_retry".into());
    let mut entry = FunctionDescriptor::new(module.intern_string("last_length"));
    entry.id = FunctionId(0);
    entry.register_count = 8;
    let text = TypeRef::Concrete(TypeId::TEXT);
    for op in [
        I::TextExtended { sub_op: TextSubOpcode::Split as u8, operands: vec![4, 0, 1] },
        I::GetE { dst: Reg(5), arr: Reg(4), idx: Reg(2) },
        I::TextExtended { sub_op: TextSubOpcode::Trim as u8, operands: vec![6, 5, 3] },
        I::TextExtended { sub_op: TextSubOpcode::ByteLen as u8, operands: vec![7, 6] },
        I::DropTyped { src: Reg(6), type_ref: text.clone() },
        I::DropTyped {
            src: Reg(4),
            type_ref: TypeRef::Instantiated { base: TypeId::LIST, args: vec![text] },
        },
        I::Ret { value: Reg(7) },
    ] {
        encode_instruction(&op, &mut module.bytecode);
    }
    entry.bytecode_length = module.bytecode.len() as u32;
    let id = module.add_function(entry);
    module.header.function_table_count = 1;

    // One CBGR owner, list and three-slot backing, two heap fields and
    // independent Trim. The middle field is inline. NUL requires a record.
    const INPUT: &[u8] = b"1234567/a/ x\0y ";
    const RECORD: usize = heap::OBJECT_HEADER_SIZE + heap::TEXT_RECORD_SIZE;
    const PEAK: usize = 6 * RECORD + 7 + 5 + 3;
    let mut config = InterpreterConfig { max_heap_size: PEAK, ..Default::default() };
    config.typed_copy_limits.max_work = 3 + 2;
    let mut vm = Interpreter::try_new_with_config(module.into(), config).unwrap();
    let line = owned(&mut vm, INPUT, INPUT.len());
    let args = [line, Value::from_small_string("/").unwrap(), Value::from_i64(2), Value::from_i64(0)];
    for _ in 0..8 {
        let before = vm.state.heap.stats().clone();
        let source = CheckedTextBytes::resolve(&vm.state, line).unwrap();
        let mut out = SplitOutput::new(&mut vm.state, 3).unwrap();
        out.push(&source, 0, 7).unwrap();
        out.push(&source, 8, 9).unwrap();
        assert!(matches!(out.push(&source, 10, INPUT.len() + 1),
            Err(InterpreterError::InvalidOperand { message }) if message.contains("exceeded")));
        assert!(matches!(out.publish_with_view(),
            Err(InterpreterError::InvalidOperand { message }) if message.contains("did not fill")));
        let rolled_back = vm.state.heap.stats().clone();
        assert_eq!(rolled_back.total_allocs - before.total_allocs, 3);
        assert_eq!(rolled_back.total_frees - before.total_frees, 3);
        assert_eq!((vm.state.heap.object_count(), vm.state.heap.allocated()), (1, RECORD));

        let start = vm.state.global_instruction_count;
        vm.state.config.max_instructions = start + 7;
        assert_eq!(vm.execute_function_with_args(id, &args).unwrap().try_as_i64(), Some(3));
        assert_eq!(vm.state.global_instruction_count, start + 7);
        assert_eq!(vm.state.call_stack.depth(), 0);
        let after = vm.state.heap.stats();
        assert_eq!(after.total_allocs - rolled_back.total_allocs, 5);
        assert_eq!(after.total_frees - rolled_back.total_frees, 5);
        assert_eq!(after.peak_bytes, PEAK);
        assert_eq!((vm.state.heap.object_count(), vm.state.heap.allocated()), (1, RECORD));
        assert_storage(&vm, line, INPUT, INPUT.len());
    }
    TextStorage::checked(&vm.state, line).unwrap().destroy(&mut vm.state).unwrap();
    assert_eq!((vm.state.heap.object_count(), vm.state.heap.allocated()), (0, 0));
    assert!(vm.state.cbgr_bridge_extents.is_empty());
}

#[test]
fn split_rejects_invalid_ranges_and_overfill_before_allocating_a_field() {
    let mut vm = vm();
    let bytes = b"long field";
    let value = owned(&mut vm, bytes, bytes.len());
    let live = (vm.state.heap.object_count(), vm.state.heap.allocated());
    let before = vm.state.heap.stats().clone();
    {
        let source = CheckedTextBytes::resolve(&vm.state, value).unwrap();
        let mut out = SplitOutput::new(&mut vm.state, 1).unwrap();
        for (start, end) in [(2, 1), (0, bytes.len() + 1)] {
            assert!(matches!(out.push(&source, start, end), Err(InterpreterError::InvalidOperand { .. })));
        }
        out.push(&source, 0, bytes.len()).unwrap();
        assert!(matches!(out.push(&source, 0, bytes.len()), Err(InterpreterError::InvalidOperand { .. })));
    }
    let after = vm.state.heap.stats();
    assert_eq!(after.total_allocs - before.total_allocs, 3);
    assert_eq!(after.total_frees - before.total_frees, 3);
    assert_eq!((vm.state.heap.object_count(), vm.state.heap.allocated()), live);
    assert_storage(&vm, value, bytes, bytes.len());
    TextStorage::checked(&vm.state, value).unwrap().destroy(&mut vm.state).unwrap();
}

#[test]
fn split_revalidates_input_after_publication_and_revocation() {
    let mut vm = vm();
    vm.state.config.cbgr_enabled = true;
    let value = owned(&mut vm, b"long field/abc", 20);
    let sep = Value::from_small_string("/").unwrap();
    let published = split_checked(&mut vm.state, value, sep).unwrap();
    let storage = TextStorage::checked(&vm.state, value).unwrap();
    assert!(super::super::ffi_extended::cbgr_user_invalidate(
        &mut vm.state, storage.data as i64,
    ).is_some());
    let before = vm.state.heap.stats().total_allocs;
    for (left, right) in [(value, sep), (sep, value)] {
        assert!(matches!(
            split_checked(&mut vm.state, left, right),
            Err(InterpreterError::CbgrViolation { .. })
        ));
    }
    assert_eq!(vm.state.heap.stats().total_allocs, before);
    storage.destroy(&mut vm.state).unwrap();
    let fields = vm.state.list_elements(published).unwrap();
    assert_eq!(fields.len(), 2);
    assert_eq!(vm.read_text(fields[0]).as_deref(), Some("long field"));
    assert_eq!(vm.read_text(fields[1]).as_deref(), Some("abc"));
}

#[test]
fn split_backing_stays_private_until_publication() {
    let mut vm = vm();
    let value = owned(&mut vm, b"long field", 10);
    let source = CheckedTextBytes::resolve(&vm.state, value).unwrap();
    let mut out = SplitOutput::new(&mut vm.state, 2).unwrap();
    let base = out.backing.as_ref().unwrap().as_ptr();
    for end in [10, 3] {
        out.push(&source, 0, end).unwrap();
        let backing = out.backing.as_ref().unwrap();
        assert_eq!(backing.as_ptr(), base);
        assert_eq!(backing.size() as usize, 2 * size_of::<Value>());
        assert!(!out.state.heap.has_projections(base.addr()));
        assert!(!backing.issued_to_list(out.list.as_ref().unwrap().header(), &out.state.heap));
    }
    let (list, (data, count)) = out.publish_with_view().unwrap();
    assert_eq!(count, 2);
    let backing = vm.state.heap.get_object(data.cast_mut().cast::<u8>()).unwrap();
    assert_eq!(backing.as_ptr(), base);
    let owner = vm.state.heap.get_object(
        list.as_ptr::<u8>().wrapping_add(heap::OBJECT_HEADER_SIZE),
    ).unwrap();
    assert!(backing.issued_to_list(owner.header(), &vm.state.heap));
    TextStorage::checked(&vm.state, value).unwrap().destroy(&mut vm.state).unwrap();
}

#[test]
fn split_refuses_revoked_or_stale_input_before_any_allocation() {
    use super::super::cbgr_helpers::encode_cbgr_ref;
    let mut vm = vm();
    vm.state.config.cbgr_enabled = true;
    let value = owned(&mut vm, b"prefix/field", 16);
    let sep = Value::from_small_string("/").unwrap();
    let slot = vm.state.registers.push_frame(1);
    vm.state.registers.set_absolute(slot, value);
    let stale = encode_cbgr_ref(slot, vm.state.registers.get_generation(slot));
    vm.state.registers.bump_generation(slot);
    let storage = TextStorage::checked(&vm.state, value).unwrap();
    let before = vm.state.heap.stats().total_allocs;
    assert!(split_checked(&mut vm.state, stale, sep).is_err());
    assert!(split_checked(&mut vm.state, sep, stale).is_err());
    assert!(super::super::ffi_extended::cbgr_user_invalidate(
        &mut vm.state, storage.data as i64,
    ).is_some());
    assert!(split_checked(&mut vm.state, value, sep).is_err());
    assert!(split_checked(&mut vm.state, sep, value).is_err());
    assert_eq!(vm.state.heap.stats().total_allocs, before);
    storage.destroy(&mut vm.state).unwrap();
}

#[test]
fn revoked_empty_text_cannot_supply_an_operand_but_can_still_be_released() {
    let mut vm = vm();
    let sep = Value::from_small_string("/").unwrap();
    for capacity in [0, 16] {
        let value = owned(&mut vm, b"", capacity);
        let storage = TextStorage::checked(&vm.state, value).unwrap();
        assert!(!storage.data.is_null());
        assert_eq!(fxhash_checked(&vm.state, value).unwrap(), 0);
        assert!(super::super::ffi_extended::cbgr_user_invalidate(
            &mut vm.state, storage.data as i64,
        ).is_some());
        let before = vm.state.heap.stats().total_allocs;
        assert!(fxhash_checked(&vm.state, value).is_err());
        assert!(split_checked(&mut vm.state, value, sep).is_err());
        assert!(split_checked(&mut vm.state, sep, value).is_err());
        assert_eq!(vm.state.heap.stats().total_allocs, before);
        storage.release_contents(&mut vm.state).unwrap();
        assert_eq!(fxhash_checked(&vm.state, value).unwrap(), 0);
        TextStorage::checked(&vm.state, value).unwrap().destroy(&mut vm.state).unwrap();
    }
}

#[test]
fn split_unwind_retires_both_page_and_standalone_text_fields() {
    let mut vm = vm();
    let bytes = b"12345678/x/\xff\0";
    let value = owned(&mut vm, bytes, bytes.len());
    let live = (vm.state.heap.object_count(), vm.state.heap.allocated());
    for _ in 0..2 {
        let before = vm.state.heap.stats().clone();
        let failed = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let source = CheckedTextBytes::resolve(&vm.state, value).unwrap();
            let mut out = SplitOutput::new(&mut vm.state, 4).unwrap();
            out.push(&source, 0, 8).unwrap();
            out.push(&source, 9, 10).unwrap();
            out.push(&source, 11, bytes.len()).unwrap();
            panic!("interrupt split before publication");
        }));
        assert!(failed.is_err());
        let after = vm.state.heap.stats();
        assert_eq!(after.total_allocs - before.total_allocs, 4);
        assert_eq!(after.total_frees - before.total_frees, 4);
        assert_eq!(
            (vm.state.heap.object_count(), vm.state.heap.allocated()),
            live
        );
        assert_storage(&vm, value, bytes, bytes.len());
    }
}

#[test]
fn large_split_fields_survive_source_drop_and_remain_independently_owned() {
    let mut vm = vm();
    let bytes = b" mixed\0\xfe ";
    let input = b" mixed\0\xfe /".repeat(2048);
    let sep = Value::from_small_string("/").unwrap();
    let source = owned(&mut vm, &input, input.len());
    let base = vm.state.heap.stats().clone();
    let list = split_checked(&mut vm.state, source, sep).unwrap();
    assert_eq!(vm.state.heap.stats().total_allocs - base.total_allocs, 2050);
    TextStorage::checked(&vm.state, source)
        .unwrap()
        .destroy(&mut vm.state)
        .unwrap();
    let elements = vm.state.list_elements(list).unwrap();
    assert_eq!(elements.len(), 2049);
    assert_eq!(elements[2048], Value::from_small_string("").unwrap());
    let mut addresses = verum_common::Set::new();
    for &text in &elements[..2048] {
        assert!(addresses.insert(text.to_bits()));
        assert_eq!(
            CheckedTextBytes::resolve(&vm.state, text)
                .unwrap()
                .as_slice(),
            bytes
        );
    }
    let register = vm.state.registers.push_frame(3);
    vm.state.set_reg(crate::Reg(1), list);
    for idx in [256, 257, 256] {
        vm.state.set_reg(crate::Reg(2), Value::from_i64(idx));
        super::super::memory_collections::get_index(
            &mut vm.state,
            crate::Reg(0),
            crate::Reg(1),
            crate::Reg(2),
        )
        .unwrap();
        let row = vm.state.registers.get_absolute(register);
        assert_eq!(row.to_bits(), elements[idx as usize].to_bits());
        let trimmed = trim_checked(&mut vm.state, row, Value::from_i64(0)).unwrap();
        assert_ne!(trimmed.to_bits(), row.to_bits());
        assert_eq!(
            CheckedTextBytes::resolve(&vm.state, trimmed)
                .unwrap()
                .as_slice(),
            b"mixed\0\xfe"
        );
        TextStorage::checked(&vm.state, trimmed)
            .unwrap()
            .destroy(&mut vm.state)
            .unwrap();
        assert_eq!(
            CheckedTextBytes::resolve(&vm.state, row)
                .unwrap()
                .as_slice(),
            bytes
        );
    }
}

#[test]
fn copying_a_split_field_for_return_checks_both_read_grants_before_publication() {
    use crate::{
        FunctionDescriptor, FunctionId, Instruction as I, Reg, TypeRef,
        bytecode::encode_instruction, copy_plan::CopyFailure,
    };

    let mut module = VbcModule::new("copy_split_field".into());
    let mut entry = FunctionDescriptor::new(module.intern_string("field"));
    entry.id = FunctionId(0);
    entry.register_count = 3;
    entry.return_type = TypeRef::Concrete(TypeId::TEXT);
    for op in [
        I::GetE { dst: Reg(2), arr: Reg(0), idx: Reg(1) },
        I::CloneTyped { dst: Reg(1), src: Reg(2), type_ref: TypeRef::Concrete(TypeId::TEXT) },
        I::Ret { value: Reg(1) },
    ] {
        encode_instruction(&op, &mut module.bytecode);
    }
    entry.bytecode_length = module.bytecode.len() as u32;
    let id = module.add_function(entry);
    module.header.function_table_count = 1;
    let mut vm = Interpreter::new(module.into());
    let source = owned(&mut vm, &b"abc\0defgh/".repeat(2048), 20480);
    let list = split_checked(&mut vm.state, source, Value::from_small_string("/").unwrap()).unwrap();
    TextStorage::checked(&vm.state, source).unwrap().destroy(&mut vm.state).unwrap();
    let args = [list, Value::from_i64(256)];
    let field = vm.state.list_elements(list).unwrap()[256];
    let storage = TextStorage::checked(&vm.state, field).unwrap();
    let copy = vm.execute_function_with_args(id, &args).unwrap();
    assert_ne!(copy.to_bits(), field.to_bits());
    assert_eq!(CheckedTextBytes::resolve(&vm.state, copy).unwrap().as_slice(), b"abc\0defgh");

    // A caller-owned copy uses one managed TEXT_INLINE allocation (T6962).
    // Revoking its READ capability must reject subsequent copies without
    // preventing Drop from retiring the independent owner.
    let returned = TextStorage::checked(&vm.state, copy).unwrap();
    assert!(returned.object.header().flags.contains(crate::interpreter::ObjectFlags::TEXT_INLINE));
    assert!(vm.state.cbgr_bridge_extents.is_empty());
    // SAFETY: fixture revokes READ on the independent copy before re-copying.
    unsafe { (*returned.object.as_ptr()).capabilities = Capabilities::WRITE };
    let before = vm.state.heap.stats().total_allocs;
    let err = super::super::copy_typed::copy_declared(
        &mut vm.state, copy, &TypeRef::Concrete(TypeId::TEXT),
    ).unwrap_err();
    assert!(err.to_string().contains(CopyFailure::InvalidStorage.message()));
    assert_eq!(vm.state.heap.stats().total_allocs, before);
    returned.destroy(&mut vm.state).unwrap();

    // Also verify the raw CBGR invalidation path on a TEXT_OWNED_BUFFER owner.
    let raw_owned = owned(&mut vm, b"abc\0defgh", 9);
    let raw_storage = TextStorage::checked(&vm.state, raw_owned).unwrap();
    assert!(super::super::ffi_extended::cbgr_user_invalidate(&mut vm.state, raw_storage.data as i64).is_some());
    let err = super::super::copy_typed::copy_declared(
        &mut vm.state, raw_owned, &TypeRef::Concrete(TypeId::TEXT),
    ).unwrap_err();
    assert!(err.to_string().contains(CopyFailure::InvalidStorage.message()));
    assert_eq!(vm.state.heap.stats().total_allocs, before + 1);
    raw_storage.destroy(&mut vm.state).unwrap();
    let before = vm.state.heap.stats().total_allocs;

    // The same wire site now sees a non-readable field. No destination
    // write, new owner or backing may be issued before permission succeeds.
    let rights = storage.object.header().capabilities;
    // SAFETY: only the fixture changes this live field's rights.
    unsafe { (*storage.object.as_ptr()).capabilities = Capabilities::WRITE };
    let err = vm.execute_function_with_args(id, &args).unwrap_err();
    assert!(err.to_string().contains(CopyFailure::InvalidStorage.message()));
    assert_eq!(vm.state.get_reg(Reg(1)).to_bits(), args[1].to_bits());
    assert_eq!(vm.state.get_reg(Reg(2)).to_bits(), field.to_bits());
    assert_eq!(vm.state.heap.stats().total_allocs, before);
    assert!(vm.state.cbgr_bridge_extents.is_empty());
    // SAFETY: the failed copy retained the original field in its list.
    unsafe { (*storage.object.as_ptr()).capabilities = rights };
    assert_eq!(CheckedTextBytes::resolve(&vm.state, field).unwrap().as_slice(), b"abc\0defgh");
}

#[test]
fn large_split_partial_prefix_is_retired_on_error_and_unwind() {
    let mut vm = vm();
    let bytes = b"a\0b mixed";
    let source = owned(&mut vm, bytes, bytes.len());
    let live = (vm.state.heap.object_count(), vm.state.heap.allocated());
    for interrupt in [true, false] {
        let before = vm.state.heap.stats().clone();
        let end = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let input = CheckedTextBytes::resolve(&vm.state, source).unwrap();
            let mut out = SplitOutput::new(&mut vm.state, 2048).unwrap();
            for _ in 0..700 {
                out.push(&input, 0, bytes.len()).unwrap();
            }
            if interrupt {
                panic!("unwind with live split pages");
            }
            out.push(&input, 0, bytes.len() + 1)
        }));
        if interrupt {
            assert!(end.is_err());
        } else {
            assert!(matches!(
                end.unwrap(),
                Err(InterpreterError::InvalidOperand { .. })
            ));
        }
        let after = vm.state.heap.stats();
        assert_eq!(after.total_allocs - before.total_allocs, 702);
        assert_eq!(after.total_frees - before.total_frees, 702);
        assert_eq!(
            (vm.state.heap.object_count(), vm.state.heap.allocated()),
            live
        );
        assert_storage(&vm, source, bytes, bytes.len());
        #[cfg(feature = "heap_census")]
        assert!(vm.state.heap.census().complete);
    }
}

#[test]
fn try_join_text_list_preserves_utf8_owned_separator_drop_and_negative_controls() {
    let mut vm = vm();
    vm.state.config.count_instructions = false;
    vm.state.config.max_instructions = 0;

    let make_list = |vm: &mut crate::interpreter::Interpreter, items: &[Value]| -> Value {
        let backing = vm
            .state
            .heap
            .alloc_array(TypeId::UNIT, items.len().max(1))
            .unwrap();
        let hdr = vm
            .state
            .heap
            .alloc(TypeId::LIST, 3 * size_of::<Value>())
            .unwrap();
        // SAFETY: fresh backing and 3-slot List descriptor.
        unsafe {
            let base = backing.data_ptr().cast::<Value>();
            for (i, &item) in items.iter().enumerate() {
                base.add(i).write(item);
            }
            let h = hdr.data_ptr().cast::<Value>();
            *h.add(0) = Value::from_i64(items.len() as i64);
            *h.add(1) = Value::from_i64(items.len().max(1) as i64);
            *h.add(2) = Value::from_ptr(backing.as_ptr());
        }
        Value::from_ptr(hdr.as_ptr())
    };

    // 1. Empty list -> empty SmallString, owned heap separator consumed cleanly.
    let empty_list = make_list(&mut vm, &[]);
    let base_live = (vm.state.heap.object_count(), vm.state.heap.allocated());
    for _ in 0..5 {
        let sep = Value::from_ptr(vm.state.heap.alloc_text(b"::sep::").unwrap().as_ptr());
        let out = try_join_text_list(&mut vm.state, empty_list, sep)
            .unwrap()
            .expect("empty join fast path");
        assert!(out.is_small_string());
        assert_eq!(out.as_small_string().as_bytes(), b"");
    }
    assert_eq!(
        (vm.state.heap.object_count(), vm.state.heap.allocated()),
        base_live,
        "owned heap separator must be released without leaking across repeated joins"
    );

    // 2. Small-string output (<= 6 bytes) and multi-element heap output (> 6 bytes)
    //    with both inline and owned heap separators.
    let s_a = Value::from_small_string("ab").unwrap();
    let s_b = Value::from_small_string("cd").unwrap();
    let small_list = make_list(&mut vm, &[s_a, s_b]);
    let joined_small = try_join_text_list(
        &mut vm.state,
        small_list,
        Value::from_small_string("-").unwrap(),
    )
    .unwrap()
    .expect("small join");
    assert!(joined_small.is_small_string());
    assert_eq!(joined_small.as_small_string().as_bytes(), b"ab-cd");

    let long_a = Value::from_ptr(vm.state.heap.alloc_text(b"heading_one").unwrap().as_ptr());
    let long_b = Value::from_ptr(vm.state.heap.alloc_text("héading_two".as_bytes()).unwrap().as_ptr());
    let long_list = make_list(&mut vm, &[long_a, s_a, long_b]);
    let before_loop = (vm.state.heap.object_count(), vm.state.heap.allocated());
    for _ in 0..6 {
        let sep = Value::from_ptr(vm.state.heap.alloc_text(b" ||--|| ").unwrap().as_ptr());
        let joined = try_join_text_list(&mut vm.state, long_list, sep)
            .unwrap()
            .expect("heap join");
        assert_eq!(
            CheckedTextBytes::resolve(&vm.state, joined).unwrap().as_slice(),
            "heading_one ||--|| ab ||--|| héading_two".as_bytes()
        );
        TextStorage::checked(&vm.state, joined)
            .unwrap()
            .destroy(&mut vm.state)
            .unwrap();
    }
    assert_eq!(
        (vm.state.heap.object_count(), vm.state.heap.allocated()),
        before_loop,
        "repeated heap joins must maintain exact (0, 0) heap delta"
    );

    // 3. Negative control: aliased owned separator also stored in the list MUST decline
    //    (fall back to Tier-0) without freeing the separator or allocating.
    let aliased_sep = Value::from_ptr(vm.state.heap.alloc_text(b"shared_sep").unwrap().as_ptr());
    let aliased_list = make_list(&mut vm, &[aliased_sep]);
    let allocs_before = vm.state.heap.stats().total_allocs;
    let res = try_join_text_list(&mut vm.state, aliased_list, aliased_sep).unwrap();
    assert!(res.is_none(), "aliased owned separator must decline fast path");
    assert_eq!(vm.state.heap.stats().total_allocs, allocs_before);
    TextStorage::checked(&vm.state, aliased_sep)
        .unwrap()
        .destroy(&mut vm.state)
        .unwrap();

    // 4. Negative control: non-Text element (`Int`) declines cleanly (falls back to Display).
    let int_list = make_list(&mut vm, &[Value::from_i64(42)]);
    let sep_ok = Value::from_small_string(",").unwrap();
    assert!(try_join_text_list(&mut vm.state, int_list, sep_ok).unwrap().is_none());

    // 5. Negative control: revoked separator fails with error before any output allocation.
    let revoked_sep = owned(&mut vm, b"revoked_sep", 16);
    let sep_storage = TextStorage::checked(&vm.state, revoked_sep).unwrap();
    let sep_rights = sep_storage.object.header().capabilities;
    // SAFETY: temporarily revoke READ on fixture's own separator descriptor.
    unsafe { (*sep_storage.object.as_ptr()).capabilities = Capabilities::WRITE };
    let allocs_before_err = vm.state.heap.stats().total_allocs;
    assert!(try_join_text_list(&mut vm.state, small_list, revoked_sep).is_err());
    assert_eq!(vm.state.heap.stats().total_allocs, allocs_before_err);
    // SAFETY: restore descriptor rights and clean up.
    unsafe { (*sep_storage.object.as_ptr()).capabilities = sep_rights };
    sep_storage.destroy(&mut vm.state).unwrap();

    // 6. Negative control: metered execution declines fast path cleanly.
    vm.state.config.max_instructions = 100;
    assert!(try_join_text_list(&mut vm.state, small_list, sep_ok).unwrap().is_none());
}
