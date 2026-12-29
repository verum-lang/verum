//! Call contracts belong to the lowering, not to an intrinsic's name or hints.
use verum_vbc::{
    instruction::ArithSubOpcode,
    intrinsics::{
        lookup_intrinsic,
        registry::{CodegenStrategy, IntrinsicCallBound},
    },
};

#[test]
fn byte_fold_bound_belongs_to_the_checked_operation() {
    let mut fold = lookup_intrinsic("fxhash_bytes").unwrap().intrinsic.clone();
    assert_eq!(fold.call_bound(), IntrinsicCallBound::Synchronous);
    fold.name = "renamed_byte_fold";
    assert_eq!(fold.call_bound(), IntrinsicCallBound::Synchronous);
    fold.param_count = 1;
    assert_eq!(fold.call_bound(), IntrinsicCallBound::Unknown);
    fold.param_count = 2;
    fold.return_count = 0;
    assert_eq!(fold.call_bound(), IntrinsicCallBound::Unknown);
    fold.return_count = 1;
    fold.strategy = CodegenStrategy::RuntimeCall;
    assert_eq!(fold.call_bound(), IntrinsicCallBound::Unknown);
}

#[test]
fn lock_operations_are_synchronous_but_not_pure() {
    for name in ["spinlock_try_lock", "spinlock_lock", "spinlock_unlock", "spinlock_is_locked"] {
        let mut operation = lookup_intrinsic(name).expect(name).intrinsic.clone();
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Synchronous, "{name}");
        operation.name = "renamed_lock_operation";
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Synchronous);
        operation.name = name;
        operation.strategy = CodegenStrategy::RuntimeCall;
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Unknown, "{name}");
    }
}

#[test]
fn process_thread_and_reference_queries_have_a_synchronous_call_bound() {
    for name in ["sys_getpid", "sys_gettid", "CBGR_GET_STATS"] {
        let mut intrinsic = lookup_intrinsic(name).unwrap().intrinsic.clone();
        assert_eq!(intrinsic.call_bound(), IntrinsicCallBound::Synchronous);
        intrinsic.name = "same_observation";
        assert_eq!(intrinsic.call_bound(), IntrinsicCallBound::Synchronous);
        intrinsic.strategy = CodegenStrategy::RuntimeCall;
        assert_eq!(intrinsic.call_bound(), IntrinsicCallBound::Unknown);
    }
}

#[test]
fn context_pointer_access_has_only_the_synchronous_bound_of_its_lowering() {
    for name in ["ctx_slot_get_pointer", "ctx_slot_set_pointer"] {
        let mut operation = lookup_intrinsic(name).expect(name).intrinsic.clone();
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Synchronous, "{name}");
        operation.name = "same_slot_operation";
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Synchronous);
        operation.strategy = CodegenStrategy::RuntimeCall;
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Unknown);
    }
}

#[test]
fn queueing_an_async_pool_entry_does_not_suspend_the_submitter() {
    use verum_vbc::intrinsics::registry::PoolOperation;

    let mut op = lookup_intrinsic("pool_global_dispatch_async").unwrap().intrinsic.clone();
    op.name = "same_queue_operation";
    assert_eq!(op.call_bound(), IntrinsicCallBound::Synchronous);
    for other in [PoolOperation::GlobalDispatch, PoolOperation::PollWorkers, PoolOperation::Await] {
        op.strategy = CodegenStrategy::BlockingPool(other);
        assert_eq!(op.call_bound(), IntrinsicCallBound::Unknown, "{other:?}");
    }
}

#[test]
fn entropy_reads_synchronously_and_byte_construction_requires_checked_words() {
    use verum_vbc::{intrinsics::registry::InlineSequenceId, types::TypeId};

    let entropy = lookup_intrinsic("random_u64").unwrap().intrinsic;
    assert_eq!(entropy.call_bound(), IntrinsicCallBound::Synchronous);
    for (name, width) in [
        ("to_be_bytes_2", 2), ("to_be_bytes_4", 4), ("to_be_bytes_8", 8),
        ("to_le_bytes_2", 2), ("to_le_bytes_4", 4), ("to_le_bytes_8", 8),
    ] {
        let mut operation = lookup_intrinsic(name).unwrap().intrinsic.clone();
        operation.name = "same_lowering";
        assert_eq!(operation.call_bound_for_operands(&[TypeId::I64]), IntrinsicCallBound::ValueConstruction);
        assert_eq!(operation.call_bound_for_operands(&[TypeId::U32]), IntrinsicCallBound::ValueConstruction);
        for inputs in [&[][..], &[TypeId::TEXT][..], &[TypeId::I64, TypeId::I64][..]] {
            assert_eq!(operation.call_bound_for_operands(inputs), IntrinsicCallBound::Unknown);
        }
        operation.strategy = CodegenStrategy::InlineSequenceWithWidth(InlineSequenceId::ToBeBytes, width + 1);
        assert_eq!(operation.call_bound_for_operands(&[TypeId::I64]), IntrinsicCallBound::Unknown);
    }
}

#[test]
fn checked_value_construction_is_certified_by_the_selected_operation() {
    for name in [
        "checked_add",
        "checked_sub",
        "checked_mul",
        "checked_div",
        "checked_add_u64",
        "checked_sub_u64",
        "checked_mul_u64",
    ] {
        let mut intrinsic = lookup_intrinsic(name).unwrap().intrinsic.clone();
        assert_eq!(
            intrinsic.call_bound(),
            IntrinsicCallBound::ValueConstruction,
            "{name}"
        );
        intrinsic.name = "unrelated_surface_name";
        assert_eq!(
            intrinsic.call_bound(),
            IntrinsicCallBound::ValueConstruction
        );
        // A neighboring arithmetic dispatch is not certified by this audit.
        intrinsic.strategy = CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::PolyAdd);
        assert_eq!(intrinsic.call_bound(), IntrinsicCallBound::Unknown);
    }
}

#[test]
fn word_operations_retire_synchronously_only_for_their_checked_dispatch() {
    use verum_vbc::types::TypeId;
    for name in ["shl", "ashr", "lshr", "rotate_left"] {
        let intrinsic = lookup_intrinsic(name).unwrap().intrinsic;
        assert_eq!(intrinsic.call_bound(), IntrinsicCallBound::ValueConstruction, "{name}");
    }

    let mut multiply = lookup_intrinsic("wrapping_mul").unwrap().intrinsic.clone();
    multiply.name = "different_name";
    assert_eq!(multiply.call_bound(), IntrinsicCallBound::Unknown);
    for ty in [TypeId::INT, TypeId::I128] {
        assert_eq!(multiply.call_bound_for_operands(&[ty, ty]), IntrinsicCallBound::ValueConstruction);
    }
    for operands in [&[TypeId::TEXT, TypeId::TEXT][..], &[TypeId::INT, TypeId::PTR], &[TypeId::INT]] {
        assert_eq!(multiply.call_bound_for_operands(operands), IntrinsicCallBound::Unknown);
    }
    multiply.strategy = CodegenStrategy::ArithExtendedOpcode(ArithSubOpcode::PolyAdd);
    assert_eq!(multiply.call_bound_for_operands(&[TypeId::INT, TypeId::INT]), IntrinsicCallBound::Unknown);
}

#[test]
fn optimizer_purity_does_not_supply_a_missing_computational_contract() {
    let mut intrinsic = lookup_intrinsic("text_parse_int")
        .unwrap()
        .intrinsic
        .clone();
    intrinsic.name = "checked_add_u64";
    assert_eq!(intrinsic.call_bound(), IntrinsicCallBound::Unknown);
}

#[test]
fn metadata_views_bound_only_their_own_lowering() {
    let mut length = lookup_intrinsic("text_byte_len").unwrap().intrinsic.clone();
    assert_eq!(length.call_bound(), IntrinsicCallBound::ValueConstruction);
    length.strategy = lookup_intrinsic("text_as_bytes").unwrap().intrinsic.strategy.clone();
    assert_eq!(length.call_bound(), IntrinsicCallBound::ValueConstruction);
    length.strategy = lookup_intrinsic("slice_len").unwrap().intrinsic.strategy.clone();
    assert_eq!(length.call_bound(), IntrinsicCallBound::ValueConstruction);
    length.name = "unrelated_surface_name";
    assert_eq!(length.call_bound(), IntrinsicCallBound::ValueConstruction);
    length.strategy = lookup_intrinsic("text_parse_int").unwrap().intrinsic.strategy.clone();
    assert_eq!(length.call_bound(), IntrinsicCallBound::Unknown);
}

#[test]
fn atomic_contract_depends_on_the_operation_and_supported_width() {
    use verum_vbc::instruction::Opcode;
    for name in ["atomic_load_u8", "atomic_store_u16", "atomic_cas_u32",
                 "atomic_fetch_and_u64", "atomic_exchange_u8", "atomic_fence"] {
        let mut intrinsic = lookup_intrinsic(name).expect(name).intrinsic.clone();
        intrinsic.name = "unrelated_surface_name";
        assert_eq!(intrinsic.call_bound(), IntrinsicCallBound::Synchronous, "{name}");
        intrinsic.strategy = CodegenStrategy::OpcodeWithSize(Opcode::AtomicStore, 3);
        assert_eq!(intrinsic.call_bound(), IntrinsicCallBound::Unknown);
    }
}
#[test]
fn raw_slice_construction_is_synchronous_for_both_permissions() {
    for name in ["slice_from_raw_parts", "slice_from_raw_parts_mut"] {
        let intrinsic = lookup_intrinsic(name).unwrap().intrinsic;
        assert_eq!(intrinsic.call_bound(), IntrinsicCallBound::Synchronous, "{name}");
    }
}

#[test]
fn memory_access_is_synchronous_only_for_its_issued_operation() {
    for name in ["load_byte", "load_i32", "load_i64", "store_byte", "store_i32", "store_i64",
                 "ptr_write", "ptr_write_volatile", "memcpy", "memmove", "memset"] {
        let mut intrinsic = lookup_intrinsic(name).expect(name).intrinsic.clone();
        intrinsic.name = "unrelated_surface_name";
        assert_eq!(intrinsic.call_bound(), IntrinsicCallBound::Synchronous, "{name}");
        intrinsic.strategy = lookup_intrinsic("drop_in_place").unwrap().intrinsic.strategy.clone();
        assert_eq!(intrinsic.call_bound(), IntrinsicCallBound::Unknown);
    }
}

#[test]
fn moving_heap_storage_does_not_invoke_the_stored_value() {
    for name in [
        "heap_slot_init", "heap_slot_take", "heap_slot_ref", "heap_slot_mut",
        "forget", "cbgr_allocate", "cbgr_deallocate", "cbgr_invalidate",
        "alloc", "alloc_zeroed", "dealloc",
    ] {
        let mut intrinsic = lookup_intrinsic(name).expect(name).intrinsic.clone();
        intrinsic.name = "renamed_operation";
        assert_eq!(intrinsic.call_bound(), IntrinsicCallBound::Synchronous, "{name}");
        intrinsic.strategy = lookup_intrinsic("drop_in_place").unwrap().intrinsic.strategy.clone();
        assert_eq!(intrinsic.call_bound(), IntrinsicCallBound::Unknown);
    }
}

#[test]
fn cbgr_block_allocation_excludes_suspension() {
    for name in ["cbgr_alloc", "cbgr_alloc_zeroed"] {
        let mut operation = lookup_intrinsic(name).unwrap().intrinsic.clone();
        operation.name = "other_surface_name";
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Synchronous);
        operation.strategy = lookup_intrinsic("drop_in_place").unwrap().intrinsic.strategy.clone();
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Unknown);
    }
}

#[test]
fn list_storage_operations_exclude_suspension_without_certifying_element_cleanup() {
    for name in ["null_ptr", "null_ptr_mut"] {
        assert_eq!(lookup_intrinsic(name).unwrap().intrinsic.call_bound(), IntrinsicCallBound::Pure);
    }
    for name in [
        "list_storage_stride", "list_storage_read", "list_storage_write", "list_storage_resize",
        "list_storage_empty_like",
    ] {
        let mut operation = lookup_intrinsic(name).unwrap().intrinsic.clone();
        operation.name = "unrelated_surface_name";
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Synchronous, "{name}");
        operation.strategy = lookup_intrinsic("drop_in_place").unwrap().intrinsic.strategy.clone();
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Unknown);
    }
}

#[test]
fn text_storage_operations_complete_on_the_calling_stack() {
    for name in ["text_adopt_owned", "text_release_storage", "text_try_zero_owned", "text_append_reserved"] {
        let mut operation = lookup_intrinsic(name).unwrap().intrinsic.clone();
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Synchronous, "{name}");
        operation.strategy = lookup_intrinsic("drop_in_place").unwrap().intrinsic.strategy.clone();
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Unknown);
    }
}

#[test]
fn recording_and_replaying_a_tape_exclude_suspension() {
    for name in ["GRAD_BEGIN", "GRAD_END", "GRAD_BACKWARD"] {
        let operation = lookup_intrinsic(name).unwrap().intrinsic;
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Synchronous, "{name}");
    }
    for name in ["GRAD_CUSTOM", "GRAD_CHECKPOINT"] {
        let operation = lookup_intrinsic(name).unwrap().intrinsic;
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Unknown, "{name}");
    }
}

#[test]
fn pointer_address_operations_exclude_suspension_without_certifying_the_pointee() {
    for name in [
        "ptr_offset", "ptr_offset_mut", "ptr_add", "ptr_sub", "ptr_is_null", "intrinsic_ptr_is_null",
    ] {
        let operation = &lookup_intrinsic(name).unwrap().intrinsic;
        assert_eq!(
            operation.call_bound(),
            IntrinsicCallBound::Synchronous,
            "{name}"
        );
    }
    assert_eq!(
        lookup_intrinsic("drop_in_place")
            .unwrap()
            .intrinsic
            .call_bound(),
        IntrinsicCallBound::Unknown
    );
}

#[test]
fn syscall_shape_comes_from_the_registered_mode() {
    use verum_vbc::{intrinsics::registry::OpcodeType::Scalar, types::TypeId};

    for mode in 0..=6 {
        let name = format!("syscall{mode}");
        let mut operation = lookup_intrinsic(&name).unwrap().intrinsic.clone();
        operation.name = "renamed_operation";
        let (words, result) = operation.raw_syscall_signature().unwrap();
        assert_eq!(words.len(), mode + 1);
        assert!(words.iter().all(|word| matches!(word, Scalar(TypeId::INT))));
        assert!(matches!(result, Scalar(TypeId::INT)));
        operation.param_count -= 1;
        assert!(operation.raw_syscall_signature().is_none());
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Unknown);
        operation.param_count += 1;
        operation.return_count = 0;
        assert!(operation.raw_syscall_signature().is_none());
        assert_eq!(operation.call_bound(), IntrinsicCallBound::Unknown);
    }
}

#[test]
fn slice_pointer_and_linux_syscalls_exclude_suspension_only_for_valid_arities() {
    use verum_vbc::instruction::Opcode;

    for name in [
        "slice_as_ptr",
        "slice_as_mut_ptr",
        "syscall0",
        "syscall1",
        "syscall2",
        "syscall3",
        "syscall4",
        "syscall5",
        "syscall6",
    ] {
        let mut op = lookup_intrinsic(name).expect(name).intrinsic.clone();
        assert_eq!(op.call_bound(), IntrinsicCallBound::Synchronous, "{name}");
        op.name = "renamed_sync_operation";
        assert_eq!(op.call_bound(), IntrinsicCallBound::Synchronous, "{name}");
        op.strategy = CodegenStrategy::RuntimeCall;
        assert_eq!(op.call_bound(), IntrinsicCallBound::Unknown, "{name}");
    }

    // Negative control: invalid Linux syscall mode (> 6) must not claim Synchronous.
    let mut bad_syscall = lookup_intrinsic("syscall6").unwrap().intrinsic.clone();
    bad_syscall.strategy = CodegenStrategy::OpcodeWithMode(Opcode::SyscallLinux, 7);
    assert_eq!(bad_syscall.call_bound(), IntrinsicCallBound::Unknown);
}

#[test]
fn tensor_storage_contract_requires_the_audited_lowering_and_operand_layout() {
    use verum_vbc::instruction::TensorSubOpcode;

    for name in [
        "TENSOR_FROM_SLICE_USIZE",
        "TENSOR_RESHAPE",
        "TENSOR_STORAGE_RANK",
        "TENSOR_STORAGE_DTYPE",
        "TENSOR_STORAGE_EXTENT",
        "TENSOR_STORAGE_STRIDE",
        "TENSOR_STORAGE_GENERATION",
        "TENSOR_STORAGE_BYTES",
        "TENSOR_STORAGE_OWNERS",
        "TENSOR_DATA_PTR_CONST",
        "TENSOR_DATA_PTR",
    ] {
        let mut op = lookup_intrinsic(name).expect(name).intrinsic.clone();
        assert_eq!(op.call_bound(), IntrinsicCallBound::Synchronous, "{name}");
        op.name = "renamed_storage_operation";
        op.hints = &[];
        assert_eq!(op.call_bound(), IntrinsicCallBound::Synchronous, "{name}");
        op.param_count += 1;
        assert_eq!(op.call_bound(), IntrinsicCallBound::Unknown, "{name}");
        op.param_count -= 1;
        op.return_count = 0;
        assert_eq!(op.call_bound(), IntrinsicCallBound::Unknown, "{name}");
        op.return_count = 1;
        op.name = name;
        op.strategy = CodegenStrategy::RuntimeCall;
        assert_eq!(op.call_bound(), IntrinsicCallBound::Unknown, "{name}");
    }

    let mut op = lookup_intrinsic("TENSOR_STORAGE_RANK").unwrap().intrinsic.clone();
    op.strategy = CodegenStrategy::TensorExtendedOpcodeWithMode(TensorSubOpcode::StorageGeometry, u8::MAX);
    assert_eq!(op.call_bound(), IntrinsicCallBound::Unknown);
    op.strategy = CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::StorageGeometry);
    assert_eq!(op.call_bound(), IntrinsicCallBound::Unknown);
    op.strategy = CodegenStrategy::TensorExtendedOpcode(TensorSubOpcode::TransposeFromArgs);
    assert_eq!(op.call_bound(), IntrinsicCallBound::Unknown);
}

#[test]
fn tensor_storage_replay_checks_the_whole_operand_envelope() {
    use verum_vbc::instruction::{TensorGeometryField as Field, TensorSubOpcode as Op};
    use verum_vbc::intrinsics::registry::synchronous_tensor_storage as checked;

    for (op, bytes) in [
        (Op::TensorFromSliceUsize, &[1, 0][..]),
        (Op::ReshapeFromArgs, &[2, 0, 1]),
        (Op::StorageGeometry, &[1, Field::Rank as u8, 0]),
        (Op::StorageGeometry, &[2, Field::Stride as u8, 0, 1]),
    ] {
        let code = op as u8;
        assert!(checked(code, bytes, 3));
        assert!(!checked(code, &bytes[..bytes.len() - 1], 3));
        assert!(!checked(code, bytes, u16::from(bytes[0])));
        let mut trailing = verum_common::List::from(bytes);
        trailing.push(0);
        assert!(!checked(code, &trailing, 3));
    }
    let geometry = Op::StorageGeometry as u8;
    assert!(!checked(geometry, &[1, u8::MAX, 0], 3));
    assert!(!checked(geometry, &[1, Field::Extent as u8, 0, 3], 3));
    assert!(!checked(geometry, &[0x80, 1, Field::Rank as u8, 0], 3));
    assert!(!checked(Op::TensorFromSliceUsize as u8, &[1, 0x80, 0], 3));
    assert!(checked(Op::ReshapeFromArgs as u8, &[0x80, 128, 0, 1], 129));
    assert!(!checked(Op::ReshapeFromArgs as u8, &[0x80, 128, 0, 1], 128));
    assert!(!checked(Op::TransposeFromArgs as u8, &[1, 0], 3));
}
