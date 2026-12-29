use super::storage_operands;

#[test]
fn last_reader_only_shared_views_and_no_physical_exports() {
    use crate::{
        TypeId, Value,
        interpreter::heap::{Heap, ProjectionEncoding},
        value::Capabilities,
    };
    let mut heap = Heap::new();
    let backing = heap.alloc_array(TypeId::LIST, 1).unwrap();
    let pointer = Value::from_ptr(backing.as_ptr());
    let owner = heap
        .alloc_with_init(TypeId::LIST, 24, |bytes| {
            for (slot, value) in
                bytes
                    .chunks_exact_mut(8)
                    .zip([Value::from_i64(1), Value::from_i64(1), pointer])
            {
                slot.copy_from_slice(&value.to_bits().to_ne_bytes());
            }
        })
        .unwrap()
        .as_ptr()
        .addr();
    let storage = backing.as_ptr().addr();
    let stamp = heap.projection_export_stamp().unwrap();
    let view = heap
        .project_sequence(
            owner,
            2,
            pointer,
            backing.data_ptr(),
            None,
            1,
            ProjectionEncoding::Value,
            Capabilities::READ_ONLY,
        )
        .unwrap();
    let slot = heap
        .project_sequence_element(view, 0, Capabilities::READ_ONLY)
        .unwrap();
    assert!(heap.only_shared_sequence_views(owner, storage));
    assert!(!heap.only_shared_sequence_views(owner, owner));
    assert_eq!(heap.projection_export_stamp(), Some(stamp));
    assert!(heap.thin_ref(slot).is_ok());
    assert_eq!(heap.projection_export_stamp(), Some(stamp + 1));
    assert!(heap.projection_address(slot).unwrap().is_some());
    assert!(heap.array_copy_view(view).unwrap().is_some());
    assert!(
        heap.projection_storage(slot, Capabilities::READ)
            .unwrap()
            .is_some()
    );
    assert_eq!(heap.projection_export_stamp(), Some(stamp + 4));
    heap.promote_exclusive_reference(slot).unwrap();
    assert!(!heap.only_shared_sequence_views(owner, storage));
    heap.revoke_projections(owner);
    assert!(heap.projection_address(slot).is_err());
    assert_eq!(heap.projection_export_stamp(), Some(stamp + 4));
    heap.project_object_field(owner, 0, Capabilities::READ_ONLY)
        .unwrap();
    assert!(!heap.only_shared_sequence_views(owner, storage));
    heap.revoke_projections(owner);
    heap.export_value_array(owner, backing.data_ptr().addr(), 8);
    assert!(!heap.only_shared_sequence_views(owner, storage));
}

#[test]
fn storage_leaf_requires_three_registers_and_an_exclusive_owner() {
    let owner = 1u64 | 1u64 << 5;
    for operands in [[2, 0, 1], [3, 5, 4]] {
        assert_eq!(storage_operands(&operands, 6, owner), Some(()));
    }
    for operands in [
        &[][..],
        &[2, 0],
        &[2, 0, 0x80],
        &[2, 0, 1, 3],
        &[6, 0, 1],
        &[2, 6, 1],
        &[2, 0, 6],
        &[2, 0x80, 128, 1],
        &[2, 3, 1],
        &[5, 0, 1],
        &[2, 0, 5],
    ] {
        assert_eq!(storage_operands(operands, 6, owner), None, "{operands:?}");
    }
}
