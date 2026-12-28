use super::projection_length;
use crate::interpreter::heap::ProjectionEncoding;
use crate::{TypeId, Value};
use verum_common::layout::MAX_ALLOCATION_SIZE;

#[test]
fn byte_fold_bounds_use_the_actual_projection_stride() {
    use ProjectionEncoding::{Byte, Packed, Value as Slots};

    // Only the geometry is under test. No allocation or synthetic pointer.
    let slots = MAX_ALLOCATION_SIZE / size_of::<Value>();
    let bytes = MAX_ALLOCATION_SIZE;
    for n in [0, 1, slots, slots + 1, bytes] {
        assert_eq!(projection_length(n, Byte).unwrap(), n);
    }
    assert_eq!(projection_length(slots, Slots).unwrap(), slots);
    assert!(projection_length(slots + 1, Slots).is_err());
    assert!(projection_length(bytes + 1, Byte).is_err());
    assert!(projection_length(usize::MAX, Slots).is_err());
    assert!(projection_length(usize::MAX, Byte).is_err());
    assert!(projection_length(1, Packed(TypeId::U16)).is_err());
}
