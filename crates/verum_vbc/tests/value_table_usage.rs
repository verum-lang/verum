//! Snapshotting must neither create guest handles nor invalidate existing ones.
use verum_vbc::value::{Capabilities, FatRef, ThinRef, Value, ValueTableUsage};

#[test]
fn count_each_table_independently_without_resetting_the_thread() {
    let before = ValueTableUsage::current_thread();
    let small = Value::from_i64(17);
    assert_eq!(ValueTableUsage::current_thread(), before);
    let wide = Value::from_i64(i64::MAX);
    let full = Value::from_i128(i128::MIN);
    let mut byte = 1u8;
    let addr = &mut byte as *mut u8;
    let thin = Value::from_thin_ref(ThinRef::new(addr, 1, 0, Capabilities::READ_ONLY));
    let fat = Value::from_fat_ref(FatRef::slice(addr, 1, 0, Capabilities::READ_ONLY, 1));
    let after = ValueTableUsage::current_thread();
    for (start, end, width) in [
        (before.boxed_i64, after.boxed_i64, size_of::<i64>()),
        (
            before.boxed_i128,
            after.boxed_i128,
            size_of::<(u128, bool)>(),
        ),
        (before.thin_refs, after.thin_refs, size_of::<ThinRef>()),
        (before.fat_refs, after.fat_refs, size_of::<FatRef>()),
    ] {
        assert_eq!(end.entries, start.entries + 1);
        assert!(end.capacity_bytes >= end.entries * width);
        assert!(end.capacity_bytes >= start.capacity_bytes);
    }
    assert_eq!(small.try_as_i64(), Some(17));
    assert_eq!(wide.try_as_i64(), Some(i64::MAX));
    assert_eq!(full.as_i128_raw(), i128::MIN as u128);
    assert!(thin.try_as_thin_ref().is_some());
    assert!(fat.try_as_fat_ref().is_some());
    assert_eq!(ValueTableUsage::current_thread(), after);
}
