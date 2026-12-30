use super::*;

#[test]
fn a_slot_collision_never_merges_physical_registers() {
    let mut layout = FrameSlots::new(Reg::MAX + 1).unwrap();
    let mut bits = 0u64;
    for i in 0..64u16 {
        let r = Reg(63 + i * 64);
        let bit = layout.insert(r).unwrap();
        assert_eq!(bits & bit, 0);
        assert_eq!(layout.insert(r), Some(bit));
        assert_eq!(layout.physical(layout.lane(r).unwrap()), r);
        bits |= bit;
        assert_eq!(bits.count_ones(), u32::from(i + 1));
        assert!(!layout.set(bits).contains(Reg(r.0 + 64)));
    }
    assert_eq!(layout.insert(Reg(63 + 64 * 64)), None);
    assert_eq!(layout.insert(Reg(63)), Some(1u64 << 63));
    assert!(layout.set(bits).contains(Reg(63 + 63 * 64)));
    assert_eq!(FrameSlots::new(64).unwrap().insert(Reg(64)), None);
    assert!(FrameSlots::new(Reg::MAX + 2).is_none());
    let mut wide = FrameSlots::new(Reg::MAX + 1).unwrap();
    let last = Reg(Reg::MAX);
    let high = wide.insert(last).unwrap();
    assert!(wide.set(high).contains(last));
    assert!(!wide.set(high).contains(Reg(63)));
}
