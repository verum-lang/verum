use super::BridgeExtents;
use verum_common::OrderedMap;

#[test]
fn cached_bounds_follow_replacement_removal_and_address_reuse() {
    let mut m = BridgeExtents::default();
    m.insert(64, 16);
    let saved = m.clone();
    for _ in 0..2 {
        assert_eq!(m.containing(63), None);
        assert_eq!(m.containing(64), Some((64, 16)));
        assert_eq!(m.containing(79), Some((64, 16)));
        assert_eq!(m.containing(80), None);
    }
    assert_eq!(m.insert(64, 8), Some(16));
    assert_eq!(m.containing(79), None);
    m.insert(72, 9);
    assert_eq!(m.containing(80), Some((72, 9)));
    assert_eq!(m.remove(&72), Some(9));
    assert_eq!(m.containing(80), None);
    m.clear();
    m.insert(96, 4);
    assert_eq!(m.containing(64), None);
    m.insert(64, 0);
    assert_eq!(m.containing(64), None);
    m.insert(64, 16);
    assert_eq!(m.containing(79), Some((64, 16)));
    m.remove(&96);
    assert_eq!(m, saved);
}

#[test]
fn arbitrary_interleavings_match_the_ordered_index() {
    let mut map = BridgeExtents::default();
    let mut expected = OrderedMap::new();
    for i in 0..257usize {
        let base = (i % 19) * 8;
        let size = i % 23;
        match i % 23 {
            0 => {
                map.clear();
                expected.clear();
            }
            1..=5 => assert_eq!(map.remove(&base), expected.remove(&base)),
            _ => assert_eq!(map.insert(base, size), expected.insert(base, size)),
        }
        for p in (0..162).chain([0, usize::MAX]) {
            let reference = expected
                .iter()
                .filter(|(k, _)| **k <= p)
                .max_by_key(|(k, _)| **k)
                .and_then(|(&k, &n)| (p - k < n).then_some((k, n)));
            for _ in 0..2 {
                assert_eq!(map.containing(p), reference);
            }
        }
    }
    map.insert(usize::MAX - 7, 8);
    assert_eq!(map.containing(usize::MAX), Some((usize::MAX - 7, 8)));
    map.insert(usize::MAX, 0);
    assert_eq!(map.containing(usize::MAX), None);
}
