use super::{AddrSet, AddrTable};
use verum_common::OrderedMap;

#[test]
fn addr_table_handles_zero_max_page_aligned_and_heavy_churn() {
    let mut tbl: AddrTable<usize, u64> = AddrTable::new();
    let mut ref_map: OrderedMap<usize, u64> = OrderedMap::new();

    assert!(tbl.is_empty());
    assert_eq!(tbl.get(&0), None);
    assert_eq!(tbl.remove(&0), None);

    // Edge keys: 0, usize::MAX, 16KiB page-aligned addresses, 8-byte aligned pointers.
    let edges = [
        0usize,
        usize::MAX,
        usize::MAX - 1,
        0x1000_0000,
        0x1000_4000,
        0x1000_8000,
        0x1000_C000,
        0x1000_0018,
        0x1000_0030,
    ];
    for (i, &k) in edges.iter().enumerate() {
        let v = (i as u64 + 1) * 100;
        assert_eq!(tbl.insert(k, v), ref_map.insert(k, v));
    }
    for &k in &edges {
        assert_eq!(tbl.get(&k), ref_map.get(&k));
        assert!(tbl.contains_key(&k));
    }
    // Overwrite and mutate in place.
    assert_eq!(tbl.insert(0, 999), ref_map.insert(0, 999));
    *tbl.get_mut(&0).unwrap() += 1;
    *ref_map.get_mut(&0).unwrap() += 1;
    assert_eq!(tbl.get(&0), Some(&1000));

    // Heavy deterministic churn testing backward-shift deletion across wrap-around.
    let mut rng: u64 = 0x5EED_CAFE_BABE_1234;
    let mut next_u64 = || {
        rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        rng
    };
    let mut key_pool: [usize; 512] = [0; 512];
    for (i, slot) in key_pool.iter_mut().enumerate() {
        *slot = if i % 3 == 0 {
            (0x1_0000_0000usize).wrapping_add(i * 16384)
        } else if i % 3 == 1 {
            (0x2_0000_0000usize).wrapping_add(i * 24)
        } else {
            i
        };
    }

    for step in 0..40_000u64 {
        let k = key_pool[(next_u64() as usize) % key_pool.len()];
        match next_u64() % 5 {
            0 | 1 => {
                assert_eq!(tbl.insert(k, step), ref_map.insert(k, step));
            }
            2 | 3 => {
                assert_eq!(tbl.remove(&k), ref_map.remove(&k));
            }
            _ => {
                assert_eq!(tbl.get(&k), ref_map.get(&k));
            }
        }
        assert_eq!(tbl.len(), ref_map.len());
    }

    // Verify exact final contents & iteration.
    for (&k, &v) in &ref_map {
        assert_eq!(tbl.get(&k), Some(&v));
    }
    let mut seen = 0usize;
    for (&k, &v) in &tbl {
        assert_eq!(ref_map.get(&k), Some(&v));
        seen += 1;
    }
    assert_eq!(seen, ref_map.len());

    tbl.clear();
    assert!(tbl.is_empty());
    assert_eq!(tbl.len(), 0);
    for &k in &key_pool {
        assert_eq!(tbl.get(&k), None);
    }
    // Re-insert after clear works cleanly.
    assert_eq!(tbl.insert(0x4000, 77), None);
    assert_eq!(tbl.get(&0x4000), Some(&77));
}

#[test]
fn addr_table_u64_tickets_and_get_or_insert_default() {
    let mut tickets: AddrTable<u64, u32> = AddrTable::new();
    for id in 1..=2000u64 {
        *tickets.get_or_insert_default(id) += id as u32;
    }
    assert_eq!(tickets.len(), 2000);
    for id in (1..=2000u64).step_by(2) {
        assert_eq!(tickets.remove(&id), Some(id as u32));
    }
    assert_eq!(tickets.len(), 1000);
    for id in 1..=2000u64 {
        if id % 2 == 0 {
            assert_eq!(tickets.get(&id), Some(&(id as u32)));
        } else {
            assert_eq!(tickets.get(&id), None);
        }
    }
}

#[test]
fn addr_set_empty_fast_path_clone_eq_and_churn() {
    let mut set = AddrSet::new();
    assert!(set.is_empty());
    assert_eq!(set.len(), 0);
    assert!(!set.contains(&0));
    assert!(!set.remove(&0));
    assert_eq!(set.iter().count(), 0);

    let addrs = [0usize, 0x1000, 0x1000_0020, 0x7FFF_FFFF_FFE0, usize::MAX];
    for &addr in &addrs {
        assert!(set.insert(addr));
        assert!(!set.insert(addr));
        assert!(set.contains(&addr));
    }
    assert_eq!(set.len(), addrs.len());

    let cloned = set.clone();
    assert_eq!(set, cloned);

    assert!(set.remove(&0x1000));
    assert!(!set.remove(&0x1000));
    assert_ne!(set, cloned);
    assert_eq!(set.len(), addrs.len() - 1);

    let mut collected: verum_common::List<usize> = set.iter().copied().collect();
    collected.sort_unstable();
    assert_eq!(
        collected.as_slice(),
        &[0usize, 0x1000_0020, 0x7FFF_FFFF_FFE0, usize::MAX]
    );

    set.clear();
    assert!(set.is_empty());
    assert_eq!(set.len(), 0);
    assert!(!set.contains(&0));
    assert!(set.insert(0x2000));
    assert!(set.contains(&0x2000));
}

#[test]
fn addr_table_and_set_with_capacity_preserve_semantics_without_rehash() {
    let empty_set = AddrSet::with_capacity(0);
    assert!(empty_set.is_empty());
    assert!(!empty_set.contains(&0));

    let mut set = AddrSet::with_capacity(1024);
    assert!(set.is_empty());
    for i in 0..1024usize {
        let addr = 0x1000_0000usize + i * 32;
        assert!(set.insert(addr));
        assert!(!set.insert(addr));
    }
    assert_eq!(set.len(), 1024);
    for i in 0..1024usize {
        let addr = 0x1000_0000usize + i * 32;
        assert!(set.contains(&addr));
    }
    for i in (0..1024usize).step_by(2) {
        let addr = 0x1000_0000usize + i * 32;
        assert!(set.remove(&addr));
        assert!(!set.remove(&addr));
    }
    assert_eq!(set.len(), 512);
    for i in 0..1024usize {
        let addr = 0x1000_0000usize + i * 32;
        assert_eq!(set.contains(&addr), i % 2 == 1);
    }

    let mut table: AddrTable<usize, usize> = AddrTable::with_capacity(256);
    for i in 0..256usize {
        assert_eq!(table.insert(i * 16 + 8, i), None);
    }
    assert_eq!(table.len(), 256);
    for i in 0..256usize {
        assert_eq!(table.get(&(i * 16 + 8)), Some(&i));
    }
}
