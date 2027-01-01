//! Verification tests for T6976 runtime hot-path optimizations:
//! - Division-free 21-class slab reciprocal lookup in `heap/pages.rs`
//! - Branchless CLZ `SmallString` length extraction in `value.rs`
//! - Empty `cbgr_mutable_ptrs` fast-path guards in `cbgr_helpers.rs`, `text_storage.rs`,
//!   and `string_helpers.rs`

use verum_vbc::interpreter::Heap;
use verum_vbc::types::TypeId;
use verum_vbc::value::Value;

#[test]
fn small_string_clz_matches_all_lengths_and_utf8() {
    let cases = [
        "",
        "a",
        "ab",
        "abc",
        "abcd",
        "abcde",
        "abcdef",
        "é",
        "αβγ",
        "🚀",
        "🚀a",
        "### ",
        "```",
        "~~~",
    ];
    for s in cases {
        let v = Value::from_small_string(s).expect("must encode as SmallString");
        let ss = v.as_small_string();
        assert_eq!(ss.as_str(), s, "mismatch for {s:?}");
        assert_eq!(ss.as_bytes(), s.as_bytes(), "bytes mismatch for {s:?}");
        assert_eq!(ss.len(), s.len(), "len mismatch for {s:?}");
    }
    assert!(Value::from_small_string("abcdefg").is_none());
    assert!(Value::from_small_string("a\0b").is_none());
}

#[test]
fn slab_reciprocal_lookup_exact_across_all_21_classes_and_boundaries() {
    let mut heap = Heap::new();
    let payload_sizes = [
        0usize, 1, 7, 8, 9, 15, 16, 24, 32, 40, 48, 56, 64, 65, 80, 96, 112, 128, 129, 160,
        192, 224, 256, 257, 320, 384, 448, 512, 513, 1024,
    ];
    let mut live = Vec::new();
    for &sz in &payload_sizes {
        for _ in 0..8 {
            let obj = heap.alloc(TypeId::BYTE, sz).expect("alloc must succeed");
            live.push((obj, sz));
        }
    }
    // Every live object must resolve at exact header AND exact first data byte,
    // while unaligned / interior addresses must never resolve as exact headers.
    for (obj, sz) in &live {
        let sz = *sz;
        let hdr = obj.as_ptr();
        assert!(heap.contains(hdr), "exact header missing for size {sz}");
        let data = obj.data_ptr();
        let resolved = heap
            .get_object(data)
            .expect("get_object(data_ptr) must resolve live object");
        assert_eq!(resolved.as_ptr(), hdr);
        assert_eq!(resolved.size() as usize, sz, "logical extent drift for size {sz}");
        // Unaligned interior byte must never be accepted as header.
        let unaligned = hdr.cast::<u8>().wrapping_add(1).cast();
        assert!(!heap.contains(unaligned));
        if sz >= 16 {
            // Aligned interior payload byte (hdr + 24 + 8 = hdr + 32) is NOT a header
            // for classes with stride > 32 (all sz >= 16 have stride >= 40).
            let interior = data.wrapping_add(8).cast();
            assert!(
                !heap.contains(interior),
                "aligned interior mistakenly accepted for size {sz}"
            );
        }
    }
    // Free every second object and verify freed slots reject while survivors stay exact.
    let mut survivors = Vec::new();
    for (i, (obj, sz)) in live.into_iter().enumerate() {
        if i % 2 == 0 {
            let hdr = obj.as_ptr();
            let data = obj.data_ptr();
            // SAFETY: `obj` was allocated from `heap` and is freed once here.
            unsafe { heap.free(obj) };
            assert!(!heap.contains(hdr), "freed slot still live for size {sz}");
            assert!(heap.get_object(data).is_none());
        } else {
            survivors.push((obj, sz));
        }
    }
    for (obj, sz) in survivors {
        assert!(heap.contains(obj.as_ptr()), "survivor missing for size {sz}");
        let resolved = heap.get_object(obj.data_ptr()).expect("survivor object");
        assert_eq!(resolved.size() as usize, sz);
        // SAFETY: `obj` is a live survivor allocated from `heap` and freed once here.
        unsafe { heap.free(obj) };
    }
    assert_eq!(heap.object_count(), 0);
}
