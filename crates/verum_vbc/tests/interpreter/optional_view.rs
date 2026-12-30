//! A zero-trip copy and a live alias both require an unchanged physical slot.
use super::{Allocation, Issue, Value, Window, heap::Heap};
use crate::interpreter::registers::{GEN_INITIAL, GEN_MAX};

#[test]
fn optional_copy_requires_the_issued_origin_and_unchanged_generation() {
    let mut heap = Heap::new();
    let mut window = Window::default();
    let stamp = (8, 2);
    let mut issue = |pc| {
        let object = heap.alloc_byte_literal(b"ok").unwrap();
        window.issued.push(Issue {
            pc,
            descriptor: Allocation::issued(&object),
            bytes: object.size() as usize,
            ptr: object.data_ptr().wrapping_add(16).addr(),
            len: 2,
        });
        Value::from_ptr(object.as_ptr())
    };
    let first = issue(13);
    let second = issue(27);
    assert!(window.accepts_optional(13, first, stamp, stamp));
    assert!(window.accepts_optional(27, second, stamp, stamp));
    assert!(window.accepts_optional(31, Value::unit(), stamp, stamp));
    assert!(!window.accepts_optional(31, first, stamp, stamp));
    assert!(!window.accepts_optional(13, second, stamp, stamp));
    assert!(!window.accepts_optional(13, Value::from_i64(0), stamp, stamp));
    for value in [first, Value::unit()] {
        assert!(!window.accepts_optional(13, value, stamp, (9, 2)));
        assert!(!window.accepts_optional(13, value, stamp, (8, 3)));
        assert!(!window.accepts_optional(13, value, (GEN_MAX, 2), (GEN_INITIAL, 3)));
    }
    // Same PC on the next invocation, a different physical allocation.
    let mut replacement = window.issued.pop().unwrap();
    window.clear();
    assert!(!window.accepts_optional(13, first, stamp, stamp));
    replacement.pc = 13;
    window.issued.push(replacement);
    assert!(!window.accepts_optional(13, first, stamp, stamp));
    assert!(window.accepts_optional(13, second, stamp, stamp));
}
