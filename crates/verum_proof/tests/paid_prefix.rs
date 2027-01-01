use verum_proof::{
    paid_prefix::{Failure::*, Plan, Window, freeze},
    paid_suffix::Span,
};

const fn s(start: usize, end: usize) -> Span {
    Span { start, end }
}

#[test]
fn first_delimiter_decides_before_the_reply_and_cannot_be_replaced() {
    let idle = Plan {
        owner: "z",
        prefix: "A. Note.",
        boundary: 8,
    };
    let live = Plan {
        prefix: "A! Note.",
        ..idle
    };
    let a = idle.pin().unwrap();
    let b = live.pin().unwrap();
    assert_ne!(a, b);
    let x = Window {
        query: s(3, 7),
        delimiter: 7,
        mark: b'.',
        first_stop: Some(1),
        available_rows: 0,
        repeat_of: None,
    };
    let y = Window {
        first_stop: None,
        available_rows: 1,
        ..x
    };
    let before = freeze(idle, a, true, &[x]).unwrap();
    let other = freeze(live, b, true, &[y]).unwrap();
    assert_eq!(freeze(live, a, true, &[y]).unwrap_err(), Approval);
    assert_eq!(freeze(live, b, true, &[x]).unwrap_err(), Mismatch(0));
    for document in ["A. Note.", "A. Note. A!", "A. Note. A. Note.", "A. Note.😀"] {
        assert_eq!(before.check_prefix("z", document, 8), Ok(()));
        assert_eq!(before.source_rows(0), Some(0));
        assert_eq!(before.source_rows(1), None);
    }
    assert_eq!(other.source_rows(0), Some(1));
    assert_eq!(other.source_rows(usize::MAX), None);
    assert_eq!(other.check_prefix("z", "A! Note. A!", 8), Ok(()));
    assert_eq!(before.check_prefix("z", "A! Note. A!", 8), Err(Prefix));
    assert_eq!(before.check_prefix("z", "A. Note. A!", 9), Err(Boundary));
    assert_eq!(before.check_prefix("x", "A. Note. A!", 8), Err(Owner));
}

#[test]
fn empty_repeats_are_mandatory_and_do_not_hide_the_next_nonempty_site() {
    let prefix = "G H key. Who key? G. G. Which key?";
    let p = Plan {
        owner: "p0",
        prefix,
        boundary: prefix.len(),
    };
    let pin = p.pin().unwrap();
    let a = Window {
        query: s(9, 16),
        delimiter: 16,
        mark: b'?',
        first_stop: None,
        available_rows: 1,
        repeat_of: None,
    };
    let b = Window {
        query: s(18, 19),
        delimiter: 19,
        mark: b'.',
        first_stop: Some(7),
        available_rows: 0,
        repeat_of: None,
    };
    let c = Window {
        query: s(21, 22),
        delimiter: 22,
        repeat_of: Some(b.query),
        ..b
    };
    let d = Window {
        query: s(24, 33),
        delimiter: 33,
        first_stop: Some(16),
        ..a
    };
    let closed = freeze(p, pin, true, &[a, b, c, d]).unwrap();
    assert_eq!(closed.windows(), 4);
    assert_eq!(
        [0, 1, 2, 3, 4].map(|i| closed.source_rows(i)),
        [Some(1), Some(0), Some(0), Some(1), None]
    );
    assert_eq!(freeze(p, pin, false, &[a, b, c, d]).unwrap_err(), Open);
    assert_eq!(freeze(p, pin, true, &[a, b]).unwrap_err(), Missing(2));
    assert_eq!(freeze(p, pin, true, &[a, b, d]).unwrap_err(), Mismatch(2));
    assert_eq!(
        freeze(p, pin, true, &[a, c, b, d]).unwrap_err(),
        Mismatch(1)
    );
    assert_eq!(
        freeze(p, pin, true, &[a, b, c, d, c]).unwrap_err(),
        Extra(4)
    );
    assert_eq!(
        freeze(
            p,
            pin,
            true,
            &[
                a,
                b,
                Window {
                    repeat_of: None,
                    ..c
                },
                d
            ]
        )
        .unwrap_err(),
        Mismatch(2)
    );
    assert_eq!(
        freeze(
            p,
            pin,
            true,
            &[
                a,
                b,
                c,
                Window {
                    available_rows: 0,
                    ..d
                }
            ]
        )
        .unwrap_err(),
        Mismatch(3)
    );
    assert_eq!(freeze(p, pin, true, &[a; 128]).unwrap_err(), Limit);
}

#[test]
fn last_admitted_window_and_limits_are_distinct_from_an_empty_source() {
    let text = "A.".repeat(128);
    let p = Plan {
        owner: "p",
        prefix: &text,
        boundary: text.len(),
    };
    let claims: [Window; 127] = std::array::from_fn(|i| {
        let start = (i + 1) * 2;
        Window {
            query: s(start, start + 1),
            delimiter: start + 1,
            mark: b'.',
            first_stop: Some(1),
            available_rows: 0,
            repeat_of: (i != 0).then_some(s(2, 3)),
        }
    });
    let frozen = freeze(p, p.pin().unwrap(), true, &claims).unwrap();
    assert_eq!(frozen.source_rows(126), Some(0));
    assert_eq!(frozen.source_rows(127), None);
    let long = "A.".repeat(129);
    let excess = Plan {
        prefix: &long,
        boundary: long.len(),
        ..p
    };
    assert_eq!(
        freeze(excess, excess.pin().unwrap(), true, &claims).unwrap_err(),
        Limit
    );
    let mixed = Plan {
        prefix: "A. ñ?",
        boundary: 6,
        ..p
    };
    assert_eq!(mixed.pin(), Err(Unsupported));
}
