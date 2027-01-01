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

// Each possible source has its own address. Enumerate the admissible rows
// directly, without parsing either the registered text or a future reply.
#[test]
fn every_prior_position_is_fixed_before_a_reply_even_with_repeated_spelling() {
    for code in 0usize..1024 {
        let marks: [u8; 5] = std::array::from_fn(|i| b".!?;"[(code >> (2 * i)) & 3]);
        let [a, b, c, d, q] = marks.map(char::from);
        let prefix = format!("A{a} a{b} a{c} a{d} Note{q}");
        let p = Plan {
            owner: "registered",
            prefix: &prefix,
            boundary: prefix.len(),
        };
        let pin = p.pin().unwrap();
        let windows: [Window; 4] = std::array::from_fn(|index| {
            let row = index + 1;
            // A source row is eligible only if no matching mark has closed
            // a row at or before it. This includes the source's own mark.
            let n = (0..row)
                .filter(|&i| !marks[..=i].contains(&marks[row]))
                .count();
            let delimiter = if row == 4 { 16 } else { 3 * row + 1 };
            let repeat_of = if row < 4 && n == 0 {
                (1..row)
                    .find(|&i| marks[i] == marks[row])
                    .map(|i| s(3 * i, 3 * i + 1))
            } else {
                None
            };
            Window {
                query: s(3 * row, delimiter),
                delimiter,
                mark: marks[row],
                first_stop: (n < row).then_some(3 * n + 1),
                available_rows: n,
                repeat_of,
            }
        });
        let frozen = freeze(p, pin, true, &windows).unwrap();
        assert_eq!(frozen.windows(), 4);
        for (i, w) in windows.iter().enumerate() {
            assert_eq!(frozen.source_rows(i), Some(w.available_rows));
        }
        let n = frozen.source_rows(3).unwrap();
        let mut false_count = windows;
        false_count[3].available_rows = if n == 0 { 1 } else { 0 };
        assert_eq!(freeze(p, pin, true, &false_count).unwrap_err(), Mismatch(3));

        // Only '?' has a one-word domain profile. It must see every
        // physical copy before the first stop, including equal signals.
        if q == '?' {
            check_question_inventory(p, n);
        }
        for suffix in ["", " A!", " a. a? Note. A!", "😀 A?"] {
            let document = format!("{prefix}{suffix}");
            frozen.check_prefix(p.owner, &document, p.boundary).unwrap();
            assert_eq!(frozen.source_rows(3), Some(n));
            assert_eq!(frozen.source_rows(4), None);
        }
    }
}

fn check_question_inventory(p: Plan<'_>, n: usize) {
    use verum_proof::{
        paid_domain::{self as domain, Failure, Registration, Support},
        paid_prior::Prediction,
        paid_readers::Candidate,
        paid_suffix::{Context, Frame},
    };
    const SIGNAL: &str = r#"["a"]"#;
    let context = Context {
        owner: p.owner,
        probe: "probe",
        pin: "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
        fact: &p.prefix[..11],
        question: &p.prefix[12..],
        question_start: 12,
        synthesize: false,
    };
    // Enumerate every subset of four original positions and one proposed
    // out-of-prefix position. No future word enters the registration.
    for mask in 0usize..32 {
        let site = |start| Candidate {
            address: s(start, start + 1),
            signal: SIGNAL,
        };
        let mut copies = [site(0); 5];
        let mut count = 0;
        for (bit, start) in [0, 3, 6, 9, p.boundary + 1].into_iter().enumerate() {
            if mask & (1 << bit) != 0 {
                copies[count] = site(start);
                count += 1;
            }
        }
        let registered = Registration {
            context,
            // A stopped row is excluded from its first byte. With no
            // earlier '?' the boundary is the entire raw fact field.
            prefix_end: if n == 4 { context.fact.len() } else { n * 3 },
            expected: Frame {
                before: " ",
                after: "!",
            },
            copies: &copies[..count],
            predictions: &[Prediction {
                id: "copy",
                signal: SIGNAL,
            }],
            support: &[Support {
                id: "copy",
                sites: &[s(0, 1)],
            }],
        };
        let expected = if mask != (1usize << n) - 1 {
            Err(Failure::Inventory)
        } else if n == 0 {
            // The exact empty inventory admits no prediction support.
            Err(Failure::Support(0))
        } else {
            Ok(())
        };
        assert_eq!(
            domain::freeze(registered).map(|_| ()),
            expected,
            "{} {mask}",
            p.prefix
        );
    }
}
