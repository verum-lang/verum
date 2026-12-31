use verum_proof::{
    admission::MAX_BYTES,
    one_loss_execution::{Entry, Offer},
    one_loss_source::{self as source, Evidence, Failure as ByteError, Location as Byte, RULE},
    one_loss_utf16::{
        Address::{Loss, Reply},
        Approval,
        Failure::*,
        SCHEMA, check,
    },
};

const ANSWER: Entry<'static> = Entry {
    issued: Offer {
        plan: [1; 32],
        node: 0,
        probe: "p",
        cost: 1,
    },
    observed: Some(r#"["lena"]"#),
};

fn approved<'a>(raw: &[u8], addresses: &'a [verum_proof::one_loss_utf16::Address]) -> Approval<'a> {
    Approval {
        schema: SCHEMA,
        source_blake3: *blake3::hash(raw).as_bytes(),
        rule: RULE,
        addresses,
    }
}

#[test]
fn multibyte_prefix_and_paid_loss_preserve_exact_original_bytes() {
    let raw = "Ж🦀éLenaéRose".as_bytes();
    let units = [
        Reply { start: 4, end: 8 },
        Loss,
        Reply { start: 9, end: 13 },
    ];
    let bytes = [
        Byte::Reply { start: 8, end: 12 },
        Byte::Loss,
        Byte::Reply { start: 14, end: 18 },
    ];
    let expected = approved(raw, &units);
    let evidence = Evidence {
        source: raw,
        rule: RULE,
        locations: &bytes,
    };
    let log = [
        ANSWER,
        Entry {
            observed: None,
            ..ANSWER
        },
        Entry {
            observed: Some(r#"["rose"]"#),
            ..ANSWER
        },
    ];
    assert_eq!(check(expected, evidence, &log).unwrap().as_ref(), &bytes);
    let wrong = [Byte::Reply { start: 4, end: 8 }, bytes[1], bytes[2]];
    assert_eq!(
        check(
            expected,
            Evidence {
                locations: &wrong,
                ..evidence
            },
            &log
        ),
        Err(Projection(ByteError::LocationMismatch(0)))
    );
    assert_eq!(
        check(
            expected,
            Evidence {
                source: "Ж🦀éLENAéRose".as_bytes(),
                ..evidence
            },
            &log
        ),
        Err(Projection(ByteError::SourceMismatch))
    );
    assert_eq!(
        check(
            Approval {
                schema: "verum-one-loss-source/1",
                ..expected
            },
            evidence,
            &log
        ),
        Err(UnsupportedSchema)
    );
}

#[test]
fn neither_endpoint_may_cut_a_surrogate_pair() {
    let raw = "A🦀Lena".as_bytes();
    let evidence = Evidence {
        source: raw,
        rule: RULE,
        locations: &[Byte::Reply { start: 5, end: 9 }],
    };
    for cut in [Reply { start: 2, end: 7 }, Reply { start: 0, end: 2 }] {
        assert_eq!(
            check(approved(raw, &[cut]), evidence, &[ANSWER]),
            Err(SplitSurrogate { turn: 0, unit: 2 })
        );
    }
    assert!(
        check(
            approved(raw, &[Reply { start: 3, end: 7 }]),
            evidence,
            &[ANSWER]
        )
        .is_ok()
    );
}

#[test]
fn reject_empty_reversed_overlapping_and_missing_boundaries() {
    let raw = b"LenaLena";
    let bytes = [
        Byte::Reply { start: 0, end: 4 },
        Byte::Reply { start: 4, end: 8 },
    ];
    let evidence = Evidence {
        source: raw,
        rule: RULE,
        locations: &bytes,
    };
    let first = Reply { start: 0, end: 4 };
    let log = [ANSWER; 2];
    // Touching at one boundary is legal.
    assert!(
        check(
            approved(raw, &[first, Reply { start: 4, end: 8 }]),
            evidence,
            &log
        )
        .is_ok()
    );
    for last in [
        Reply { start: 4, end: 4 },
        Reply { start: 5, end: 4 },
        Reply { start: 3, end: 7 },
        Reply { start: 0, end: 1 },
        Reply {
            start: 4,
            end: usize::MAX,
        },
    ] {
        assert_eq!(
            check(approved(raw, &[first, last]), evidence, &log),
            Err(Projection(ByteError::InvalidSpan(1)))
        );
    }
    assert_eq!(
        check(approved(raw, &[first]), evidence, &log),
        Err(Projection(ByteError::Coverage))
    );
    assert_eq!(
        check(approved(raw, &[Loss; 129]), evidence, &log),
        Err(Projection(ByteError::ResourceExhausted))
    );
}

#[test]
fn no_normalization_and_no_change_to_the_opaque_byte_profile() {
    let raw = "\u{feff}e\u{301}\r\nLena".as_bytes();
    let evidence = Evidence {
        source: raw,
        rule: RULE,
        locations: &[Byte::Reply { start: 8, end: 12 }],
    };
    assert!(
        check(
            approved(raw, &[Reply { start: 5, end: 9 }]),
            evidence,
            &[ANSWER]
        )
        .is_ok()
    );
    // A UTF-8 encoded surrogate in an unselected suffix is still illegal
    // in the explicit UTF-16 schema. The byte profile treats it as opaque.
    let raw = b"Lena\xed\xa0\x80";
    let bytes = [Byte::Reply { start: 0, end: 4 }];
    let evidence = Evidence {
        source: raw,
        rule: RULE,
        locations: &bytes,
    };
    let approval = approved(raw, &[Reply { start: 0, end: 4 }]);
    assert_eq!(check(approval, evidence, &[ANSWER]), Err(InvalidUtf8));
    assert_eq!(
        source::check(
            source::Approval {
                source_blake3: approval.source_blake3,
                rule: RULE,
                locations: &bytes
            },
            evidence,
            &[ANSWER]
        ),
        Ok(())
    );
    let oversized: Box<[u8]> = std::iter::repeat_n(b'X', MAX_BYTES + 1).collect();
    assert_eq!(
        check(
            approval,
            Evidence {
                source: &oversized,
                ..evidence
            },
            &[ANSWER]
        ),
        Err(Projection(ByteError::ResourceExhausted))
    );
}

#[test]
fn fixed_suffix_addresses_survive_neither_space_folding_nor_first_match() {
    // The reviewer fixes both coordinate tables before seeing any evidence.
    // The leading occurrence deliberately has the same projected value.
    let cases = [
        ("Lena answered yesterday. Lena.", 25, 25),
        ("Lena answered yesterday.  Lena.", 26, 26),
        ("Lena saw a 🦀 yesterday. Lena.", 25, 27),
        ("Lena saw a 🦀 yesterday.  Lena.", 26, 28),
    ];
    for (i, (raw, unit, byte)) in cases.iter().copied().enumerate() {
        let source = raw.as_bytes();
        let addresses = [Reply {
            start: unit,
            end: unit + 4,
        }];
        let locations = [Byte::Reply {
            start: byte,
            end: byte + 4,
        }];
        let pin = approved(source, &addresses);
        let claim = Evidence {
            source,
            rule: RULE,
            locations: &locations,
        };
        // Check the hand-written UTF-16 table independently of the mapper.
        assert_eq!(raw[..byte].encode_utf16().count(), unit);
        assert_eq!(&source[byte..byte + 4], b"Lena");
        let ordinary = source::Approval {
            source_blake3: pin.source_blake3,
            rule: RULE,
            locations: &locations,
        };
        assert_eq!(source::check(ordinary, claim, &[ANSWER]), Ok(()));
        assert_eq!(check(pin, claim, &[ANSWER]).unwrap().as_ref(), &locations);

        let (other, _, shifted) = cases[i ^ 1];
        let moved = [Byte::Reply {
            start: shifted,
            end: shifted + 4,
        }];
        let other_claim = Evidence {
            source: other.as_bytes(),
            locations: &moved,
            ..claim
        };
        assert_eq!(
            check(pin, other_claim, &[ANSWER]),
            Err(Projection(ByteError::SourceMismatch))
        );
        // Re-pinning just the source must not re-authorize its new address.
        let stale = approved(other.as_bytes(), &addresses);
        assert_eq!(
            check(stale, other_claim, &[ANSWER]),
            Err(Projection(ByteError::LocationMismatch(0)))
        );
        let first = [Byte::Reply { start: 0, end: 4 }];
        assert_eq!(
            check(
                pin,
                Evidence {
                    locations: &first,
                    ..claim
                },
                &[ANSWER]
            ),
            Err(Projection(ByteError::LocationMismatch(0)))
        );
    }
}

#[test]
fn gst_bdcedfaf_binds_only_the_final_d_after_crlf_nbsp_and_emoji() {
    // GST's raw suffix occupies [19, 32) in UTF-16. Only D is projected here.
    let raw = "D E key.\r\nWho key? \u{a0}Pause.😀.\nD.".as_bytes();
    let pin = approved(raw, &[Reply { start: 30, end: 31 }]);
    let bytes = [Byte::Reply { start: 33, end: 34 }];
    let log = [Entry {
        observed: Some(r#"["d"]"#),
        ..ANSWER
    }];
    let claim = Evidence {
        source: raw,
        rule: RULE,
        locations: &bytes,
    };
    assert_eq!(check(pin, claim, &log).unwrap().as_ref(), &bytes);
    for source in [
        "D E key.\r\nWho key? \u{a0}Pause.😀.\nd.",
        "D E key.\r\nWho key?\u{a0}Pause.😀.\nD.",
    ] {
        let changed = Evidence {
            source: source.as_bytes(),
            ..claim
        };
        assert_eq!(
            check(pin, changed, &log),
            Err(Projection(ByteError::SourceMismatch))
        );
    }
    let first_d = Evidence {
        locations: &[Byte::Reply { start: 0, end: 1 }],
        ..claim
    };
    assert_eq!(
        check(pin, first_d, &log),
        Err(Projection(ByteError::LocationMismatch(0)))
    );
}
