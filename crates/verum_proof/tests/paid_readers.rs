//! One-row physical copy checks. No GST program or channel is executed.
use sha2::{Digest, Sha256};
use std::io::Write;
use verum_proof::{
    one_loss_source::RULE,
    paid_readers::{
        Candidate, Failure, Finding, Goal, Reader, Scope, Tail, Verdict, check, classify,
    },
    paid_suffix::{self as suffix, Context, Evidence, Frame, Record, Span},
};

const D: &str = r#"["d"]"#;
const E: &str = r#"["e"]"#;
const X: &str = r#"["x"]"#;
const LEFT: Span = Span { start: 0, end: 1 };
const RIGHT: Span = Span { start: 2, end: 3 };
const MENU: [Candidate<'static>; 2] = [
    Candidate {
        address: LEFT,
        signal: D,
    },
    Candidate {
        address: RIGHT,
        signal: E,
    },
];
const ALL: [Reader<'static>; 2] = [
    Reader {
        id: "first",
        allowed: Some(&[D, E]),
    },
    Reader {
        id: "second",
        allowed: Some(&[D, E]),
    },
];
const DOC: &str = "D E key. Who key?Pause. D.";

fn fixture<'a>(doc: &'a str, signal: &'a str) -> (Scope<'a>, Evidence<'a>) {
    let context = Context {
        owner: "probe-b",
        probe: "b",
        pin: "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
        fact: &doc[..8],
        question: "Who key?",
        question_start: 9,
        synthesize: true,
    };
    // Compute both receipts independently from the exact untrimmed input.
    let reply = &doc[17..];
    let row = serde_json::to_vec(&(context.pin, context.probe, reply)).unwrap();
    let observed = Sha256::digest(row);
    let mut hex = [0u8; 64];
    let mut digits = &mut hex[..];
    for byte in observed.iter() {
        write!(digits, "{byte:02x}").unwrap();
    }
    let statement = serde_json::to_vec(&(
        "gst.paid-source/1",
        std::str::from_utf8(&hex).unwrap(),
        context.owner,
        doc,
        context.question_start,
        context.synthesize,
    ))
    .unwrap();
    let a = suffix::Approval {
        profile: suffix::PROFILE,
        context,
        source_blake3: *blake3::hash(doc.as_bytes()).as_bytes(),
        observed: Some(observed.into()),
        source_pin: Some(Sha256::digest(statement).into()),
        rule: RULE,
        raw: Span {
            start: 17,
            end: doc.len(),
        },
        frame: Some(Frame {
            before: &doc[17..24],
            after: &doc[25..],
        }),
        observation: Some(Span { start: 24, end: 25 }),
        signal: Some(signal),
    };
    let e = Evidence {
        context,
        source: doc,
        record: Record::Received(reply),
        raw_bytes: a.raw,
        observation_bytes: a.observation,
        signal: a.signal,
    };
    let s = Scope {
        suffix: a,
        expected: Frame {
            before: "Pause. ",
            after: ".",
        },
        tail: Tail::Exact,
        candidates: &MENU,
        readers: &ALL,
    };
    (s, e)
}

#[test]
fn projection_alone_does_not_imply_copy() {
    for (doc, signal, actual) in [
        (DOC, D, Finding::Unique(LEFT)),
        ("D E key. Who key?Pause. E.", E, Finding::Unique(RIGHT)),
        ("D E key. Who key?Pause. X.", X, Finding::NoCopy),
    ] {
        let (s, e) = fixture(doc, signal);
        assert_eq!(suffix::check(s.suffix, e), Ok(suffix::Outcome::Projected));
        assert_eq!(
            check(Goal::Closed(s), e, actual),
            Ok(Verdict::Confirmed(actual))
        );
        if signal == X {
            assert_eq!(
                check(Goal::Closed(s), e, Finding::Unique(LEFT)),
                Ok(Verdict::Refuted { actual })
            );
        }
    }
}

#[test]
fn repeated_fact_words_keep_both_physical_addresses() {
    let (mut s, e) = fixture("D D key. Who key?Pause. D.", D);
    let copies = [
        MENU[0],
        Candidate {
            address: RIGHT,
            signal: D,
        },
    ];
    s.candidates = &copies;
    let actual = Finding::Ambiguous(0b11);
    assert_eq!(
        check(Goal::Closed(s), e, Finding::Unique(LEFT)),
        Ok(Verdict::Refuted { actual })
    );
    for invalid in [
        &copies[..1],
        &[copies[1], copies[0]],
        &[copies[0], copies[0]],
        &MENU,
    ] {
        let wrong = Scope {
            candidates: invalid,
            ..s
        };
        assert_eq!(
            classify(Goal::Closed(wrong), e),
            Err(Failure::InvalidInventory)
        );
    }
}

#[test]
fn no_closed_judgment_from_partial_reader_menus() {
    let (s, e) = fixture(DOC, D);
    let closed = [
        ALL[0],
        Reader {
            id: "second",
            allowed: Some(&[E]),
        },
    ];
    let scope = Scope {
        readers: &closed,
        ..s
    };
    assert_eq!(
        classify(Goal::Closed(scope), e),
        Ok(Finding::ReaderExcluded(1))
    );
    let partial = [
        closed[1],
        Reader {
            id: "first",
            allowed: None,
        },
    ];
    let scope = Scope {
        readers: &partial,
        ..s
    };
    assert_eq!(
        classify(Goal::Closed(scope), e),
        Err(Failure::MissingMenu(1))
    );
    assert_eq!(classify(Goal::Open, e), Err(Failure::Open));
    assert_eq!(classify(Goal::Universal, e), Err(Failure::Unsupported));
    let huge = [ALL[0]; 129];
    assert_eq!(
        classify(
            Goal::Closed(Scope {
                readers: &huge,
                ..s
            }),
            e
        ),
        Err(Failure::ResourceExhausted)
    );
}

#[test]
fn one_trailing_space_never_weakens_the_raw_receipt() {
    let (original, _) = fixture(DOC, D);
    for (doc, allowed) in [
        ("D E key. Who key?Pause. D. ", Finding::Unique(LEFT)),
        ("D E key. Who key?Pause. D.  ", Finding::FrameExcluded),
        ("D E key. Who key?Pause. D.\t", Finding::FrameExcluded),
    ] {
        let (mut s, e) = fixture(doc, D);
        assert_eq!(classify(Goal::Closed(s), e), Ok(Finding::FrameExcluded));
        s.tail = Tail::OptionalAsciiSpace;
        assert_eq!(classify(Goal::Closed(s), e), Ok(allowed));
        let intact = s.suffix;
        s.suffix.observed = original.suffix.observed;
        assert_eq!(
            classify(Goal::Closed(s), e),
            Err(Failure::Source(suffix::Failure::ReceiptMismatch))
        );
        s.suffix = suffix::Approval {
            source_pin: original.suffix.source_pin,
            ..intact
        };
        assert_eq!(
            classify(Goal::Closed(s), e),
            Err(Failure::Source(suffix::Failure::SourcePinMismatch))
        );
    }
}

#[test]
fn do_not_choose_among_several_reply_sites() {
    let (mut s, e) = fixture("D E key. Who key?E.     D.", D);
    s.expected.before = "E.     ";
    assert_eq!(classify(Goal::Closed(s), e), Err(Failure::Unsupported));
}
