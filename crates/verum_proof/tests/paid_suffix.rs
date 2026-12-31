//! Physical suffix binding only. The published offer pin is synthetic.
//! The text and coordinate pairs follow GST bdcedfaf.
use verum_proof::{
    admission::MAX_BYTES,
    one_loss_source::RULE,
    paid_suffix::{
        Approval, Context, Evidence, Failure::*, Frame, Outcome, PROFILE, Record, Span, check,
    },
};

const CONTEXT: Context<'static> = Context {
    owner: "probe-b",
    probe: "b",
    pin: "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
    fact: "D E key.",
    question: "Who key? ",
    question_start: 10,
    synthesize: true,
};
const RAW: &str = "\u{a0}Pause.😀.\nD.";
const DOC: &str = "D E key.\r\nWho key? \u{a0}Pause.😀.\nD.";
const SIGNAL: &str = r#"["d"]"#;
type Pair = (&'static str, &'static str);

// SHA-256 over UTF-8 JSON arrays, computed outside the checker using
// Python json.dumps(..., ensure_ascii=False, separators=(",", ":")).
const FULL: Pair = (
    "ecd01b73c96d570cdcc92f9640af22b3f251c3fccfdbfdb8e4376d333872701c",
    "6c14314c9b3ad8968de1cd0f818e002af2238195f486385bd880974f9af61ee1",
);
const TAB: Pair = (
    "c9f30cab1fb8f9d99da18fb7d8596b927728447f116ec65ae2e6487f716194a6",
    "977bd4cb0a41cd8b6c81efa1c3f7883656677cc8acf475820706c2807e5ed07e",
);
const LOSS: Pair = (
    "2b02b0ad933e8e8621172609ef87aa1d28be6d387adc6602edb3d7072678c386",
    "85ed08a4f6ec254f9739547b27119d23aa4fe644e8135ec5d8b05a89e9f2bbf7",
);
const EMPTY: Pair = (
    "981c7502e413271523cf2777b352b639cf2ab20adb7c408302f7c5d77def282e",
    "738bf916de0e56a2311cdefa077c1e932b07ad5df9233fb03d683486077989ce",
);
const BLANK: Pair = (
    "f46da56e818ea9a66af0cae502786ee17eceb418b6e30882202d9f6702952507",
    "fb646c37fc0ab9f6f3d064e7083d4cc8179e11ec36a73e3fe821c9ba20cd1459",
);
const TRIMMED: Pair = (
    "7d61e040fee579f1a3bfa11aa35cda0a7d91008318a4e2ebab16058a211b2fbf",
    "079ee601614195d1092c65fa2ce39445e617e42a5fc4924ba081cfe58f2cc1a5",
);
const PARTIAL: Pair = (
    "83bf85661e34be7be96f248d597969143ec420b176eddc38f1a7c7910bbd1729",
    "4691438012ffaf5260e3e41b06de0071479db215e99b6d17b0707df89ae7b2ff",
);

fn digest(hex: &str) -> [u8; 32] {
    std::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).unwrap())
}
fn span(start: usize, end: usize) -> Span {
    Span { start, end }
}
fn fixture(
    doc: &'static str,
    expected: Option<Pair>,
    record: Record<'static>,
    end: usize,
) -> (Approval<'static>, Evidence<'static>) {
    let a = Approval {
        profile: PROFILE,
        context: CONTEXT,
        source_blake3: *blake3::hash(doc.as_bytes()).as_bytes(),
        observed: expected.map(|(hex, _)| digest(hex)),
        source_pin: expected.map(|(_, hex)| digest(hex)),
        rule: RULE,
        raw: span(19, end),
        frame: None,
        observation: None,
        signal: None,
    };
    let e = Evidence {
        context: CONTEXT,
        source: doc,
        record,
        raw_bytes: span(19, doc.len()),
        observation_bytes: None,
        signal: None,
    };
    (a, e)
}
fn measured() -> (Approval<'static>, Evidence<'static>) {
    let (mut a, mut e) = fixture(DOC, Some(FULL), Record::Received(RAW), 32);
    a.frame = Some(Frame {
        before: "\u{a0}Pause.😀.\n",
        after: ".",
    });
    a.observation = Some(span(30, 31));
    e.observation_bytes = Some(span(33, 34));
    a.signal = Some(SIGNAL);
    e.signal = Some(SIGNAL);
    (a, e)
}

#[test]
fn both_paid_suffixes_use_the_entire_declared_question() {
    let (a, e) = measured();
    assert_eq!(check(a, e), Ok(Outcome::Projected));
    let (mut a, mut e) = fixture(
        "D E key.\r\nWho key? \tPause.\nD.",
        Some(TAB),
        Record::Received("\tPause.\nD."),
        29,
    );
    a.frame = Some(Frame {
        before: "\tPause.\n",
        after: ".",
    });
    a.observation = Some(span(27, 28));
    e.observation_bytes = a.observation;
    a.signal = Some(SIGNAL);
    e.signal = Some(SIGNAL);
    assert_eq!(check(a, e), Ok(Outcome::Projected));
    let shorter = Context {
        question: "Who key?",
        ..CONTEXT
    };
    assert_eq!(
        check(
            Approval {
                context: shorter,
                ..a
            },
            Evidence {
                context: shorter,
                ..e
            }
        ),
        Err(RawMismatch)
    );
}

#[test]
fn missing_loss_and_received_empty_are_three_different_claims() {
    let (missing, absent) = fixture(DOC, None, Record::Missing, 32);
    let (lost, loss) = fixture(DOC, Some(LOSS), Record::Loss, 32);
    let (empty, received) = fixture(
        "D E key.\r\nWho key? ",
        Some(EMPTY),
        Record::Received(""),
        19,
    );
    assert_eq!(check(missing, absent), Ok(Outcome::Missing));
    assert_eq!(check(lost, loss), Ok(Outcome::Loss));
    assert_eq!(check(empty, received), Ok(Outcome::Empty));
    assert_eq!(check(lost, absent), Err(ReceiptMismatch));
    assert_eq!(check(missing, loss), Err(ReceiptMismatch));
    assert_eq!(
        check(
            empty,
            Evidence {
                record: Record::Loss,
                ..received
            }
        ),
        Err(ReceiptMismatch)
    );
    for (a, e) in [(missing, absent), (lost, loss), (empty, received)] {
        assert_eq!(
            check(
                a,
                Evidence {
                    source: "different",
                    ..e
                }
            ),
            Err(SourceMismatch)
        );
        assert_eq!(
            check(
                a,
                Evidence {
                    raw_bytes: span(18, e.source.len()),
                    ..e
                }
            ),
            Err(RawMismatch)
        );
        assert_eq!(
            check(
                Approval {
                    raw: span(18, a.raw.end),
                    ..a
                },
                e
            ),
            Err(RawMismatch)
        );
        assert_eq!(
            check(
                a,
                Evidence {
                    signal: Some(SIGNAL),
                    ..e
                }
            ),
            Err(UnexpectedProjection)
        );
    }
    let (blank, record) = fixture(
        "D E key.\r\nWho key?  ",
        Some(BLANK),
        Record::Received(" "),
        20,
    );
    assert_eq!(check(blank, record), Err(UnsupportedProjection));
}

#[test]
fn even_an_independently_receipted_trim_is_not_the_full_reply() {
    let (a, e) = measured();
    let (trimmed, _) = fixture(DOC, Some(TRIMMED), Record::Received("Pause.😀.\nD."), 32);
    let truncated = Evidence {
        record: Record::Received("Pause.😀.\nD."),
        ..e
    };
    assert_eq!(check(a, truncated), Err(ReceiptMismatch));
    let rebound = Approval {
        observed: trimmed.observed,
        source_pin: trimmed.source_pin,
        ..a
    };
    assert_eq!(check(rebound, truncated), Err(RawMismatch));
    assert_eq!(
        check(
            Approval {
                source_pin: None,
                ..a
            },
            e
        ),
        Err(SourcePinMismatch)
    );
    assert_eq!(
        check(
            Approval {
                observed: None,
                ..a
            },
            e
        ),
        Err(ReceiptMismatch)
    );
    let moved = Evidence {
        source: "D E key.\r\nWho key? \u{a0}Pause.😀.\nd.",
        ..e
    };
    assert_eq!(check(a, moved), Err(SourceMismatch));
    let drift = Approval {
        source_blake3: *blake3::hash(moved.source.as_bytes()).as_bytes(),
        ..a
    };
    assert_eq!(check(drift, moved), Err(SourcePinMismatch));
}

#[test]
fn matching_scalar_does_not_authorize_other_fields_or_addresses() {
    let (a, e) = measured();
    for (context, reason) in [
        (
            Context {
                owner: "other",
                ..CONTEXT
            },
            OwnerMismatch,
        ),
        (
            Context {
                probe: "a",
                ..CONTEXT
            },
            ProbeMismatch,
        ),
        (
            Context {
                pin: "different",
                ..CONTEXT
            },
            PinMismatch,
        ),
        (
            Context {
                fact: "D E key. ",
                ..CONTEXT
            },
            FactMismatch,
        ),
        (
            Context {
                question: "Who key?",
                ..CONTEXT
            },
            QuestionMismatch,
        ),
        (
            Context {
                question_start: 9,
                ..CONTEXT
            },
            QuestionStartMismatch,
        ),
        (
            Context {
                synthesize: false,
                ..CONTEXT
            },
            SynthesisMismatch,
        ),
    ] {
        assert_eq!(check(a, Evidence { context, ..e }), Err(reason));
    }
    assert_eq!(
        check(
            a,
            Evidence {
                observation_bytes: Some(span(0, 1)),
                ..e
            }
        ),
        Err(ObservationMismatch)
    );
    assert_eq!(
        check(
            a,
            Evidence {
                observation_bytes: None,
                ..e
            }
        ),
        Err(IncompleteProjection)
    );
    assert_eq!(
        check(
            a,
            Evidence {
                signal: Some("other"),
                ..e
            }
        ),
        Err(SignalMismatch)
    );
    assert_eq!(
        check(Approval { rule: "other", ..a }, e),
        Err(UnsupportedRule)
    );
    let excessive = "a".repeat(MAX_BYTES + 1);
    assert_eq!(
        check(
            a,
            Evidence {
                source: &excessive,
                ..e
            }
        ),
        Err(ResourceExhausted)
    );
}

#[test]
fn do_not_accept_a_partial_word_even_with_approved_bounds() {
    let (mut a, mut e) = fixture(
        "D E key.\r\nWho key? ABCD.",
        Some(PARTIAL),
        Record::Received("ABCD."),
        24,
    );
    a.signal = Some(SIGNAL);
    e.signal = a.signal;
    a.frame = Some(Frame {
        before: "ABC",
        after: ".",
    });
    a.observation = Some(span(22, 23));
    e.observation_bytes = a.observation;
    assert_eq!(check(a, e), Err(PartialWord));
}

#[test]
fn uncommitted_or_partial_receipts_cannot_witness_a_paid_loss() {
    let (missing, absent) = fixture(DOC, None, Record::Missing, 32);
    let (lost, loss) = fixture(DOC, Some(LOSS), Record::Loss, 32);
    let (received, read) = measured();
    // A missing entry establishes nothing about publication or a prior read.
    assert_eq!(check(missing, absent), Ok(Outcome::Missing));
    assert_eq!(check(missing, read), Err(ReceiptMismatch));
    assert_eq!(check(received, loss), Err(ReceiptMismatch));
    assert_eq!(check(lost, read), Err(ReceiptMismatch));
    // An observed digest alone cannot authorize falling back to Missing.
    let interrupted = Approval {
        source_pin: None,
        ..lost
    };
    assert_eq!(check(interrupted, loss), Err(SourcePinMismatch));
    assert_eq!(check(interrupted, absent), Err(ReceiptMismatch));
    let orphan = Approval {
        observed: None,
        ..lost
    };
    assert_eq!(check(orphan, loss), Err(ReceiptMismatch));
    assert_eq!(check(orphan, absent), Err(SourcePinMismatch));
    let mixed = Approval {
        source_pin: received.source_pin,
        ..lost
    };
    assert_eq!(check(mixed, loss), Err(SourcePinMismatch));
}

#[test]
fn exact_gap_and_fact_even_without_a_record() {
    let (a, e) = fixture(DOC, None, Record::Missing, 32);
    for context in [
        Context {
            fact: "D",
            ..CONTEXT
        },
        Context {
            question_start: 7,
            ..CONTEXT
        },
        Context {
            question_start: usize::MAX,
            ..CONTEXT
        },
    ] {
        assert_eq!(
            check(Approval { context, ..a }, Evidence { context, ..e }),
            Err(InvalidBoundary)
        );
    }
    for doc in ["D E key.\u{85}\nWho key? ", "D E key.😀Who key? "] {
        let (a, e) = fixture(doc, None, Record::Missing, 19);
        assert_eq!(check(a, e), Err(InvalidBoundary));
    }
    let (a, mut e) = fixture("D E key.\u{feff}\u{a0}Who key? ", None, Record::Missing, 19);
    e.raw_bytes = span(22, 22);
    assert_eq!(check(a, e), Ok(Outcome::Missing));
    e.raw_bytes.end -= 1;
    assert_eq!(check(a, e), Err(RawMismatch));
}

#[test]
fn literal_owner_and_bounded_external_pin() {
    fn validate(owner: &str, pin: &str) -> Result<Outcome, verum_proof::paid_suffix::Failure> {
        let (a, e) = fixture(DOC, None, Record::Missing, 32);
        let context = Context {
            owner,
            pin,
            ..CONTEXT
        };
        check(Approval { context, ..a }, Evidence { context, ..e })
    }
    // These are string identifiers. No truth-value coercion or sentinel.
    for owner in ["0", "false", "null", "\u{85}"] {
        assert_eq!(validate(owner, &"0".repeat(64)), Ok(Outcome::Missing));
    }
    for owner in ["", "\u{feff}", " \r\n\u{a0}"] {
        assert_eq!(validate(owner, CONTEXT.pin), Err(InvalidContext));
    }
    for pin in ["", "0", &"A".repeat(64), &"é".repeat(32)] {
        assert_eq!(validate(CONTEXT.owner, pin), Err(InvalidContext));
    }
    let long = "a".repeat(MAX_BYTES + 1);
    assert_eq!(validate(&long, CONTEXT.pin), Err(ResourceExhausted));
    assert_eq!(validate(CONTEXT.owner, &long), Err(ResourceExhausted));
}

// Independent raw receipts from two GST trials under the same offer.
// U+037E and the ASCII semicolon have the same NFC spelling.
#[test]
fn full_frame_precedes_projection_and_loss_classification() {
    let context = Context {
        pin: "16bb92bf853fc592c8caffd2f0fdffcfd3113304055e8812c45931a998952d77",
        question: "Who key?",
        question_start: 9,
        ..CONTEXT
    };
    let frame = Frame {
        before: "Pause. ",
        after: ";",
    };
    let (mut plain, mut plain_e) = fixture(
        "D E key. Who key?Pause. D;",
        Some((
            "b51883e6f320f336ef66577a5505c23a3eb84da09a1b100e35e6e11f1531b4bf",
            "c554ff4c7f25f4a7da78ca822b6c18179f57b051388b1be51fb172a41516c470",
        )),
        Record::Received("Pause. D;"),
        26,
    );
    plain.context = context;
    plain_e.context = context;
    plain.raw.start = 17;
    plain_e.raw_bytes.start = 17;
    plain.frame = Some(frame);
    let (mut other, mut other_e) = fixture(
        "D E key. Who key?Pause. D;",
        Some((
            "06f28ea37fe254583f3c7346c1333112c94c29923b0308174899c41c19c9046d",
            "fa8e2df8d8676cab01ef3376d8e3c17de703f938b78407e21324ec43f286d5db",
        )),
        Record::Received("Pause. D;"),
        26,
    );
    other.context = context;
    other_e.context = context;
    other.raw.start = 17;
    other_e.raw_bytes.start = 17;
    other.frame = Some(frame);
    plain.signal = Some(SIGNAL);
    plain_e.signal = plain.signal;
    plain.observation = Some(span(24, 25));
    plain_e.observation_bytes = plain.observation;
    assert_eq!(check(plain, plain_e), Ok(Outcome::Projected));
    assert_eq!(check(other, other_e), Ok(Outcome::Unmeasured));
    // None of these templates admits even one ASCII word under this rule.
    // Failure to match one cannot establish an unseen frame.
    for (before, after, reason) in [
        ("Pause", ";", PartialWord),
        ("Pause. ", "X", PartialWord),
        ("Pause. ", ";X", UnsupportedProjection),
        ("Pause. ", "\u{37e}", UnsupportedProjection),
        ("\u{85}", ";", UnsupportedProjection),
    ] {
        let invalid = Approval {
            frame: Some(Frame { before, after }),
            ..other
        };
        assert_eq!(check(invalid, other_e), Err(reason));
    }
    assert_eq!(check(plain, other_e), Err(SourceMismatch));
    assert_eq!(check(other, plain_e), Err(SourceMismatch));
    assert_eq!(
        check(
            other,
            Evidence {
                record: Record::Loss,
                ..other_e
            }
        ),
        Err(ReceiptMismatch)
    );
    assert_eq!(
        check(
            other,
            Evidence {
                signal: Some(SIGNAL),
                ..other_e
            }
        ),
        Err(FrameMismatch)
    );
}

mod lifecycle {
    use super::{CONTEXT, DOC, EMPTY, LOSS, Outcome as Row, RAW, Record, fixture, measured};
    use verum_proof::{
        paid_lifecycle::{
            Approval, End, Event, Failure::*, Outcome, Reply, Trace, check, trace_digest,
        },
        paid_suffix as suffix,
    };

    fn events(raw: Option<&'static str>) -> [Event<'static>; 4] {
        let pin = CONTEXT.pin;
        let probe = CONTEXT.probe;
        let r = Reply { pin, probe, raw };
        [
            Event::Publish { pin, probe },
            Event::Ack { pin },
            Event::Read(r),
            Event::Record(r),
        ]
    }

    fn approved(suffix: suffix::Approval<'static>, trace: Trace<'_>) -> Approval<'static> {
        Approval {
            suffix,
            trace_blake3: trace_digest(suffix, trace).unwrap(),
        }
    }

    #[test]
    fn only_a_closed_empty_attempt_can_witness_no_delivery() {
        let (a, e) = fixture(DOC, None, Record::Missing, 32);
        let trace = Trace {
            events: &[],
            end: End::Closed,
        };
        let fixed = approved(a, trace);
        assert_eq!(check(fixed, e, trace), Ok(Outcome::NoDelivery));
        let open = Trace {
            end: End::Open,
            ..trace
        };
        assert_eq!(check(fixed, e, open), Err(TraceMismatch));
        assert_eq!(check(approved(a, open), e, open), Err(Open));
        for raw in [None, Some(""), Some(RAW)] {
            let all = events(raw);
            for (n, why) in [BeforePublish, BeforeAck, BeforeRead, AfterRead]
                .into_iter()
                .enumerate()
            {
                let t = Trace {
                    events: &all[..n],
                    end: End::Interrupted,
                };
                assert_eq!(check(approved(a, t), e, t), Err(why));
            }
            let pending = Trace {
                events: &all[..3],
                end: End::Interrupted,
            };
            let (lost, loss) = fixture(DOC, Some(LOSS), Record::Loss, 32);
            assert_eq!(
                check(approved(lost, pending), loss, pending),
                Err(JournalMismatch)
            );
        }
    }

    #[test]
    fn recording_survives_cancellation_without_reinterpreting_empty_or_null() {
        for ((a, e), reply, row) in [
            (measured(), Some(RAW), Row::Projected),
            (fixture(DOC, Some(LOSS), Record::Loss, 32), None, Row::Loss),
            (
                fixture(
                    "D E key.\r\nWho key? ",
                    Some(EMPTY),
                    Record::Received(""),
                    19,
                ),
                Some(""),
                Row::Empty,
            ),
        ] {
            let all = events(reply);
            for end in [End::Closed, End::Interrupted] {
                let t = Trace { events: &all, end };
                assert_eq!(check(approved(a, t), e, t), Ok(Outcome::Recorded(row)));
                let open = Trace {
                    end: End::Open,
                    ..t
                };
                assert_eq!(check(approved(a, open), e, open), Err(Open));
                let short = Trace {
                    events: &all[..3],
                    ..t
                };
                assert_eq!(check(approved(a, t), e, short), Err(TraceMismatch));
            }
        }
    }

    #[test]
    fn a_pinned_trace_still_needs_a_matching_ack_read_and_journal() {
        let (a, e) = measured();
        let all = events(Some(RAW));
        let fixed = approved(
            a,
            Trace {
                events: &all,
                end: End::Closed,
            },
        );
        let wrong = Reply {
            pin: "wrong",
            probe: CONTEXT.probe,
            raw: Some(RAW),
        };
        for (index, substitute, reason) in [
            (
                0,
                Event::Publish {
                    pin: CONTEXT.pin,
                    probe: "a",
                },
                Probe(0),
            ),
            (1, Event::Ack { pin: "wrong" }, Pin(1)),
            (2, Event::Read(wrong), Pin(2)),
            (3, Event::Record(wrong), Pin(3)),
            (3, events(None)[3], ChangedReply),
            (3, events(Some(""))[3], ChangedReply),
        ] {
            let mut altered = all;
            altered[index] = substitute;
            let t = Trace {
                events: &altered,
                end: End::Closed,
            };
            assert_eq!(check(fixed, e, t), Err(TraceMismatch));
            assert_eq!(check(approved(a, t), e, t), Err(reason));
        }
        let mut swapped = all;
        swapped.swap(1, 2);
        let t = Trace {
            events: &swapped,
            end: End::Closed,
        };
        assert_eq!(check(approved(a, t), e, t), Err(Order(1)));
        let lost = events(None);
        let t = Trace {
            events: &lost,
            end: End::Closed,
        };
        assert_eq!(check(approved(a, t), e, t), Err(JournalMismatch));
        let extra = [all[0]; 5];
        let t = Trace {
            events: &extra,
            end: End::Closed,
        };
        assert_eq!(check(fixed, e, t), Err(ResourceExhausted));
    }

    #[test]
    fn only_the_exact_committed_row_or_a_closed_empty_trace_can_succeed() {
        let rows = [
            (fixture(DOC, None, Record::Missing, 32), Row::Missing),
            (fixture(DOC, Some(LOSS), Record::Loss, 32), Row::Loss),
            (
                fixture(
                    "D E key.\r\nWho key? ",
                    Some(EMPTY),
                    Record::Received(""),
                    19,
                ),
                Row::Empty,
            ),
            (measured(), Row::Projected),
        ];
        let replies = [None, Some(""), Some(RAW)];
        let mut accepted = [0; 4];
        for read in replies {
            for persisted in replies {
                let mut log = events(read);
                log[3] = events(persisted)[3];
                for n in 0..=4 {
                    for end in [End::Closed, End::Interrupted, End::Open] {
                        let t = Trace {
                            events: &log[..n],
                            end,
                        };
                        for (i, ((a, e), row)) in rows.iter().copied().enumerate() {
                            // The oracle depends only on the transcript being complete,
                            // equality of raw values, and the independently chosen row.
                            let expected = match (n, end, row) {
                                (0, End::Closed, Row::Missing) => Some(Outcome::NoDelivery),
                                (4, End::Closed | End::Interrupted, _)
                                    if read == persisted
                                        && matches!(
                                            (row, read),
                                            (Row::Loss, None)
                                                | (Row::Empty, Some(""))
                                                | (Row::Projected, Some(RAW))
                                        ) =>
                                {
                                    Some(Outcome::Recorded(row))
                                }
                                _ => None,
                            };
                            let actual = check(approved(a, t), e, t);
                            if actual.is_ok() {
                                accepted[i] += 1;
                            }
                            assert_eq!(
                                actual.ok(),
                                expected,
                                "{n} {end:?} {row:?} read={read:?} persisted={persisted:?}"
                            );
                        }
                    }
                }
            }
        }
        // The empty trace occurs for each of nine unseen continuations.
        assert_eq!(accepted, [9, 2, 2, 2]);
    }

    #[test]
    fn an_explicit_null_requires_both_independent_receipts_and_an_actual_record() {
        use suffix::Failure::{ReceiptMismatch, SourcePinMismatch};
        let (missing, absent) = fixture(DOC, None, Record::Missing, 32);
        let (lost, loss) = fixture(DOC, Some(LOSS), Record::Loss, 32);
        let (other, _) = measured();
        let events = events(None);
        let pending = Trace {
            events: &events[..3],
            end: End::Interrupted,
        };
        let done = Trace {
            events: &events,
            end: End::Interrupted,
        };
        let interrupted = approved(missing, pending);
        let recorded = approved(lost, done);
        assert_eq!(check(interrupted, absent, pending), Err(AfterRead));
        assert_eq!(check(interrupted, loss, done), Err(TraceMismatch));
        assert_eq!(check(recorded, absent, pending), Err(TraceMismatch));
        assert_eq!(check(recorded, absent, done), Err(JournalMismatch));
        assert_eq!(
            check(recorded, loss, done),
            Ok(Outcome::Recorded(Row::Loss))
        );
        for (observed, source_pin, reason) in [
            (None, None, ReceiptMismatch),
            (None, lost.source_pin, ReceiptMismatch),
            (lost.observed, None, SourcePinMismatch),
            (lost.observed, other.source_pin, SourcePinMismatch),
            (other.observed, lost.source_pin, ReceiptMismatch),
        ] {
            let bad = suffix::Approval {
                observed,
                source_pin,
                ..lost
            };
            assert_eq!(check(approved(bad, done), loss, done), Err(Source(reason)));
        }
    }
}

#[path = "paid_suffix/attempts.rs"]
mod attempts;
