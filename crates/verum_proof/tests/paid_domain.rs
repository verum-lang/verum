//! Integration tests for the externally selected one-word domain.
use sha2::{Digest, Sha256};
use std::io::Write;
use verum_proof::{
    one_loss_source::RULE,
    paid_domain::{Failure, Registration, Support, freeze},
    paid_prior::{Outcome, Prediction},
    paid_readers::Candidate,
    paid_suffix::{self as suffix, Approval, Context, Evidence, Frame, Record, Span},
};

const WIDE: &str = "Kira Sol ships. Hold! Meadow.";
const EARLY: &str = "Kira Sol ships. Hold? Meadow.";
const K: &str = r#"["kira"]"#;
const S: &str = r#"["sol"]"#;
const M: &str = r#"["meadow"]"#;
const ROW: [Candidate<'static>; 4] = [
    candidate(0, 4, K),
    candidate(5, 8, S),
    candidate(16, 20, r#"["hold"]"#),
    candidate(22, 28, M),
];
const PREDICTED: [Prediction<'static>; 2] = [
    Prediction {
        id: "relative",
        signal: S,
    },
    Prediction {
        id: "edge",
        signal: K,
    },
];
const SUPPORT: [Support<'static>; 2] = [
    Support {
        id: "relative",
        sites: &[Span { start: 5, end: 8 }],
    },
    Support {
        id: "edge",
        sites: &[Span { start: 0, end: 4 }],
    },
];
const fn candidate(start: usize, end: usize, signal: &'static str) -> Candidate<'static> {
    Candidate {
        address: Span { start, end },
        signal,
    }
}

fn registration<'a>(
    fact: &'a str,
    prefix_end: usize,
    copies: &'a [Candidate<'a>],
) -> Registration<'a> {
    Registration {
        context: Context {
            pin: "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
            owner: "source",
            probe: "offer",
            fact,
            question: "Who ships?",
            question_start: fact.encode_utf16().count() + 1,
            synthesize: true,
        },
        prefix_end,
        copies,
        expected: Frame {
            before: "Wait. ",
            after: ".",
        },
        predictions: &PREDICTED,
        support: &SUPPORT,
    }
}

fn record<'a>(r: Registration<'a>, doc: &'a str, signal: &'a str) -> (Approval<'a>, Evidence<'a>) {
    assert!(doc.is_ascii());
    let c = r.context;
    let raw = Span {
        start: c.question_start + c.question.len(),
        end: doc.len(),
    };
    let at = Span {
        start: raw.start + 6,
        end: raw.end - 1,
    };
    let reply = &doc[raw.start..];
    let observed = Sha256::digest(serde_json::to_vec(&(c.pin, c.probe, reply)).unwrap());
    let mut bytes = [0; 64];
    let mut writer = &mut bytes[..];
    for byte in observed.iter() {
        write!(writer, "{byte:02x}").unwrap();
    }
    let source_pin = Sha256::digest(
        serde_json::to_vec(&(
            "gst.paid-source/1",
            std::str::from_utf8(&bytes).unwrap(),
            c.owner,
            doc,
            c.question_start,
            c.synthesize,
        ))
        .unwrap(),
    );
    let approval = Approval {
        profile: suffix::PROFILE,
        context: c,
        source_blake3: *blake3::hash(doc.as_bytes()).as_bytes(),
        observed: Some(observed.into()),
        source_pin: Some(source_pin.into()),
        rule: RULE,
        raw,
        frame: Some(r.expected),
        observation: Some(at),
        signal: Some(signal),
    };
    let evidence = Evidence {
        context: c,
        source: doc,
        record: Record::Received(reply),
        raw_bytes: raw,
        observation_bytes: Some(at),
        signal: Some(signal),
    };
    (approval, evidence)
}

#[test]
fn one_delimiter_changes_the_domain_without_moving_the_observation() {
    let wide = registration(WIDE, 29, &ROW);
    let early = registration(EARLY, 16, &ROW[..2]);
    let full = freeze(wide).unwrap();
    let narrow = freeze(early).unwrap();
    let (a, e) = record(
        wide,
        "Kira Sol ships. Hold! Meadow. Who ships?Wait. MEADOW.",
        M,
    );
    let (b, f) = record(
        early,
        "Kira Sol ships. Hold? Meadow. Who ships?Wait. MEADOW.",
        M,
    );
    assert_eq!(a.observation, Some(Span { start: 46, end: 52 }));
    assert_eq!(a.observation, b.observation);
    assert_eq!(a.observed, b.observed);
    assert_ne!(a.source_pin, b.source_pin);
    assert_eq!(
        full.classify(a, e),
        Ok(Outcome::Measured {
            candidates: 8,
            survivors: 0
        })
    );
    assert_eq!(narrow.classify(b, f), Ok(Outcome::NoCopy));
    assert_eq!(full.classify(b, f), Err(Failure::Context));
    assert_eq!(narrow.classify(a, e), Err(Failure::Context));
    let (a, e) = record(
        wide,
        "Kira Sol ships. Hold! Meadow. Who ships?Wait. SOL.",
        S,
    );
    assert_eq!(
        full.classify(a, e),
        Ok(Outcome::Measured {
            candidates: 2,
            survivors: 1
        })
    );
}

#[test]
fn a_question_ends_the_domain_before_its_entire_row() {
    assert!(matches!(
        freeze(registration(EARLY, 21, &ROW[..2])),
        Err(Failure::Boundary)
    ));
    assert!(matches!(
        freeze(registration(EARLY, 16, &ROW[..3])),
        Err(Failure::Inventory)
    ));
    assert!(matches!(
        freeze(registration(WIDE, 29, &ROW[..2])),
        Err(Failure::Inventory)
    ));
    let extra = [
        ROW[0],
        ROW[1],
        candidate(9, 14, r#"["ships"]"#),
        ROW[2],
        ROW[3],
    ];
    assert!(matches!(
        freeze(registration(WIDE, 29, &extra)),
        Err(Failure::Inventory)
    ));
    let multiple = registration("Kira Sol ships. Hold? Meadow. Later? Sol.", 16, &ROW[..2]);
    assert!(freeze(multiple).is_ok());
    let (a, e) = record(
        multiple,
        "Kira Sol ships. Hold? Meadow. Later? Sol. Who ships?Wait. SHIPS.",
        r#"["ships"]"#,
    );
    assert_eq!(
        freeze(multiple).unwrap().classify(a, e),
        Ok(Outcome::NoCopy)
    );
}

#[test]
fn forecast_support_and_physical_copy_are_independent() {
    let repeated = [ROW[0], ROW[1], ROW[2], candidate(22, 25, S)];
    let r = registration("Kira Sol ships. Hold! Sol.", 26, &repeated);
    let (a, e) = record(r, "Kira Sol ships. Hold! Sol. Who ships?Wait. SOL.", S);
    assert_eq!(
        freeze(r).unwrap().classify(a, e),
        Ok(Outcome::Measured {
            candidates: 0b1010,
            survivors: 1
        })
    );
    let mut sites = SUPPORT;
    sites[0].sites = &[Span { start: 5, end: 8 }, Span { start: 5, end: 8 }];
    assert!(matches!(
        freeze(Registration {
            support: &sites,
            ..r
        }),
        Err(Failure::Support(0))
    ));
    sites[0].sites = &[Span { start: 22, end: 25 }];
    let narrow = registration("Kira Sol ships. Hold? Sol.", 16, &ROW[..2]);
    assert!(matches!(
        freeze(Registration {
            support: &sites,
            ..narrow
        }),
        Err(Failure::Support(0))
    ));
    sites[0].sites = &[Span { start: 0, end: 4 }];
    assert!(matches!(
        freeze(Registration {
            support: &sites,
            ..r
        }),
        Err(Failure::Support(0))
    ));
}

#[test]
fn unsupported_input_is_not_a_negative_observation() {
    for fact in [
        "Kira Sol ships. Hold? Meadow🌳.",
        "Kira Sol ships. Hold? Meadow",
        "Kira Sol ships. Hold?? Meadow.",
        "Kira Sol ships. Hold? Meadow_2.",
    ] {
        assert!(matches!(
            freeze(registration(fact, 16, &ROW[..2])),
            Err(Failure::Unsupported)
        ));
    }
    let mut trial = registration(WIDE, 29, &ROW);
    trial.expected.before = "Kira. ";
    assert!(matches!(freeze(trial), Err(Failure::Unsupported)));
    trial.expected.before = "Wait? ";
    assert!(matches!(freeze(trial), Err(Failure::Unsupported)));
}

#[path = "paid_domain/repeated.rs"]
mod repeated;

#[path = "paid_domain/provenance.rs"]
mod provenance;
