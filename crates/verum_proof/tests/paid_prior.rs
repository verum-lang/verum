//! Physical copy addresses and the readers surviving an observation are
//! independent sets. The tests supply the predictions, never infer them.
use sha2::{Digest, Sha256};
use std::io::Write;
use verum_proof::{
    one_loss_source::RULE,
    paid_prior::{Failure, Outcome, Prediction, classify},
    paid_readers::{self as readers, Candidate, Goal, Reader, Scope, Tail},
    paid_suffix::{self as suffix, Approval, Context, Evidence, Frame, Record, Span},
};

const D: &str = r#"["d"]"#;
const E: &str = r#"["e"]"#;
const F: &str = r#"["f"]"#;
const X: &str = r#"["x"]"#;
const DOC: &str = "D F E key. Who key?Pause. F.";
const FRAME: Frame<'static> = Frame {
    before: "Pause. ",
    after: ".",
};
const READERS: [Reader<'static>; 2] = [
    Reader {
        id: "first",
        allowed: Some(&[D, E, F]),
    },
    Reader {
        id: "second",
        allowed: Some(&[D, E, F]),
    },
];

const fn word(start: usize, signal: &'static str) -> Candidate<'static> {
    Candidate {
        address: Span {
            start,
            end: start + 1,
        },
        signal,
    }
}

const ROW: [Candidate<'static>; 3] = [word(0, D), word(2, F), word(4, E)];

fn predict(first: &'static str, second: &'static str) -> [Prediction<'static>; 2] {
    [
        Prediction {
            id: "first",
            signal: first,
        },
        Prediction {
            id: "second",
            signal: second,
        },
    ]
}

fn fixture<'a>(
    doc: &'a str,
    candidates: &'a [Candidate<'a>],
    signal: &'a str,
) -> (Scope<'a>, Evidence<'a>) {
    // All fixtures are ASCII. Byte and UTF-16 offsets coincide here.
    let question = "Who key?";
    let question_start = doc.find(question).unwrap();
    let context = Context {
        owner: "probe-b",
        probe: "b",
        pin: "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
        fact: &doc[..question_start - 1],
        question,
        question_start,
        synthesize: true,
    };
    let raw = Span {
        start: question_start + question.len(),
        end: doc.len(),
    };
    let observation = Span {
        start: raw.start + FRAME.before.len(),
        end: raw.end - FRAME.after.len(),
    };
    let reply = &doc[raw.start..];
    let observed =
        Sha256::digest(serde_json::to_vec(&(context.pin, context.probe, reply)).unwrap());
    let mut hex = [0u8; 64];
    let mut digits = &mut hex[..];
    for byte in observed.iter() {
        write!(digits, "{byte:02x}").unwrap();
    }
    let origin = serde_json::to_vec(&(
        "gst.paid-source/1",
        std::str::from_utf8(&hex).unwrap(),
        context.owner,
        doc,
        question_start,
        context.synthesize,
    ))
    .unwrap();
    let suffix = Approval {
        profile: suffix::PROFILE,
        context,
        source_blake3: *blake3::hash(doc.as_bytes()).as_bytes(),
        observed: Some(observed.into()),
        source_pin: Some(Sha256::digest(origin).into()),
        rule: RULE,
        raw,
        frame: Some(FRAME),
        observation: Some(observation),
        signal: Some(signal),
    };
    let scope = Scope {
        suffix,
        expected: FRAME,
        tail: Tail::Exact,
        candidates,
        readers: &READERS,
    };
    let evidence = Evidence {
        context,
        source: doc,
        record: Record::Received(reply),
        raw_bytes: raw,
        observation_bytes: Some(observation),
        signal: Some(signal),
    };
    (scope, evidence)
}

#[test]
fn an_unpredicted_physical_copy_is_still_a_measurement() {
    let (scope, evidence) = fixture(DOC, &ROW, F);
    let goal = Goal::Closed(scope);
    assert_eq!(
        suffix::check(scope.suffix, evidence),
        Ok(suffix::Outcome::Projected)
    );
    assert_eq!(
        readers::classify(goal, evidence),
        Ok(readers::Finding::Unique(ROW[1].address))
    );
    for (predictions, survivors) in [
        (predict(D, E), 0),
        (predict(F, E), 1),
        (predict(D, F), 2),
        (predict(F, F), 3),
    ] {
        assert_eq!(
            classify(goal, &predictions, evidence),
            Ok(Outcome::Measured {
                candidates: 0b010,
                survivors,
            })
        );
    }
    let (scope, evidence) = fixture("D F E key. Who key?Pause. X.", &ROW, X);
    assert_eq!(
        classify(Goal::Closed(scope), &predict(D, E), evidence),
        Ok(Outcome::NoCopy)
    );
}

#[test]
fn repeated_letters_retain_both_positions_but_only_one_domain_entry() {
    let row = [word(0, D), word(2, F), word(4, F), word(6, E)];
    let (scope, evidence) = fixture("D F F E key. Who key?Pause. F.", &row, F);
    for (predictions, survivors) in [(predict(D, E), 0), (predict(F, E), 1)] {
        assert_eq!(
            classify(Goal::Closed(scope), &predictions, evidence),
            Ok(Outcome::Measured {
                candidates: 0b0110,
                survivors
            })
        );
    }
    let missing = [row[0], row[1], row[3]];
    let goal = Goal::Closed(Scope {
        candidates: &missing,
        ..scope
    });
    assert_eq!(
        classify(goal, &predict(D, E), evidence),
        Err(Failure::Readers(readers::Failure::InvalidInventory))
    );
}

#[test]
fn no_measurement_from_an_incomplete_alphabet_or_a_misaligned_prediction() {
    let (scope, evidence) = fixture(DOC, &ROW, F);
    // D is admissible even in the truncated menu. This catches a check
    // limited to the observed signal instead of the whole prior domain.
    for (s, e) in [
        (scope, evidence),
        fixture("D F E key. Who key?Pause. D.", &ROW, D),
    ] {
        for i in 0..2 {
            for (allowed, failure) in [
                (&[D, E][..], Failure::IncompleteDomain(i)),
                (&[D, E, F, X][..], Failure::InvalidDomain(i)),
                (
                    &[D, F, E][..],
                    Failure::Readers(readers::Failure::InvalidInventory),
                ),
            ] {
                let mut altered = READERS;
                altered[i].allowed = Some(allowed);
                let goal = Goal::Closed(Scope {
                    readers: &altered,
                    ..s
                });
                assert_eq!(classify(goal, &predict(D, E), e), Err(failure));
            }
        }
    }
    let goal = Goal::Closed(scope);
    let mut reversed = predict(D, E);
    reversed.swap(0, 1);
    assert_eq!(
        classify(goal, &reversed, evidence),
        Err(Failure::PredictionId(0))
    );
    assert_eq!(
        classify(goal, &predict(D, E)[..1], evidence),
        Err(Failure::PredictionCount)
    );
    assert_eq!(
        classify(goal, &predict(D, X), evidence),
        Err(Failure::InvalidPrediction(1))
    );
}

#[test]
fn frame_and_source_checks_precede_measurement() {
    let (mut scope, evidence) = fixture(DOC, &ROW, F);
    scope.expected.before = "Stop. ";
    let goal = Goal::Closed(scope);
    assert_eq!(
        classify(goal, &predict(D, E), evidence),
        Ok(Outcome::FrameExcluded)
    );
    let changed = Evidence {
        record: Record::Received("Pause. X."),
        ..evidence
    };
    assert_eq!(
        classify(goal, &predict(D, E), changed),
        Err(Failure::Readers(readers::Failure::Source(
            suffix::Failure::ReceiptMismatch
        )))
    );
    assert_eq!(
        classify(Goal::Open, &predict(D, E), evidence),
        Err(Failure::Readers(readers::Failure::Open))
    );
}
