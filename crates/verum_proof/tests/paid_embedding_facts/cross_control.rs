use super::{cross_width::run, *};
use sha2::{Digest, Sha256};
use verum_proof::{
    one_loss_source::RULE,
    paid_embedding_cross as cross,
    paid_embedding_cross_control::{self as control, Error as ErrAt, Frozen, Registration},
    paid_embedding_equal as equal,
    paid_lifecycle::{self as life, End, Event, Reply},
    paid_provenance::renaming::Record,
    paid_suffix as suffix,
};

const OFFER: &str = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
const PROBE: &str = "test";
const FACT: &str = "B tags RED red C X lid.";
const QUERY: &str = "Who tags red\tred lid?";

fn choice(e: cross::Evidence<'_>, index: usize) -> [u8; 32] {
    cross::choice(equal::pin(e.seeds.lessons.pin), index)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Change {
    Nothing,
    AnotherChoice,
    StaleTrace,
    Swap,
    ChangedRecord,
    Shift,
}

fn sha(value: impl serde::Serialize) -> [u8; 32] {
    Sha256::digest(serde_json::to_vec(&value).unwrap()).into()
}

// Only the long answer enters this helper. The already constructed token
// fixes the program, its two physical sources and both complete inputs.
fn recorded(
    frozen: Frozen<'_>,
    registration_pin: [u8; 32],
    raw: Option<&str>,
    n: usize,
    end: End,
    change: Change,
) -> Result<(), ErrAt> {
    let context = suffix::Context {
        owner: "long",
        pin: OFFER,
        probe: PROBE,
        fact: FACT,
        question: QUERY,
        question_start: FACT.len() + 1,
        synthesize: false,
    };
    let got = checked_record(frozen, registration_pin, context, raw, n, end, change)?;
    assert!(matches!(got, Record::Copy {
        slot:2, query, anchor, source, value:"a", ..
    } if query==s(9,12) && anchor==s(7,10) && source==s(0,1)));
    Ok(())
}

pub(super) fn checked_record<'a>(
    frozen: Frozen<'a>,
    registration_pin: [u8; 32],
    context: suffix::Context<'_>,
    raw: Option<&str>,
    n: usize,
    end: End,
    change: Change,
) -> Result<Record<'a>, ErrAt> {
    with_record(context, raw, n, end, change, |approval, evidence, trace| {
        let receipt = control::receipt(registration_pin, approval.trace_blake3);
        frozen.observe(receipt, approval, evidence, trace)
    })
}

pub(super) fn with_record<T>(
    context: suffix::Context<'_>,
    raw: Option<&str>,
    n: usize,
    end: End,
    change: Change,
    check: impl FnOnce(life::Approval<'_>, suffix::Evidence<'_>, life::Trace<'_>) -> T,
) -> T {
    let start = context.question_start + context.question.len();
    let reply = Reply {
        pin: context.pin,
        probe: context.probe,
        raw,
    };
    let mut events = [
        Event::Publish {
            pin: context.pin,
            probe: context.probe,
        },
        Event::Ack { pin: context.pin },
        Event::Read(reply),
        Event::Record(reply),
    ];
    if change == Change::Swap {
        events.swap(1, 2);
    }
    if change == Change::ChangedRecord {
        events[3] = Event::Record(Reply {
            raw: Some(" b."),
            ..reply
        });
    }
    let gap = if change == Change::Shift { "\t" } else { " " };
    let source = format!(
        "{}{gap}{}{}",
        context.fact,
        context.question,
        raw.unwrap_or("")
    );
    let observed = (n == 4).then(|| sha((context.pin, context.probe, raw)));
    let source_pin = observed.map(|hash| {
        let hex = blake3::Hash::from_bytes(hash).to_hex();
        sha((
            "gst.paid-source/1",
            hex.as_str(),
            context.owner,
            &source,
            context.question_start,
            context.synthesize,
        ))
    });
    let record = if n != 4 {
        suffix::Record::Missing
    } else {
        raw.map_or(suffix::Record::Loss, suffix::Record::Received)
    };
    let measured = n == 4 && raw.is_some_and(|s| !s.is_empty());
    let observation = measured.then_some(s(start + 1, start + 2));
    let signal = measured.then_some(if raw == Some(" C.") {
        r#"["c"]"#
    } else {
        r#"["b"]"#
    });
    let approval = suffix::Approval {
        profile: suffix::PROFILE,
        context,
        source_blake3: blake3::hash(source.as_bytes()).into(),
        observed,
        source_pin,
        rule: RULE,
        raw: s(start, source.len()),
        frame: measured.then_some(suffix::Frame {
            before: " ",
            after: if raw == Some(" B!") { "!" } else { "." },
        }),
        observation,
        signal,
    };
    let evidence = suffix::Evidence {
        context,
        source: &source,
        record,
        raw_bytes: approval.raw,
        observation_bytes: observation,
        signal,
    };
    let trace = life::Trace {
        events: &events[..n],
        end,
    };
    let trace_blake3 = if change == Change::StaleTrace {
        [0; 32]
    } else {
        life::trace_digest(approval, trace).unwrap()
    };
    check(
        life::Approval {
            suffix: approval,
            trace_blake3,
        },
        evidence,
        trace,
    )
}

pub(super) fn with_scene(
    program: usize,
    check: impl FnOnce(cross::Goal<'_>, Submission<'_>, cross::Evidence<'_>),
) {
    run(program, false, false, false, |_, mut goal, item, proof| {
        // Both rules now apply. Edge 0 reaches B and offset -2 reaches C.
        goal.prior.sources[1].facts = FACT;
        let mut contacts = Box::<[_]>::from(proof.joint.facts.contacts);
        contacts[7].mention = s(19, 22);
        let mut rows = Box::<[_]>::from(proof.joint.rows);
        rows[1].event = s(0, 22);
        let mut log = Box::<[_]>::from(proof.ledger.records);
        log[4] = Record::Row {
            window: 3,
            row: 0,
            event: s(0, 22),
        };
        log[10] = Record::Contact {
            slot: 4,
            query: s(17, 20),
            anchor: s(19, 22),
        };
        log[11] = Record::Copy {
            program: goal.pair.programs[program].id,
            slot: 4,
            query: s(17, 20),
            anchor: s(19, 22),
            source: [s(0, 1), s(15, 16)][program],
            value: ["b", "c"][program],
        };
        let mut e = proof;
        e.joint.facts.contacts = &contacts;
        e.joint.rows = &rows;
        e.joint.facts.pin = goal.prior.pin().unwrap();
        e.joint.pin = verum_proof::paid_embedding_joint::pin(e.joint.facts.pin);
        e.ledger.pin = cross::pin(choice(e, program), e.joint.pin);
        e.ledger.records = &log;
        check(goal, item, e);
    });
}

fn exercise(
    program: usize,
    raw: Option<&str>,
    n: usize,
    end: End,
    change: Change,
    expected: Result<(), ErrAt>,
) {
    with_scene(program, |goal, item, e| {
        let reg = Registration {
            choice: choice(e, program),
            joint: e.joint.pin,
            offer: OFFER,
            probe: PROBE,
        };
        let approved = reg.pin().unwrap();
        let other = Registration {
            choice: choice(e, 1 - program),
            ..reg
        };
        assert_eq!(
            control::freeze(approved, other, goal, item, e).err(),
            Some(ErrAt::Approval)
        );
        let frozen = control::freeze(approved, reg, goal, item, e).unwrap();
        let which = if change == Change::AnotherChoice {
            other.pin().unwrap()
        } else {
            approved
        };
        assert_eq!(recorded(frozen, which, raw, n, end, change), expected);
    });
}

#[test]
fn two_admissible_predictions_do_not_allow_selection_by_answer() {
    use Change::*;
    exercise(0, Some(" B."), 4, End::Closed, Nothing, Ok(()));
    exercise(1, Some(" C."), 4, End::Closed, Nothing, Ok(()));
    for (program, wrong) in [(0, " C."), (1, " B.")] {
        exercise(
            program,
            Some(wrong),
            4,
            End::Closed,
            Nothing,
            Err(ErrAt::ControlMismatch),
        );
    }
    for (change, error) in [
        (AnotherChoice, ErrAt::History),
        (StaleTrace, ErrAt::Trace(life::Failure::TraceMismatch)),
        (Swap, ErrAt::Trace(life::Failure::Order(1))),
        (ChangedRecord, ErrAt::Trace(life::Failure::ChangedReply)),
        (Shift, ErrAt::Context),
    ] {
        exercise(0, Some(" B."), 4, End::Closed, change, Err(error));
    }
    exercise(0, Some(" B!"), 4, End::Closed, Nothing, Err(ErrAt::Frame));
}

#[test]
fn no_target_for_a_missing_null_interrupted_or_open_history() {
    use Change::Nothing;
    use life::{Failure as F, Outcome as O};
    for raw in [None, Some(" B.")] {
        exercise(
            0,
            raw,
            3,
            End::Interrupted,
            Nothing,
            Err(ErrAt::Trace(F::AfterRead)),
        );
    }
    exercise(
        0,
        None,
        0,
        End::Closed,
        Nothing,
        Err(ErrAt::NoSignal(O::NoDelivery)),
    );
    exercise(
        0,
        None,
        4,
        End::Closed,
        Nothing,
        Err(ErrAt::NoSignal(O::Recorded(suffix::Outcome::Loss))),
    );
    exercise(
        0,
        Some(""),
        4,
        End::Closed,
        Nothing,
        Err(ErrAt::NoSignal(O::Recorded(suffix::Outcome::Empty))),
    );
    exercise(
        0,
        Some(" B."),
        4,
        End::Open,
        Nothing,
        Err(ErrAt::Trace(F::Open)),
    );
    exercise(
        0,
        Some(" B."),
        4,
        End::Interrupted,
        Nothing,
        Err(ErrAt::Interrupted),
    );
}

#[test]
fn an_ambiguous_long_anchor_never_reaches_observation() {
    run(0, false, true, false, |_, goal, item, e| {
        let reg = Registration {
            choice: choice(e, 0),
            joint: e.joint.pin,
            offer: OFFER,
            probe: PROBE,
        };
        let p = reg.pin().unwrap();
        assert_eq!(
            control::freeze(p, reg, goal, item, e).err(),
            Some(ErrAt::Cross(cross::Error::Ambiguous(1)))
        );
        let mut cut = e;
        cut.ledger.records = &e.ledger.records[..13];
        assert_eq!(
            control::freeze(p, reg, goal, item, cut).err(),
            Some(ErrAt::Cross(cross::Error::Ledger(
                verum_proof::paid_provenance::renaming::Failure::Missing(13)
            )))
        );
    });
}
