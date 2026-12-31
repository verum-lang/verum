//! Check the source binding for one paid suffix, independently of policy execution.
//! Usage: paid-suffix --replay APPROVAL APPROVAL_BLAKE3 SOURCE < EVIDENCE
#[allow(dead_code)]
mod credit_wire;
#[path = "graph_replay/wire.rs"]
#[allow(dead_code)]
mod wire;

use credit_wire::{Name, Reject, Result, frame, hash};
use serde::{Deserialize, Deserializer, de::DeserializeOwned};
use serde_json::{Value, json};
use std::{
    env,
    fs::File,
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_proof::paid_suffix as core;
use wire::Object;

fn checker() -> blake3::Hash {
    let mut h = blake3::Hasher::new_derive_key("Verum paid suffix client v1");
    h.update(core::checker_identity().as_bytes());
    for file in [
        include_str!("credit_wire/mod.rs"),
        include_str!("graph_replay/wire.rs"),
        include_str!("paid-suffix.rs"),
    ] {
        h.update(&(file.len() as u64).to_le_bytes());
        h.update(file.as_bytes());
    }
    h.finalize()
}

// Nullable fields have to be present. In particular a missing key cannot
// turn a signal or a source receipt into a legitimate absence.
fn nullable<'de, D: Deserializer<'de>, T: Deserialize<'de>>(
    d: D,
) -> std::result::Result<Option<T>, D::Error> {
    Option::<T>::deserialize(d)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Context {
    owner: Name,
    probe: Name,
    pin: Name,
    fact: Name,
    question: Name,
    question_start: usize,
    synthesize: bool,
}
impl Context {
    fn fields(&self) -> core::Context<'_> {
        core::Context {
            owner: &self.owner,
            probe: &self.probe,
            pin: &self.pin,
            fact: &self.fact,
            question: &self.question,
            question_start: self.question_start,
            synthesize: self.synthesize,
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Span {
    start: usize,
    end: usize,
}
impl Span {
    fn range(&self) -> core::Span {
        core::Span {
            start: self.start,
            end: self.end,
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Frame {
    before: Name,
    after: Name,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Approved {
    profile: Name,
    checker: Name,
    context: Object<Context>,
    source_blake3: Name,
    rule: Name,
    raw_utf16: Object<Span>,
    #[serde(deserialize_with = "nullable")]
    frame: Option<Object<Frame>>,
    #[serde(deserialize_with = "nullable")]
    observed_sha256: Option<Name>,
    #[serde(deserialize_with = "nullable")]
    source_pin_sha256: Option<Name>,
    #[serde(deserialize_with = "nullable")]
    observation_utf16: Option<Object<Span>>,
    #[serde(deserialize_with = "nullable")]
    signal: Option<Name>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "snake_case", tag = "kind")]
enum Record {
    Missing {},
    Loss {},
    Received { reply: Name },
}
impl Record {
    fn value(&self) -> core::Record<'_> {
        match self {
            Self::Missing {} => core::Record::Missing,
            Self::Loss {} => core::Record::Loss,
            Self::Received { reply } => core::Record::Received(reply),
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Submission {
    context: Object<Context>,
    record: Object<Record>,
    raw_bytes: Object<Span>,
    #[serde(deserialize_with = "nullable")]
    observation_bytes: Option<Object<Span>>,
    #[serde(deserialize_with = "nullable")]
    signal: Option<Name>,
}
fn object<T: DeserializeOwned>(bytes: &[u8]) -> Result<T> {
    serde_json::from_slice::<Object<T>>(bytes)
        .map(|x| x.0)
        .map_err(|_| Reject::Malformed)
}

fn read_frame(reader: impl Read, reply: &mut Value, key: &str) -> Result<Box<[u8]>> {
    let mut digest = None;
    let bytes = frame(reader, &mut digest)?;
    reply[key] = json!(digest);
    Ok(bytes.into_boxed_slice())
}

fn verify(
    approval: &std::ffi::OsStr,
    pin: &str,
    path: &std::ffi::OsStr,
    reply: &mut Value,
) -> Result<()> {
    hash(pin)?;
    let bytes = read_frame(
        File::open(approval).map_err(|_| Reject::Io)?,
        reply,
        "approval_blake3",
    )?;
    if reply["approval_blake3"] != pin {
        return Err(Reject::ApprovalMismatch);
    }
    let a: Approved = object(&bytes)?;
    if a.profile.as_ref() != core::PROFILE {
        return Err(Reject::ProfileMismatch);
    }
    if reply["checker"] != a.checker.as_ref() {
        return Err(Reject::CheckerMismatch);
    }
    let approval = core::Approval {
        profile: &a.profile,
        context: a.context.0.fields(),
        source_blake3: hash(&a.source_blake3)?,
        observed: a.observed_sha256.as_deref().map(hash).transpose()?,
        source_pin: a.source_pin_sha256.as_deref().map(hash).transpose()?,
        rule: &a.rule,
        raw: a.raw_utf16.0.range(),
        frame: a.frame.as_ref().map(|f| core::Frame {
            before: &f.0.before,
            after: &f.0.after,
        }),
        observation: a.observation_utf16.as_ref().map(|x| x.0.range()),
        signal: a.signal.as_deref(),
    };
    let bytes = read_frame(
        File::open(path).map_err(|_| Reject::Io)?,
        reply,
        "source_blake3",
    )?;
    if reply["source_blake3"] != a.source_blake3.as_ref() {
        reply["reason"] = json!("source_mismatch");
        return Ok(());
    }
    let source = std::str::from_utf8(&bytes).map_err(|_| Reject::Malformed)?;
    let e: Submission = object(&read_frame(io::stdin().lock(), reply, "evidence_blake3")?)?;
    let evidence = core::Evidence {
        context: e.context.0.fields(),
        source,
        record: e.record.0.value(),
        raw_bytes: e.raw_bytes.0.range(),
        observation_bytes: e.observation_bytes.as_ref().map(|x| x.0.range()),
        signal: e.signal.as_deref(),
    };
    use core::Outcome;
    let kind = match core::check(approval, evidence) {
        Ok(x) => x,
        Err(error) => {
            reply["reason"] = json!(reason(error));
            return Ok(());
        }
    };
    reply["source_binding"] = json!("checked");
    reply["record"] = json!(match kind {
        Outcome::Missing => "missing",
        Outcome::Loss => "loss",
        Outcome::Empty => "empty",
        Outcome::Projected => "projected",
        Outcome::Unmeasured => "received_unmeasured",
    });
    if kind == Outcome::Unmeasured {
        reply["reason"] = json!("unseen_frame");
        reply["projection"] = json!("unmeasured");
        return Ok(());
    }
    reply["outcome"] = json!("checked_source");
    reply["projection"] = json!(if kind == Outcome::Projected {
        "checked"
    } else {
        "not_applicable"
    });
    Ok(())
}

fn reason(failure: core::Failure) -> &'static str {
    use core::Failure::*;
    match failure {
        UnsupportedProfile => "unsupported_profile",
        UnsupportedRule => "unsupported_rule",
        ResourceExhausted => "resource_exhausted",
        InvalidContext => "invalid_context",
        OwnerMismatch => "owner_mismatch",
        ProbeMismatch => "probe_mismatch",
        PinMismatch => "pin_mismatch",
        FactMismatch => "fact_mismatch",
        QuestionMismatch => "question_mismatch",
        QuestionStartMismatch => "question_start_mismatch",
        SynthesisMismatch => "synthesis_mismatch",
        SourceMismatch => "source_mismatch",
        ReceiptMismatch => "receipt_mismatch",
        SourcePinMismatch => "source_pin_mismatch",
        InvalidBoundary => "invalid_boundary",
        RawMismatch => "raw_mismatch",
        IncompleteProjection => "incomplete_projection",
        UnexpectedProjection => "unexpected_projection",
        ObservationMismatch => "observation_mismatch",
        FrameMismatch => "frame_mismatch",
        PartialWord => "partial_word",
        UnsupportedProjection => "unsupported_projection",
        SignalMismatch => "signal_mismatch",
    }
}

fn main() -> ExitCode {
    let args: Box<[_]> = env::args_os().skip(1).collect();
    let mut response = json!({"profile":core::PROFILE,"checker":checker().to_hex().as_str()});
    let rc = match args.as_ref() {
        [flag] if flag == "--identity" => 0,
        [flag, approval, pin, source] if flag == "--replay" => {
            response["outcome"] = json!("unknown");
            response["projection"] = json!("unknown");
            response["execution"] = json!("not_checked");
            response["payment"] = json!("not_checked");
            if let Err(error) = verify(approval, pin.to_str().unwrap_or(""), source, &mut response)
            {
                response["reason"] = json!(error);
            }
            u8::from(response["outcome"] == "unknown")
        }
        _ => {
            eprintln!(
                "usage: paid-suffix --identity | --replay APPROVAL APPROVAL_BLAKE3 SOURCE < EVIDENCE"
            );
            return ExitCode::from(2);
        }
    };
    let mut out = io::stdout().lock();
    if serde_json::to_writer(&mut out, &response).is_err()
        || out.write_all(b"\n").is_err()
        || out.flush().is_err()
    {
        return ExitCode::from(2);
    }
    ExitCode::from(rc)
}
