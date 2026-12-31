//! Replay an independently pinned finite-reader claim or channel transcript.
//! See README.md for the wire format and the scope of each result.
#[allow(dead_code)]
#[path = "../credit_wire/mod.rs"]
mod credit_wire;
mod lifecycle;
mod prior;
mod readers;
#[allow(dead_code)]
#[path = "../graph_replay/wire.rs"]
mod wire;
#[cfg(test)]
#[path = "../../tests/paid_replay/wire.rs"]
mod wire_tests;

use credit_wire::{Name, Reject, Result, Rows, frame, hash};
use serde::{Deserialize, Deserializer, de::DeserializeOwned};
use serde_json::{Value, json};
use std::{
    env,
    ffi::OsStr,
    fs::File,
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_proof::paid_suffix as core;
use wire::Object;

#[derive(Clone, Copy)]
enum Profile {
    Prior,
    Readers,
    Lifecycle,
}
impl Profile {
    fn parse(flag: &OsStr) -> Option<Self> {
        match flag.to_str()? {
            "prior" => Some(Self::Prior),
            "readers" => Some(Self::Readers),
            "lifecycle" => Some(Self::Lifecycle),
            _ => None,
        }
    }
    fn identity(self) -> Value {
        let profile = match self {
            Self::Prior => verum_proof::paid_prior::PROFILE,
            Self::Readers => verum_proof::paid_readers::PROFILE,
            Self::Lifecycle => verum_proof::paid_lifecycle::PROFILE,
        };
        let mut h = blake3::Hasher::new_derive_key("Verum paid replay client v1");
        h.update(core::checker_identity().as_bytes());
        for text in [
            profile,
            include_str!("../credit_wire/mod.rs"),
            include_str!("../graph_replay/wire.rs"),
            include_str!("main.rs"),
            include_str!("readers.rs"),
            include_str!("lifecycle.rs"),
            include_str!("prior.rs"),
            include_str!("../../src/paid_prior.rs"),
            include_str!("../../src/paid_readers.rs"),
            include_str!("../../src/paid_lifecycle.rs"),
        ] {
            h.update(&(text.len() as u64).to_le_bytes());
            h.update(text.as_bytes());
        }
        json!({"profile":profile,"checker":h.finalize().to_hex().as_str()})
    }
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

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request<G> {
    profile: Name,
    checker: Name,
    suffix: Object<Approved>,
    goal: Object<G>,
}

fn request<G: DeserializeOwned>(bytes: &[u8], identity: &Value) -> Result<(Approved, G)> {
    let request: Request<G> = object(bytes)?;
    if identity["profile"] != request.profile.as_ref() {
        return Err(Reject::ProfileMismatch);
    }
    if identity["checker"] != request.checker.as_ref() {
        return Err(Reject::CheckerMismatch);
    }
    Ok((request.suffix.0, request.goal.0))
}

enum Goal {
    Prior(prior::Prior),
    Readers(readers::Goal),
    Lifecycle([u8; 32]),
}

impl Approved {
    fn approval(&self) -> Result<core::Approval<'_>> {
        let a = self;
        Ok(core::Approval {
            profile: core::PROFILE,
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
        })
    }
}
impl Submission {
    fn evidence<'a>(&'a self, source: &'a str) -> core::Evidence<'a> {
        core::Evidence {
            context: self.context.0.fields(),
            source,
            record: self.record.0.value(),
            raw_bytes: self.raw_bytes.0.range(),
            observation_bytes: self.observation_bytes.as_ref().map(|x| x.0.range()),
            signal: self.signal.as_deref(),
        }
    }
}

fn verify(
    profile: Profile,
    prior: Option<(&OsStr, &OsStr)>,
    path: &OsStr,
    pin: &str,
    source: &OsStr,
    reply: &mut Value,
) -> Result<()> {
    let registered = match (profile, prior) {
        (Profile::Prior, Some((path, digest))) => {
            let Some(p) = prior::load(path, digest, reply)? else {
                return Ok(());
            };
            Some(p)
        }
        (Profile::Prior, None) | (_, Some(_)) => return Err(Reject::Malformed),
        _ => None,
    };
    hash(pin)?;
    let bytes = read_frame(
        File::open(path).map_err(|_| Reject::Io)?,
        reply,
        "approval_blake3",
    )?;
    if reply["approval_blake3"] != pin {
        return Err(Reject::ApprovalMismatch);
    }
    let (a, goal) = match profile {
        Profile::Prior => {
            let (a, link) = request::<prior::Link>(&bytes, reply)?;
            let p = registered.ok_or(Reject::Malformed)?;
            if !p.bind(&a, &link, reply)? {
                return Ok(());
            }
            (a, Goal::Prior(p))
        }
        Profile::Readers => {
            let (a, g) = request::<readers::Goal>(&bytes, reply)?;
            g.validate()?;
            (a, Goal::Readers(g))
        }
        Profile::Lifecycle => {
            let (a, g) = request::<lifecycle::Goal>(&bytes, reply)?;
            (a, Goal::Lifecycle(hash(&g.trace_blake3)?))
        }
    };
    let approval = a.approval()?;
    let source = read_frame(
        File::open(source).map_err(|_| Reject::Io)?,
        reply,
        "source_blake3",
    )?;
    if reply["source_blake3"] != a.source_blake3.as_ref() {
        reply["reason"] = json!("source_mismatch");
        return Ok(());
    }
    let source = std::str::from_utf8(&source).map_err(|_| Reject::Malformed)?;
    let evidence = read_frame(io::stdin().lock(), reply, "evidence_blake3")?;
    match goal {
        Goal::Prior(p) => {
            let row: Submission = object(&evidence)?;
            p.replay(approval, row.evidence(source), reply)
        }
        Goal::Readers(goal) => {
            let row: Submission = object(&evidence)?;
            readers::replay(&goal, approval, row.evidence(source), reply)
        }
        Goal::Lifecycle(digest) => {
            lifecycle::replay(digest, approval, source, object(&evidence)?, reply)
        }
    }
}

fn run(profile: Profile, args: &[std::ffi::OsString]) -> ExitCode {
    let mut response = profile.identity();
    let rc = match args {
        [flag, _] if flag == "--identity" => 0,
        [flag, _, prefix @ .., approval, pin, source] if flag == "--replay" => {
            let prior = match (profile, prefix) {
                (Profile::Prior, [p, hash]) => Some((p.as_os_str(), hash.as_os_str())),
                (Profile::Readers | Profile::Lifecycle, []) => None,
                _ => return usage(),
            };
            response["outcome"] = json!("unknown");
            response["decision"] = Value::Null;
            response["execution"] = json!("not_checked");
            response["payment"] = json!("not_checked");
            if let Err(error) = verify(
                profile,
                prior,
                approval,
                pin.to_str().unwrap_or(""),
                source,
                &mut response,
            ) {
                response["reason"] = json!(error);
                response["outcome"] = json!("unknown");
            }
            match response["outcome"].as_str() {
                Some(
                    "unique" | "ambiguous" | "reader_excluded" | "frame_excluded" | "no_copy"
                    | "recorded" | "closed_empty" | "measured" | "unmeasured",
                ) => 0,
                Some("refuted") => 3,
                _ => 1,
            }
        }
        _ => return usage(),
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

fn usage() -> ExitCode {
    eprintln!(
        "usage: paid-replay --identity PROFILE | --replay PROFILE APPROVAL PIN SOURCE < EVIDENCE\nPROFILE is readers or lifecycle, --identity also accepts prior\n       paid-replay --replay prior P PPIN APPROVAL PIN SOURCE < EVIDENCE"
    );
    ExitCode::from(2)
}
fn main() -> ExitCode {
    let args: Box<[_]> = env::args_os().skip(1).collect();
    match args.get(1).and_then(|s| Profile::parse(s)) {
        Some(profile) => run(profile, &args),
        None => usage(),
    }
}
