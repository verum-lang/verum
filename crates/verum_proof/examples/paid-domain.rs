//! Verum one-word paid reader domain. Freeze a full external roster before
//! receiving a reply. Re-validate the identical roster before replay.
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;
use credit_wire::{Name, Reject, Result, Rows, frame, hash};
use serde::{Deserialize, Deserializer, de::DeserializeOwned};
use serde_json::{Value, json};
use std::{
    env,
    ffi::{OsStr, OsString},
    fs::File,
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_proof::{
    paid_domain::{self as domain, Failure, Registration, Support},
    paid_prior::{Outcome, Prediction},
    paid_readers::Candidate,
    paid_suffix as core,
};
use wire::Object;

fn identity() -> Value {
    let mut h = blake3::Hasher::new_derive_key("Verum reader domain checker v1");
    h.update(core::checker_identity().as_bytes());
    for text in [
        domain::PROFILE,
        include_str!("paid-domain.rs"),
        include_str!("credit_wire/mod.rs"),
        include_str!("graph_replay/wire.rs"),
        include_str!("../src/paid_domain.rs"),
        include_str!("../src/paid_prior.rs"),
        include_str!("../src/paid_readers.rs"),
    ] {
        h.update(&(text.len() as u64).to_le_bytes());
        h.update(text.as_bytes());
    }
    json!({"profile":domain::PROFILE,"checker":h.finalize().to_hex().as_str()})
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

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CopySite {
    address: Object<Span>,
    signal: Name,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Forecast {
    id: Name,
    signal: Name,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Witness {
    id: Name,
    sites: Rows<Object<Span>, 128>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Prior {
    profile: Name,
    checker: Name,
    context: Object<Context>,
    prefix_end: usize,
    expected: Object<Frame>,
    copies: Rows<Object<CopySite>, 128>,
    predictions: Rows<Object<Forecast>, 128>,
    support: Rows<Object<Witness>, 128>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Link {
    prior_blake3: Name,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    profile: Name,
    checker: Name,
    goal: Object<Link>,
    suffix: Object<Approved>,
}

fn check_identity(profile: &str, checker: &str, response: &Value) -> Result<()> {
    if response["profile"] != profile {
        return Err(Reject::ProfileMismatch);
    }
    if response["checker"] != checker {
        return Err(Reject::CheckerMismatch);
    }
    Ok(())
}

fn refuse(response: &mut Value, why: Failure) {
    let code = match why {
        Failure::Unsupported => "unsupported",
        Failure::Limit => "resource_exhausted",
        Failure::Boundary => "prefix_end_mismatch",
        Failure::Inventory => "invalid_inventory",
        Failure::Roster => "invalid_roster",
        Failure::Context => "invalid_context",
        Failure::Support(i) => {
            response["prediction"] = json!(i);
            "invalid_support"
        }
        Failure::Frame => "frame_mismatch",
        Failure::Source(error) => reason(error),
        Failure::NoProjection(record) => {
            response["source_binding"] = json!("checked");
            response["record"] = json!(match record {
                core::Outcome::Missing => "missing",
                core::Outcome::Loss => "loss",
                core::Outcome::Empty => "empty",
                core::Outcome::Unmeasured => "received_unmeasured",
                core::Outcome::Projected => "projected",
            });
            "no_projection"
        }
    };
    response["reason"] = json!(code);
}

fn pin(value: &OsStr) -> Result<&str> {
    let s = value.to_str().ok_or(Reject::Malformed)?;
    hash(s)?;
    Ok(s)
}

fn replay(path: &OsStr, prior_pin: &OsStr, args: &[OsString], reply: &mut Value) -> Result<()> {
    reply["stage"] = json!("prior");
    let ppin = pin(prior_pin)?;
    let bytes = read_frame(
        File::open(path).map_err(|_| Reject::Io)?,
        reply,
        "prior_blake3",
    )?;
    if reply["prior_blake3"] != ppin {
        reply["reason"] = json!("prior_mismatch");
        return Ok(());
    }
    let p = object::<Prior>(&bytes)?;
    check_identity(&p.profile, &p.checker, reply)?;
    let copies = p
        .copies
        .get()?
        .iter()
        .map(|Object(c)| Candidate {
            address: c.address.0.range(),
            signal: &c.signal,
        })
        .collect::<Box<[_]>>();
    let predictions = p
        .predictions
        .get()?
        .iter()
        .map(|Object(r)| Prediction {
            id: &r.id,
            signal: &r.signal,
        })
        .collect::<Box<[_]>>();
    let witnesses = p.support.get()?;
    let sets = witnesses
        .iter()
        .map(|Object(w)| {
            Ok(w.sites
                .get()?
                .iter()
                .map(|s| s.0.range())
                .collect::<Box<[_]>>())
        })
        .collect::<Result<Box<[_]>>>()?;
    let support = witnesses
        .iter()
        .zip(sets.iter())
        .map(|(Object(w), sites)| Support { id: &w.id, sites })
        .collect::<Box<[_]>>();
    let registration = Registration {
        context: p.context.0.fields(),
        prefix_end: p.prefix_end,
        expected: core::Frame {
            before: &p.expected.0.before,
            after: &p.expected.0.after,
        },
        copies: &copies,
        predictions: &predictions,
        support: &support,
    };
    let frozen = match domain::freeze(registration) {
        Ok(frozen) => frozen,
        Err(error) => {
            refuse(reply, error);
            return Ok(());
        }
    };
    reply["prefix_end"] = json!(p.prefix_end);
    reply["copies"] = json!(copies.len());
    reply["predictions"] = json!(predictions.len());
    if args.is_empty() {
        reply["outcome"] = json!("frozen");
        return Ok(());
    }
    let [approved, approval_pin, source] = args else {
        return Err(Reject::Malformed);
    };
    reply["stage"] = json!("approval");
    let approved_pin = pin(approval_pin)?;
    let bytes = read_frame(
        File::open(approved).map_err(|_| Reject::Io)?,
        reply,
        "approval_blake3",
    )?;
    if reply["approval_blake3"] != approved_pin {
        return Err(Reject::ApprovalMismatch);
    }
    let a = object::<Request>(&bytes)?;
    check_identity(&a.profile, &a.checker, reply)?;
    hash(&a.goal.0.prior_blake3)?;
    if a.goal.0.prior_blake3.as_ref() != ppin {
        reply["reason"] = json!("prior_link_mismatch");
        return Ok(());
    }
    let approval = a.suffix.0.approval()?;
    if approval.context != registration.context {
        reply["reason"] = json!("prior_context_mismatch");
        return Ok(());
    }
    reply["stage"] = json!("source");
    let bytes = read_frame(
        File::open(source).map_err(|_| Reject::Io)?,
        reply,
        "source_blake3",
    )?;
    if reply["source_blake3"] != a.suffix.0.source_blake3.as_ref() {
        reply["reason"] = json!("source_mismatch");
        return Ok(());
    }
    let text = std::str::from_utf8(&bytes).map_err(|_| Reject::Malformed)?;
    reply["stage"] = json!("evidence");
    let e = object::<Submission>(&read_frame(io::stdin().lock(), reply, "evidence_blake3")?)?;
    let outcome = match frozen.classify(approval, e.evidence(text)) {
        Ok(result) => result,
        Err(error) => {
            refuse(reply, error);
            return Ok(());
        }
    };
    reply["source_binding"] = json!("checked");
    reply["projection"] = json!("checked");
    match outcome {
        Outcome::NoCopy => {
            reply["outcome"] = json!("unmeasured");
            reply["basis"] = json!("no_copy");
            reply["prediction_status"] = json!("unchanged");
        }
        Outcome::Measured {
            candidates,
            survivors,
        } => {
            let sites = copies
                .iter()
                .enumerate()
                .filter(|(i, _)| candidates & (1u128 << i) != 0)
                .map(
                    |(index, c)| json!({"index":index,"start":c.address.start,"end":c.address.end}),
                )
                .collect::<Box<[_]>>();
            let kept = (0..predictions.len())
                .filter(|i| survivors & (1u128 << i) != 0)
                .collect::<Box<[_]>>();
            reply["outcome"] = json!("measured");
            reply["sites"] = json!(sites);
            reply["survivors"] = json!(kept);
            reply["signal"] = json!(approval.signal);
            reply["prediction_status"] = json!(if kept.is_empty() {
                "all_refuted"
            } else {
                "consistent"
            });
        }
        Outcome::FrameExcluded => {
            // This fixed exact-frame profile has no positive exclusion rule.
            reply["reason"] = json!("frame_mismatch");
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    let args: Box<[_]> = env::args_os().skip(1).collect();
    let mut response = identity();
    let rc = match args.as_ref() {
        [flag] if flag == "--identity" => 0,
        [flag, p, ppin, rest @ ..]
            if (flag == "--freeze" && rest.is_empty())
                || (flag == "--replay" && rest.len() == 3) =>
        {
            response["outcome"] = json!("unknown");
            response["decision"] = Value::Null;
            response["execution"] = json!("not_checked");
            response["payment"] = json!("not_checked");
            if let Err(error) = replay(p, ppin, rest, &mut response) {
                response["reason"] = json!(error);
            }
            match response["outcome"].as_str() {
                Some("frozen" | "measured" | "unmeasured") => 0,
                _ => 1,
            }
        }
        _ => {
            eprintln!(
                "usage: paid-domain --identity | --freeze P PPIN | --replay P PPIN A PIN SOURCE < E"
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
