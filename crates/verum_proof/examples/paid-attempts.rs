//! Check a preregistered sender inventory against an independently retained
//! commit ledger and a separately submitted sequence of callbacks.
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
    ffi::OsStr,
    fs::File,
    io::{self, Read, Write},
    process::ExitCode,
};

use verum_proof::{paid_attempts as model, paid_lifecycle as life, paid_suffix as core};
use wire::Object;

fn identity() -> Value {
    let mut h = blake3::Hasher::new_derive_key("Verum paid attempts checker v1");
    h.update(core::checker_identity().as_bytes());
    for text in [
        model::PROFILE,
        life::PROFILE,
        include_str!("paid-attempts.rs"),
        include_str!("credit_wire/mod.rs"),
        include_str!("graph_replay/wire.rs"),
        include_str!("../src/paid_attempts.rs"),
        include_str!("../src/paid_lifecycle.rs"),
    ] {
        h.update(&(text.len() as u64).to_le_bytes());
        h.update(text.as_bytes());
    }
    json!({"profile":model::PROFILE,"checker":h.finalize().to_hex().as_str()})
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

fn check_identity(profile: &str, checker: &str, response: &Value) -> Result<()> {
    if response["profile"] != profile {
        return Err(Reject::ProfileMismatch);
    }
    if response["checker"] != checker {
        return Err(Reject::CheckerMismatch);
    }
    Ok(())
}

fn pin(value: &OsStr) -> Result<&str> {
    let s = value.to_str().ok_or(Reject::Malformed)?;
    hash(s)?;
    Ok(s)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, tag = "kind", rename_all = "snake_case")]
enum Action {
    Publish {
        pin: Name,
        probe: Name,
    },
    Ack {
        pin: Name,
    },
    Read {
        pin: Name,
        probe: Name,
        #[serde(deserialize_with = "nullable")]
        reply: Option<Name>,
    },
    Record {
        pin: Name,
        probe: Name,
        #[serde(deserialize_with = "nullable")]
        reply: Option<Name>,
    },
    Commit {
        id: Name,
        cost: u64,
        observed_sha256: Name,
        source_pin_sha256: Name,
    },
}

impl Action {
    fn event(&self) -> Result<model::Action<'_>> {
        let event = match self {
            Self::Commit {
                id,
                cost,
                observed_sha256,
                source_pin_sha256,
            } => {
                return Ok(model::Action::Commit {
                    id,
                    cost: *cost,
                    observed: hash(observed_sha256)?,
                    source_pin: hash(source_pin_sha256)?,
                });
            }
            Self::Publish { pin, probe } => life::Event::Publish { pin, probe },
            Self::Ack { pin } => life::Event::Ack { pin },
            Self::Read { pin, probe, reply } => life::Event::Read(life::Reply {
                pin,
                probe,
                raw: reply.as_deref(),
            }),
            Self::Record { pin, probe, reply } => life::Event::Record(life::Reply {
                pin,
                probe,
                raw: reply.as_deref(),
            }),
        };
        Ok(model::Action::Callback(event))
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Run {
    sender: Name,
    instance: Name,
}
impl Run {
    fn fields(&self) -> model::Run<'_> {
        model::Run {
            sender: &self.sender,
            instance: &self.instance,
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Prior {
    profile: Name,
    checker: Name,
    run: Object<Run>,
    attempts: Rows<Object<Attempt>, 128>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Attempt {
    key: Name,
    cost: u64,
    context: Object<Context>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Journal {
    profile: Name,
    checker: Name,
    prior_blake3: Name,
    run: Object<Run>,
    #[serde(deserialize_with = "nullable")]
    closed_at: Option<usize>,
    rows: Rows<Object<Committed>, 128>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Committed {
    key: Name,
    id: Name,
    cost: u64,
    read_at: usize,
    committed_at: usize,
    suffix: Object<Approved>,
    trace_blake3: Name,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Submitted {
    run: Object<Run>,
    claims: Rows<Object<Claim>, 128>,
    events: Rows<Object<Event>, 640>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Event {
    ordinal: usize,
    key: Name,
    action: Object<Action>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Claim {
    key: Name,
    commit: Name,
    source: Name,
    row: Object<Submission>,
}

// Keep transport rejection separate from the replayed channel outcome.
// attempt and event are zero-based indices. Wire ordinals start at one.
fn failure(r: &mut Value, e: model::Failure) {
    use model::Failure::*;
    let (code, i) = match e {
        Limit => ("resource_exhausted", None),
        Open => ("open", None),
        RunMismatch => ("run_mismatch", None),
        InvalidInventory => ("invalid_inventory", None),
        DuplicateKey(i) => ("duplicate_key", Some(i)),
        DuplicateCommit(i) => ("duplicate_commit", Some(i)),
        Incomplete => ("incomplete", None),
        Horizon => ("horizon", None),
        Instance(i) => ("instance_mismatch", Some(i)),
        Cost(i) => ("cost_mismatch", Some(i)),
        Context(i) => ("context_mismatch", Some(i)),
        Order(n) => {
            r["event"] = json!(n);
            ("order", Some(n / 5))
        }
        BeforeCommit(i) => ("before_commit", Some(i)),
        Commit(i) => ("commit_mismatch", Some(i)),
        Claim(i) => ("claim_mismatch", Some(i)),
        Lifecycle(i, f) => {
            use life::Failure as F;
            match f {
                F::Order(j) | F::Pin(j) | F::Probe(j) => r["event"] = json!(i * 5 + j),
                _ => {}
            }
            let s = match f {
                F::ResourceExhausted => "resource_exhausted",
                F::TraceMismatch => "trace_mismatch",
                F::Order(_) => "callback_order",
                F::Pin(_) => "callback_pin",
                F::Probe(_) => "callback_probe",
                F::ChangedReply => "changed_reply",
                F::JournalMismatch => "journal_mismatch",
                F::Source(inner) => reason(inner),
                F::BeforePublish => "before_publish",
                F::BeforeAck => "before_ack",
                F::BeforeRead => "before_read",
                F::AfterRead => "after_read",
                F::Open => "open",
            };
            (s, Some(i))
        }
    };
    if let Some(n) = i {
        r["attempt"] = json!(n);
    }
    r["reason"] = json!(code);
}
fn result(outcome: core::Outcome) -> &'static str {
    match outcome {
        core::Outcome::Missing => "missing",
        core::Outcome::Loss => "loss",
        core::Outcome::Empty => "empty",
        core::Outcome::Projected => "projected",
        core::Outcome::Unmeasured => "unmeasured",
    }
}

fn decode<T: DeserializeOwned>(
    reader: impl Read,
    expected: Option<&str>,
    digest: &mut Value,
) -> Result<T> {
    let mut actual = None;
    let bytes = frame(reader, &mut actual)?;
    *digest = json!(actual);
    if expected.is_some_and(|p| actual.as_deref() != Some(p)) {
        return Err(Reject::ApprovalMismatch);
    }
    object(&bytes)
}

fn replay(p: &OsStr, ppin: &OsStr, after: Option<(&OsStr, &OsStr)>, r: &mut Value) -> Result<()> {
    r["stage"] = json!("prior");
    let prior_hash = pin(ppin)?;
    let p: Prior = decode(
        File::open(p).map_err(|_| Reject::Io)?,
        Some(prior_hash),
        &mut r["prior_blake3"],
    )?;
    check_identity(&p.profile, &p.checker, r)?;
    let attempts = p
        .attempts
        .get()?
        .iter()
        .map(|Object(a)| model::Attempt {
            key: &a.key,
            cost: a.cost,
            context: a.context.0.fields(),
        })
        .collect::<Box<[_]>>();
    let frozen = match model::freeze(p.run.0.fields(), &attempts) {
        Ok(v) => v,
        Err(e) => {
            failure(r, e);
            return Ok(());
        }
    };
    let Some((j, jpin)) = after else {
        r["outcome"] = json!("frozen");
        r["count"] = json!(attempts.len());
        return Ok(());
    };
    r["stage"] = json!("journal");
    let j: Journal = decode(
        File::open(j).map_err(|_| Reject::Io)?,
        Some(pin(jpin)?),
        &mut r["journal_blake3"],
    )?;
    check_identity(&j.profile, &j.checker, r)?;
    if j.prior_blake3.as_ref() != prior_hash {
        r["reason"] = json!("prior_mismatch");
        return Ok(());
    }
    let rows = j
        .rows
        .get()?
        .iter()
        .map(|Object(t)| {
            Ok(model::Committed {
                key: &t.key,
                id: &t.id,
                cost: t.cost,
                read_at: t.read_at,
                committed_at: t.committed_at,
                approval: life::Approval {
                    suffix: t.suffix.0.approval()?,
                    trace_blake3: hash(&t.trace_blake3)?,
                },
            })
        })
        .collect::<Result<Box<[_]>>>()?;
    let journal = model::Journal {
        run: j.run.0.fields(),
        rows: &rows,
        closed_at: j.closed_at,
    };
    r["stage"] = json!("evidence");
    let e: Submitted = decode(io::stdin().lock(), None, &mut r["evidence_blake3"])?;
    let events = e
        .events
        .get()?
        .iter()
        .map(|Object(t)| {
            Ok(model::Event {
                ordinal: t.ordinal,
                key: &t.key,
                action: t.action.0.event()?,
            })
        })
        .collect::<Result<Box<[_]>>>()?;
    let claims = e
        .claims
        .get()?
        .iter()
        .map(|Object(t)| model::Claim {
            key: &t.key,
            commit: &t.commit,
            evidence: t.row.0.evidence(&t.source),
        })
        .collect::<Box<[_]>>();
    r["stage"] = json!("verify");
    let submitted = model::Submitted {
        run: e.run.0.fields(),
        events: &events,
        claims: &claims,
    };
    match frozen.verify(journal, submitted) {
        Err(e) => failure(r, e),
        Ok(checked) => {
            r["outcome"] = json!("matched");
            r["closed_at"] = json!(checked.closed_at);
            r["rows"] = Value::Array(
                checked
                    .rows
                    .iter()
                    .map(|x| {
                        json!({
                            "key":x.key,"commit":x.commit,"result":result(x.result)
                        })
                    })
                    .collect(),
            );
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
                || (flag == "--replay" && rest.len() == 2) =>
        {
            response["outcome"] = json!("unknown");
            response["decision"] = Value::Null;
            response["execution"] = json!("not_checked");
            response["payment"] = json!("not_checked");
            response["delivery"] = json!("not_checked");
            let after = match rest {
                [j, jpin] => Some((j.as_os_str(), jpin.as_os_str())),
                _ => None,
            };
            if let Err(error) = replay(p, ppin, after, &mut response) {
                response["reason"] = json!(error);
            }
            match response["outcome"].as_str() {
                Some("frozen" | "matched") => 0,
                _ => 1,
            }
        }
        _ => {
            eprintln!(
                "usage: paid-attempts --identity | --freeze P PPIN | --replay P PPIN J JPIN < E"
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
