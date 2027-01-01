//! Recheck the fixed physical cross-width witness before touching stdin.
//! Only the complete, independently approved control transcript can release
//! the short-side copy. No payment or delivery attestation.
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
#[allow(dead_code)]
mod embedding_anchor;
mod embedding_cross;
#[allow(dead_code)]
mod renaming_wire;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;

use credit_wire::{Name, Reject, Result, Rows, hash};
use embedding_anchor::output;
use embedding_cross as cross;
use renaming_wire as rw;
use serde::{Deserialize, Deserializer};
use serde_json::{Value, json};
use std::{env, ffi::OsString, fs::File, io, process::ExitCode};
use verum_proof::{
    one_loss_source::RULE, paid_embedding_cross_control as control, paid_lifecycle as life,
    paid_suffix as suffix,
};

fn identity() -> Result<Value> {
    let inner = cross::identity()?;
    let digest = rw::checker(
        "Verum ASCII embedding cross control checker v1",
        &[
            control::PROFILE,
            inner["checker"].as_str().ok_or(Reject::Malformed)?,
            life::PROFILE,
            include_str!("paid-embedding-cross-control.rs"),
            include_str!("../src/paid_embedding_cross_control.rs"),
            include_str!("../src/paid_lifecycle.rs"),
        ],
    );
    Ok(json!({"profile":control::PROFILE,"checker":digest.to_hex().as_str(),"cross":inner}))
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum Callback {
    Publish(Name, Name),
    Ack(Name),
    Read(Name, Name, Option<Name>),
    Record(Name, Name, Option<Name>),
}
impl Callback {
    fn event(&self) -> life::Event<'_> {
        match self {
            Self::Publish(pin, probe) => life::Event::Publish { pin, probe },
            Self::Ack(pin) => life::Event::Ack { pin },
            Self::Read(pin, probe, raw) => life::Event::Read(life::Reply {
                pin,
                probe,
                raw: raw.as_deref(),
            }),
            Self::Record(pin, probe, raw) => life::Event::Record(life::Reply {
                pin,
                probe,
                raw: raw.as_deref(),
            }),
        }
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum Entry {
    Missing,
    Loss,
    Received(Name),
}

// These fields must be present even when no reply was recorded.
fn nullable<'de, D: Deserializer<'de>, T: Deserialize<'de>>(
    d: D,
) -> std::result::Result<Option<T>, D::Error> {
    Option::<T>::deserialize(d)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct History {
    profile: Name,
    checker: Name,
    registration: Name,
    source: Name,
    raw: [usize; 2],
    record: Entry,
    #[serde(deserialize_with = "nullable")]
    observed: Option<Name>,
    #[serde(deserialize_with = "nullable")]
    source_pin: Option<Name>,
    #[serde(deserialize_with = "nullable")]
    observation: Option<[usize; 2]>,
    #[serde(deserialize_with = "nullable")]
    signal: Option<Name>,
    end: Name,
    events: Rows<Callback, 4>,
}

fn span([start, end]: [usize; 2]) -> suffix::Span {
    suffix::Span { start, end }
}

fn refuse(out: &mut Value, e: control::Error) {
    use control::Error as C;
    use life::{Failure as L, Outcome as O};
    use suffix::{Failure as F, Outcome as S};
    let reason = match e {
        C::Cross(e) => return cross::refuse(out, e),
        C::Approval => "approval_mismatch",
        C::History => "history_mismatch",
        C::Context => "context_mismatch",
        C::ControlMismatch => "control_mismatch",
        C::Unsupported => "unsupported",
        C::Interrupted => "interrupted",
        C::Frame => "frame_mismatch",
        C::Limit | C::Trace(L::ResourceExhausted) => "resource_exhausted",
        C::NoSignal(O::NoDelivery) => "no_delivery",
        C::NoSignal(O::Recorded(s)) => match s {
            S::Loss => "loss",
            S::Empty => "empty",
            S::Unmeasured => "unmeasured",
            S::Missing | S::Projected => "incomplete",
        },
        C::Trace(e) => match e {
            L::Source(f) => match f {
                F::ReceiptMismatch => "receipt_mismatch",
                F::SourcePinMismatch => "source_pin_mismatch",
                F::ObservationMismatch => "observation_mismatch",
                F::SignalMismatch => "signal_mismatch",
                F::FrameMismatch => "frame_mismatch",
                F::RawMismatch => "raw_mismatch",
                F::InvalidBoundary => "invalid_boundary",
                F::FactMismatch => "fact_mismatch",
                F::QuestionMismatch => "question_mismatch",
                F::ResourceExhausted => "resource_exhausted",
                F::IncompleteProjection => "incomplete_projection",
                F::UnexpectedProjection => "unexpected_projection",
                F::UnsupportedProjection | F::PartialWord => "unsupported_projection",
                _ => "source_mismatch",
            },
            L::Order(i) | L::Pin(i) | L::Probe(i) => {
                out["event"] = json!(i);
                match e {
                    L::Order(_) => "event_order",
                    L::Pin(_) => "event_pin",
                    _ => "event_probe",
                }
            }
            L::ChangedReply => "changed_reply",
            L::JournalMismatch => "journal_mismatch",
            L::BeforePublish => "before_publish",
            L::BeforeAck => "before_ack",
            L::BeforeRead => "before_read",
            L::AfterRead => "after_read",
            L::Open => "open",
            L::TraceMismatch => "trace_mismatch",
            L::ResourceExhausted => "resource_exhausted",
        },
    };
    out["reason"] = json!(reason);
}

fn observe(
    args: &[OsString],
    id: &Value,
    out: &mut Value,
    token: control::Frozen<'_>,
    context: suffix::Context<'_>,
    rp: [u8; 32],
) -> Result<()> {
    let trace_pin = hash(rw::pin(&args[20])?)?;
    let receipt = hash(rw::pin(&args[21])?)?;
    if control::receipt(rp, trace_pin) != receipt {
        return Err(Reject::ApprovalMismatch);
    }
    let digest = rw::pin(&args[22])?;
    out["stage"] = json!("history");
    let h: History = rw::decode(io::stdin().lock(), &mut out["history_blake3"], Some(digest))?;
    rw::check_identity(&h.profile, &h.checker, id)?;
    if hash(&h.registration)? != rp {
        return Err(Reject::ApprovalMismatch);
    }
    if !h.source.is_ascii() {
        return Err(Reject::Unsupported);
    }
    let end = match h.end.as_ref() {
        "closed" => life::End::Closed,
        "open" => life::End::Open,
        "interrupted" => life::End::Interrupted,
        _ => return Err(Reject::Malformed),
    };
    let events = h
        .events
        .get()?
        .iter()
        .map(Callback::event)
        .collect::<Box<[_]>>();
    let record = match &h.record {
        Entry::Missing => suffix::Record::Missing,
        Entry::Loss => suffix::Record::Loss,
        Entry::Received(value) => suffix::Record::Received(value),
    };
    let frame = matches!(record,suffix::Record::Received(reply) if !reply.is_empty()).then_some(
        suffix::Frame {
            before: " ",
            after: ".",
        },
    );
    let suffix = suffix::Approval {
        profile: suffix::PROFILE,
        context,
        rule: RULE,
        frame,
        source_blake3: blake3::hash(h.source.as_bytes()).into(),
        observed: h.observed.as_deref().map(hash).transpose()?,
        source_pin: h.source_pin.as_deref().map(hash).transpose()?,
        raw: span(h.raw),
        observation: h.observation.map(span),
        signal: h.signal.as_deref(),
    };
    let evidence = suffix::Evidence {
        context,
        source: &h.source,
        record,
        raw_bytes: suffix.raw,
        observation_bytes: suffix.observation,
        signal: suffix.signal,
    };
    match token.observe(
        receipt,
        life::Approval {
            suffix,
            trace_blake3: trace_pin,
        },
        evidence,
        life::Trace {
            events: &events,
            end,
        },
    ) {
        Err(e) => refuse(out, e),
        Ok(record) => {
            out["target"] = cross::copy(record)?;
            out["receipt"] = cross::hex(receipt);
            out["outcome"] = json!("confirmed");
        }
    }
    Ok(())
}

fn run(args: &[OsString], id: &Value, out: &mut Value) -> Result<()> {
    cross::run(
        &args[..15],
        &id["cross"],
        out,
        |digest| {
            rw::decode(
                File::open(&args[15]).map_err(|_| Reject::Io)?,
                digest,
                Some(rw::pin(&args[16])?),
            )
        },
        |_, goal, item, e, out| {
            let reg = control::Registration {
                choice: hash(rw::pin(&args[4])?)?,
                joint: e.joint.pin,
                offer: rw::pin(&args[17])?,
                probe: args[18].to_str().ok_or(Reject::Malformed)?,
            };
            let rp = match reg.pin() {
                Ok(p) => p,
                Err(e) => {
                    refuse(out, e);
                    return Ok(());
                }
            };
            if args.len() == 23 && hash(rw::pin(&args[19])?)? != rp {
                return Err(Reject::ApprovalMismatch);
            }
            let token = match control::freeze(rp, reg, goal, item, e) {
                Ok(v) => v,
                Err(e) => {
                    refuse(out, e);
                    return Ok(());
                }
            };
            if args.len() == 19 {
                out["outcome"] = json!("frozen_control");
            } else {
                let fact = goal.prior.sources[1].facts;
                let ctx = suffix::Context {
                    owner: goal.prior.sources[1].owner,
                    pin: reg.offer,
                    probe: reg.probe,
                    fact,
                    question: item.plan.right.text,
                    question_start: fact.len() + 1,
                    synthesize: false,
                };
                observe(args, id, out, token, ctx, rp)?;
            }
            if out["outcome"] != "unknown" {
                out["registration"] = cross::hex(rp);
            }
            Ok(())
        },
    )
}

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1).take(24).collect::<Box<[_]>>();
    let Ok(id) = identity() else {
        return ExitCode::from(2);
    };
    if args.len() == 1 && args[0] == "--identity" {
        return output(&id, 0);
    }
    if !matches!(
        (args.first().and_then(|a| a.to_str()), args.len()),
        (Some("--freeze"), 19) | (Some("--replay"), 23)
    ) {
        eprintln!(
            "usage: paid-embedding-cross-control --identity | (--freeze | --replay) LESSONS LPIN INDEX CPIN PLAN PPIN SCOPE SPIN ANCHOR HPIN SOURCES DPIN JPIN BPIN PROOF WPIN OFFER PROBE [RPIN TPIN RECEIPT YPIN] < HISTORY"
        );
        return ExitCode::from(2);
    }
    // Both modes require full cross replay on the separately pinned file.
    args[0] = OsString::from("--replay");
    let mut out = json!({"profile":control::PROFILE,"checker":id["checker"],"outcome":"unknown"});
    if let Err(e) = run(&args, &id, &mut out) {
        out["reason"] = json!(e);
    }
    output(&out, u8::from(out["outcome"] == "unknown"))
}
