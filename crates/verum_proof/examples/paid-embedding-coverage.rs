//! Ordered pre-read approvals and one shared second observation.
//! The first cross packet supplies common lessons, scene and all anchor
//! bindings. Other rules retain distinct physical ledgers and external pins.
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
use embedding_anchor::{header, output};
use embedding_cross::{copy, hex};
use renaming_wire as rw;
use serde::Deserialize;
use serde_json::{Value, json};
use std::{env, ffi::OsString, fs::File, io, process::ExitCode};
use verum_proof::{
    one_loss_source::RULE,
    paid_chain as chain,
    paid_continuation::Prefix,
    paid_embedding_cross as cross,
    paid_embedding_cross_continuation::{Failure, coverage as cov},
    paid_embedding_cross_control as ctrl, paid_embedding_joint as joint,
    paid_embedding_slots::Submission,
    paid_lifecycle as life,
    paid_provenance::{Program, renaming as model},
    paid_suffix as suffix,
};
use wire::Object;
type Pin = [u8; 32];

fn identity() -> Result<Value> {
    let inner = embedding_cross::identity()?;
    let digest = rw::checker(
        "Verum ASCII cross coverage checker v1",
        &[
            cov::PROFILE,
            inner["checker"].as_str().ok_or(Reject::Malformed)?,
            include_str!("paid-embedding-coverage.rs"),
            include_str!("../src/paid_chain.rs"),
            include_str!("../src/paid_continuation.rs"),
            include_str!("../src/paid_lifecycle.rs"),
            include_str!("../src/paid_embedding_cross_control.rs"),
            include_str!("../src/paid_embedding_cross_continuation.rs"),
            include_str!("../src/paid_embedding_cross_continuation/coverage.rs"),
        ],
    );
    Ok(json!({"profile":cov::PROFILE,"checker":digest.to_hex().as_str(),"cross":inner}))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Registry {
    profile: Name,
    checker: Name,
    closed: bool,
    slots: Rows<(usize, Name), 128>,
}

impl Registry {
    fn slots(&self, id: &Value) -> Result<Box<[cov::Slot]>> {
        header(id, &self.profile, &self.checker, self.closed)?;
        self.slots
            .get()?
            .iter()
            .map(|(original, rpin)| {
                Ok(cov::Slot {
                    original: *original,
                    rpin: hash(rpin)?,
                })
            })
            .collect()
    }
}

fn reason(out: &mut Value, e: cov::Error) {
    use cov::Error as C;
    let why = match e {
        C::Order(i) => {
            out["local"] = json!(i);
            "registry_order"
        }
        C::Approval => "approval_mismatch",
        C::Limit => "resource_exhausted",
        C::Open => "incomplete",
        C::Count => "proof_count",
        C::Roster => "registry_mismatch",
        C::Pivots => "pivot_count",
        C::Extension(_) => "extension_mismatch",
        C::Row { local, cause } => {
            out["local"] = json!(local);
            match cause {
                Failure::Control(ctrl::Error::Cross(e)) => return embedding_cross::refuse(out, e),
                Failure::Control(ctrl::Error::Approval) => "registration_mismatch",
                Failure::Prediction { .. } => "prediction_mismatch",
                _ => "control_rejected",
            }
        }
        C::Prefix(e) => match e {
            Failure::Program { local, original } => {
                out["local"] = json!(local);
                out["original"] = json!(original);
                "program_mismatch"
            }
            Failure::Chain(chain::Failure::InterruptedPrefix) => "interrupted_prefix",
            Failure::Chain(chain::Failure::Roster(i)) => {
                out["step"] = json!(i);
                "publication_roster"
            }
            Failure::Chain(chain::Failure::ForecastRow { step, row }) => {
                out["step"] = json!(step);
                out["local"] = json!(row);
                "forecast_row_mismatch"
            }
            Failure::Chain(chain::Failure::Pin(i)) => {
                out["step"] = json!(i);
                "offer_mismatch"
            }
            Failure::Chain(chain::Failure::Survivors(_)) => "first_survivors",
            Failure::Chain(chain::Failure::Receipt(_)) => "first_receipt",
            Failure::Chain(chain::Failure::Limit) => "resource_exhausted",
            Failure::Roster => "program_roster",
            _ => "chain_rejected",
        },
    };
    out["reason"] = json!(why);
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum First {
    Interrupted,
    Measured(Name, Name, Name, Rows<usize, 128>),
    Unmeasured(Name, Name),
    Loss(Name),
}
type Publication = (Name, Name, u64, Rows<(Name, Name, Name), 128>);
type World = (Name, Name, Name, Name, Rows<Option<Name>, 128>);
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Before {
    registry: Object<Registry>,
    session: Name,
    budget: u64,
    probes: Rows<(Name, u64, Option<bool>), 128>,
    worlds: Rows<World, 128>,
    first: Publication,
    entry: First,
    second: Publication,
    // All physical ledgers after the first. Each includes its own BPIN.
    rest: Rows<(bool, Name, rw::Records), 127>,
}

fn rows(p: &Publication) -> Result<Box<[chain::Published<'_>]>> {
    Ok(p.3
        .get()?
        .iter()
        .map(|(world, observation, decision)| chain::Published {
            world,
            observation,
            decision,
        })
        .collect())
}

fn forecast<'a>(
    session: &'a str,
    p: &'a Publication,
    rows: &'a [chain::Published<'a>],
) -> chain::Forecast<'a> {
    chain::Forecast {
        session,
        pin: &p.0,
        probe: &p.1,
        cost: p.2,
        predictions: rows,
    }
}

fn admit<'a>(
    b: &'a Before,
    registration: Pin,
    registry: cov::Registry<'_>,
    goal: cross::Goal<'a>,
    item: Submission<'a>,
    e: cross::Evidence<'a>,
    out: &mut Value,
    finish: impl FnOnce(cov::Frozen<'_>, &mut Value) -> Result<()>,
) -> Result<()> {
    if goal.program != 0
        || e.seeds
            .pivots
            .first()
            .is_none_or(|p| p.rank != goal.selection.pivot)
    {
        return Err(Reject::InvalidScope);
    }
    let probes = b
        .probes
        .get()?
        .iter()
        .map(|(id, cost, available)| chain::Probe {
            id,
            cost: *cost,
            available: *available,
        })
        .collect::<Box<[_]>>();
    let original = b.worlds.get()?;
    let columns = original
        .iter()
        .map(|w| {
            Ok(w.4
                .get()?
                .iter()
                .map(Option::as_deref)
                .collect::<Box<[_]>>())
        })
        .collect::<Result<Box<[_]>>>()?;
    let worlds = original
        .iter()
        .zip(columns.iter())
        .map(|(w, predictions)| chain::World {
            id: &w.0,
            decision: &w.1,
            predictions,
        })
        .collect::<Box<[_]>>();
    let programs = original
        .iter()
        .map(|w| Program {
            id: &w.0,
            cue: &w.2,
            rule_json: &w.3,
        })
        .collect::<Box<[_]>>();
    let entry = match &b.entry {
        First::Interrupted => chain::Entry::Interrupted,
        First::Measured(reply, observed, signal, survivors) => chain::Entry::Measured {
            reply,
            observed,
            signal,
            survivors: survivors.get()?,
        },
        First::Unmeasured(reply, observed) => chain::Entry::Unmeasured { reply, observed },
        First::Loss(observed) => chain::Entry::Loss { observed },
    };
    let first = rows(&b.first)?;
    let second = rows(&b.second)?;
    let prefix = Prefix {
        plan: chain::Plan {
            session: &b.session,
            budget: b.budget,
            probes: &probes,
            worlds: &worlds,
        },
        programs: &programs,
        first: forecast(&b.session, &b.first, &first),
        entry,
    };
    let scene = cov::Scene {
        pair: goal.pair,
        seeds: e.seeds,
        extension: goal.extension,
        item,
        sources: goal.prior.sources,
    };
    let rest = b.rest.get()?;
    if rest.len() + 1 != registry.slots.len() {
        return Err(Reject::Incomplete);
    }
    let ledgers = rest
        .iter()
        .map(|(_, _, log)| rw::decode_records(log))
        .collect::<Result<Box<[_]>>>()?;
    let first_proof = cov::Proof {
        joint: e.joint,
        ledger: e.ledger,
    };
    let proofs = std::iter::once(Ok(first_proof))
        .chain(rest.iter().zip(ledgers.iter()).enumerate().map(
            |(i, ((closed, bp, _), records))| {
                // Only the pivot differs in the joint proof. All bindings, events,
                // raw words, masks and fact contacts belong to the common scene.
                let mut selection = goal.selection;
                selection.pivot = e.seeds.pivots.get(i + 1).ok_or(Reject::Incomplete)?.rank;
                let mut prior = goal.prior;
                prior.anchor_pin = selection.pin().map_err(|_| Reject::InvalidScope)?;
                let mut joint = e.joint;
                joint.facts.anchor.pin = prior.anchor_pin;
                joint.facts.pin = prior.pin().map_err(|_| Reject::InvalidScope)?;
                joint.pin = joint::pin(joint.facts.pin);
                Ok(cov::Proof {
                    joint,
                    ledger: model::Evidence {
                        closed: *closed,
                        pin: hash(bp)?,
                        records,
                    },
                })
            },
        ))
        .collect::<Result<Box<[_]>>>()?;
    match cov::freeze_all(
        prefix,
        forecast(&b.session, &b.second, &second),
        registration,
        registry,
        scene,
        &proofs,
    ) {
        Ok(f) => finish(f, out),
        Err(e) => {
            reason(out, e);
            Ok(())
        }
    }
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
            Self::Read(pin, probe, raw) | Self::Record(pin, probe, raw) => {
                let reply = life::Reply {
                    pin,
                    probe,
                    raw: raw.as_deref(),
                };
                if matches!(self, Self::Read(..)) {
                    life::Event::Read(reply)
                } else {
                    life::Event::Record(reply)
                }
            }
        }
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum Record {
    Missing,
    Loss,
    Received(Name),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct History {
    profile: Name,
    checker: Name,
    registration: Name,
    source: Name,
    raw: [usize; 2],
    record: Record,
    receipts: (Option<Name>, Option<Name>),
    projection: (Option<[usize; 2]>, Option<Name>),
    end: Name,
    events: Rows<Callback, 4>,
    survivors: Rows<usize, 128>,
}

fn span([start, end]: [usize; 2]) -> suffix::Span {
    suffix::Span { start, end }
}

fn observe(
    args: &[OsString],
    id: &Value,
    out: &mut Value,
    frozen: cov::Frozen<'_>,
    ctx: suffix::Context<'_>,
    registration: Pin,
) -> Result<()> {
    let trace_blake3 = hash(rw::pin(&args[20])?)?;
    let after = hash(rw::pin(&args[21])?)?;
    if cov::observation_pin(registration, trace_blake3) != after {
        return Err(Reject::ApprovalMismatch);
    }
    let expected = rw::pin(&args[22])?;
    out["stage"] = json!("history");
    let h: History = rw::decode(
        io::stdin().lock(),
        &mut out["history_blake3"],
        Some(expected),
    )?;
    rw::check_identity(&h.profile, &h.checker, id)?;
    if hash(&h.registration)? != registration {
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
        Record::Missing => suffix::Record::Missing,
        Record::Loss => suffix::Record::Loss,
        Record::Received(raw) => suffix::Record::Received(raw),
    };
    let suffix = suffix::Approval {
        profile: suffix::PROFILE,
        context: ctx,
        rule: RULE,
        source_blake3: blake3::hash(h.source.as_bytes()).into(),
        observed: h.receipts.0.as_deref().map(hash).transpose()?,
        source_pin: h.receipts.1.as_deref().map(hash).transpose()?,
        raw: span(h.raw),
        observation: h.projection.0.map(span),
        signal: h.projection.1.as_deref(),
        frame: matches!(record,suffix::Record::Received(s) if !s.is_empty()).then_some(
            suffix::Frame {
                before: " ",
                after: ".",
            },
        ),
    };
    let e = suffix::Evidence {
        context: ctx,
        source: &h.source,
        record,
        raw_bytes: suffix.raw,
        observation_bytes: suffix.observation,
        signal: suffix.signal,
    };
    let result = frozen.observe(
        after,
        life::Approval {
            suffix,
            trace_blake3,
        },
        e,
        life::Trace {
            events: &events,
            end,
        },
        h.survivors.get()?,
    );
    match result {
        Ok(rows) => {
            let compared = rows
                .iter()
                .map(|r| {
                    let target = r.target.map(copy).transpose()?;
                    Ok(json!({"original":r.original,"target":target}))
                })
                .collect::<Result<Box<[_]>>>()?;
            out["rows"] = json!(compared);
            out["receipt"] = hex(after);
            out["outcome"] = json!("compared");
        }
        Err(e) => {
            use cov::ObservationError as E;
            use life::{Failure as L, Outcome as O};
            use suffix::Outcome as S;
            out["reason"] = json!(match e {
                E::History => "history_mismatch",
                E::Survivors => "survivors_mismatch",
                E::Control(c) => match c {
                    ctrl::Error::Trace(t) => match t {
                        L::Order(i) | L::Pin(i) | L::Probe(i) => {
                            out["event"] = json!(i);
                            "event_mismatch"
                        }
                        L::Open => "open",
                        L::ChangedReply => "changed_reply",
                        L::TraceMismatch => "trace_mismatch",
                        L::JournalMismatch => "journal_mismatch",
                        L::AfterRead => "after_read",
                        L::BeforeRead => "before_read",
                        L::BeforePublish => "before_publish",
                        L::BeforeAck => "before_ack",
                        L::ResourceExhausted => "resource_exhausted",
                        L::Source(_) => "source_mismatch",
                    },
                    ctrl::Error::NoSignal(O::NoDelivery) => "no_delivery",
                    ctrl::Error::NoSignal(O::Recorded(S::Loss)) => "loss",
                    ctrl::Error::NoSignal(O::Recorded(S::Empty)) => "empty",
                    ctrl::Error::NoSignal(_) => "unmeasured",
                    ctrl::Error::Interrupted => "interrupted",
                    ctrl::Error::Frame => "frame_mismatch",
                    ctrl::Error::Context => "context_mismatch",
                    _ => "control_rejected",
                },
            });
        }
    }
    Ok(())
}

fn run(args: &mut [OsString], id: &Value, out: &mut Value) -> Result<()> {
    out["stage"] = json!("registry");
    if args.len() <= 2 {
        let expected = args.get(1).map(|s| rw::pin(s).and_then(hash)).transpose()?;
        let r: Registry = rw::decode(io::stdin().lock(), &mut out["file_blake3"], None)?;
        let slots = r.slots(id)?;
        let registry = cov::Registry {
            closed: r.closed,
            slots: &slots,
        };
        match registry.pin() {
            Err(e) => reason(out, e),
            Ok(pin) if expected.is_some_and(|p| p != pin) => return Err(Reject::ApprovalMismatch),
            Ok(pin) => {
                out["registration"] = hex(pin);
                out["slots"] = json!(slots.len());
                out["outcome"] = json!(if expected.is_some() {
                    "pin_matched"
                } else {
                    "pin_computed"
                });
            }
        }
        return Ok(());
    }
    if args[3] != "0" {
        return Err(Reject::InvalidScope);
    }
    let approved = hash(rw::pin(&args[19])?)?;
    let b: Before = rw::decode(
        File::open(&args[17]).map_err(|_| Reject::Io)?,
        &mut out["before_blake3"],
        Some(rw::pin(&args[18])?),
    )?;
    let slots = b.registry.0.slots(id)?;
    let registry = cov::Registry {
        closed: b.registry.0.closed,
        slots: &slots,
    };
    match registry.pin() {
        Err(e) => {
            reason(out, e);
            return Ok(());
        }
        Ok(pin) if pin != approved => return Err(Reject::ApprovalMismatch),
        Ok(_) => {}
    }
    args[0] = OsString::from("--replay");
    embedding_cross::run(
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
            out["stage"] = json!("coverage");
            admit(&b, approved, registry, goal, item, e, out, |frozen, out| {
                if args.len() == 20 {
                    let rows = frozen
                        .into_rows()
                        .iter()
                        .map(|r| {
                            let long = copy(r.long_copy())?;
                            Ok(json!({"original":r.slot().original,"long_copy":long}))
                        })
                        .collect::<Result<Box<[_]>>>()?;
                    out["rows"] = json!(rows);
                    out["outcome"] = json!("frozen");
                } else {
                    let source = goal.prior.sources[1];
                    let ctx = suffix::Context {
                        owner: source.owner,
                        pin: &b.second.0,
                        probe: &b.second.1,
                        fact: source.facts,
                        question: item.plan.right.text,
                        question_start: source.facts.len() + 1,
                        synthesize: false,
                    };
                    observe(args, id, out, frozen, ctx, approved)?;
                }
                if out["outcome"] != "unknown" {
                    out["registration"] = hex(approved);
                }
                Ok(())
            })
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
        (args.first().and_then(|s| s.to_str()), args.len()),
        (Some("--pin"), 1) | (Some("--check"), 2) | (Some("--freeze"), 20) | (Some("--replay"), 23)
    ) {
        eprintln!(
            "usage: paid-embedding-coverage --identity | (--pin | --check RP) < REGISTRY | (--freeze | --replay) LESSONS LPIN 0 CPIN PLAN PPIN SCOPE SPIN ANCHOR HPIN SOURCES DPIN JPIN BPIN PROOF WPIN BEFORE IPIN RP [TPIN AFTER YPIN] < HISTORY"
        );
        return ExitCode::from(2);
    }
    let mut out = json!({"profile":cov::PROFILE,"checker":id["checker"],"outcome":"unknown"});
    if let Err(e) = run(&mut args, &id, &mut out) {
        out["reason"] = json!(e);
    }
    output(&out, u8::from(out["outcome"] == "unknown"))
}
