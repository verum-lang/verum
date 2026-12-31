//! Verify an independently closed source log against preassigned occurrences.
//! The sender and registrar are external. This command does not issue a
//! decision, authorize spending, or run a submitted operation.
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
#[path = "paid_exposure/redelivery.rs"]
mod redelivery;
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

use model::{MAX_EVENTS, MAX_SLOTS};
use verum_proof::{admission::MAX_BYTES, paid_exposure as model};
use wire::Object;

fn identity() -> Value {
    let mut h = blake3::Hasher::new_derive_key("Verum paid exposure checker v1");
    for text in [
        model::PROFILE,
        include_str!("paid-exposure.rs"),
        include_str!("credit_wire/mod.rs"),
        include_str!("graph_replay/wire.rs"),
        include_str!("../src/paid_exposure.rs"),
    ] {
        h.update(&(text.len() as u64).to_le_bytes());
        h.update(text.as_bytes());
    }
    for n in [MAX_BYTES, MAX_SLOTS, MAX_EVENTS] {
        h.update(&(n as u64).to_le_bytes());
    }
    json!({"profile":model::PROFILE,"checker":h.finalize().to_hex().as_str()})
}
fn nullable<'de, D: Deserializer<'de>, T: Deserialize<'de>>(
    d: D,
) -> std::result::Result<Option<T>, D::Error> {
    Option::<T>::deserialize(d)
}

// For GST event identity the members are either absent or strings.
// An explicit null cannot be silently dropped before recomputing the pin.
fn if_present<'de, D: Deserializer<'de>>(d: D) -> std::result::Result<Option<Name>, D::Error> {
    Name::deserialize(d).map(Some)
}
fn object<T: DeserializeOwned>(bytes: &[u8]) -> Result<T> {
    serde_json::from_slice::<Object<T>>(bytes)
        .map(|x| x.0)
        .map_err(|_| Reject::Malformed)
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

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Prior {
    profile: Name,
    checker: Name,
    root: Name,
    operation: Name,
    sensor: Name,
    cost: u64,
    slots: Rows<Object<Slot>, MAX_SLOTS>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Slot {
    id: Name,
    attempt: Name,
    ticket: Name,
    initial: Rows<u8, MAX_BYTES>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Journal {
    profile: Name,
    checker: Name,
    prior_blake3: Name,
    #[serde(deserialize_with = "nullable")]
    closed_pin: Option<Name>,
    receipts: Rows<Object<Receipt>, MAX_SLOTS>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Receipt {
    key: Name,
    ticket: Name,
    publication: Name,
    offered: Name,
    charged: u64,
    account: Name,
    audit: Name,
    message: Name,
    effect: Name,
    observed: [Name; 1],
    #[serde(rename = "sourcePin")]
    source_pin: Name,
    commit: Name,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    submitted: Rows<Object<Submitted>, MAX_SLOTS>,
    events: Rows<Object<Event>, MAX_EVENTS>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Submitted {
    key: Name,
    tap: Object<Tap>,
    execution: Object<Execution>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Tap {
    key: Name,
    kind: Name,
    sensor: Name,
    bytes: Rows<u8, MAX_BYTES>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Execution {
    key: Name,
    stage: Name,
    span: [usize; 2],
    operation: Name,
    before: Name,
    after: Name,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Event {
    sequence: usize,
    key: Name,
    kind: Name,
    value: Name,
    #[serde(default, deserialize_with = "if_present")]
    exec: Option<Name>,
    #[serde(default, deserialize_with = "if_present")]
    destination: Option<Name>,
}
impl Event {
    fn as_event(&self) -> Result<model::Event<'_>> {
        use model::Kind::*;
        let kind = match self.kind.as_ref() {
            "ack" => Ack,
            "charged" => Charged,
            "start" => Start,
            "done" => Done,
            "tap" => Tap,
            "delivery" => Delivery,
            "report" => Report,
            "commit" => Commit,
            _ => return Err(Reject::Unsupported),
        };
        Ok(model::Event {
            sequence: self.sequence,
            key: &self.key,
            kind,
            value: &self.value,
            exec: self.exec.as_deref(),
            destination: self.destination.as_deref(),
        })
    }
}

fn failure(r: &mut Value, e: model::Failure) {
    use model::Failure::*;
    let code = match e {
        Limit => "resource_exhausted",
        InvalidPrior => "invalid_prior",
        Incomplete => "incomplete",
        Open => "open",
        CloseMismatch => "close_mismatch",
        ReceiptMismatch(_) => "receipt_mismatch",
        SubmittedMismatch(_) => "submitted_mismatch",
        Order(_) => "order",
        Origin(_) => "origin",
        ExecutionId(_) => "execution_id",
        WrongExecution(_) => "wrong_execution",
        DuplicateExecution(_) => "duplicate_execution",
        DeliveryUnfixed(_) => "delivery_unfixed",
        WrongDelivery(_) => "wrong_delivery",
    };
    match e {
        ReceiptMismatch(i) | SubmittedMismatch(i) => r["slot"] = json!(i),
        Order(i)
        | Origin(i)
        | ExecutionId(i)
        | WrongExecution(i)
        | DuplicateExecution(i)
        | DeliveryUnfixed(i)
        | WrongDelivery(i) => r["event"] = json!(i),
        _ => {}
    }
    r["reason"] = json!(code);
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
    let slots = p
        .slots
        .get()?
        .iter()
        .map(|Object(s)| {
            Ok(model::Slot {
                id: &s.id,
                attempt: &s.attempt,
                ticket: &s.ticket,
                initial: s.initial.get()?,
            })
        })
        .collect::<Result<Box<[_]>>>()?;
    let prior = model::Prior {
        root: &p.root,
        slots: &slots,
        operation: &p.operation,
        cost: p.cost,
        sensor: &p.sensor,
    };
    let frozen = match model::freeze(prior) {
        Ok(v) => v,
        Err(e) => {
            failure(r, e);
            return Ok(());
        }
    };
    let Some((j, jpin)) = after else {
        r["outcome"] = json!("frozen");
        r["keys"] = json!(frozen.keys());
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
    let rows = j.receipts.get()?;
    r["stage"] = json!("evidence");
    let e: Evidence = decode(io::stdin().lock(), None, &mut r["evidence_blake3"])?;
    check(&frozen, rows, e, j.closed_pin.as_deref(), r)
}
fn check(
    frozen: &model::Frozen<'_>,
    rows: &[Object<Receipt>],
    e: Evidence,
    closed: Option<&str>,
    r: &mut Value,
) -> Result<()> {
    let observations = rows
        .iter()
        .map(|Object(a)| [a.observed[0].as_ref()])
        .collect::<Box<[_]>>();
    let receipts = rows
        .iter()
        .zip(observations.iter())
        .map(|(Object(a), obs)| model::Receipt {
            key: &a.key,
            ticket: &a.ticket,
            publication: &a.publication,
            offered: &a.offered,
            charged: a.charged,
            account: &a.account,
            audit: &a.audit,
            message: &a.message,
            effect: &a.effect,
            observed: obs,
            source_pin: &a.source_pin,
            commit: &a.commit,
        })
        .collect::<Box<[_]>>();
    let submitted = e
        .submitted
        .get()?
        .iter()
        .map(|Object(s)| {
            let t = &s.tap.0;
            let x = &s.execution.0;
            Ok(model::Submitted {
                key: &s.key,
                tap: model::Tap {
                    key: &t.key,
                    kind: &t.kind,
                    sensor: &t.sensor,
                    bytes: t.bytes.get()?,
                },
                execution: model::Execution {
                    key: &x.key,
                    stage: &x.stage,
                    span: x.span,
                    operation: &x.operation,
                    before: &x.before,
                    after: &x.after,
                },
            })
        })
        .collect::<Result<Box<[_]>>>()?;
    let events = e
        .events
        .get()?
        .iter()
        .map(|Object(e)| e.as_event())
        .collect::<Result<Box<[_]>>>()?;
    r["stage"] = json!("verify");
    match frozen.check(&receipts, &submitted, &events, closed) {
        Err(e) => failure(r, e),
        Ok(v) => {
            r["outcome"] = json!("matched");
            r["executions"] = json!(v.executions);
            r["deliveries"] = json!(v.deliveries);
            r["events"] = json!(v.events);
        }
    }
    Ok(())
}
fn main() -> ExitCode {
    let args: Box<[_]> = env::args_os().skip(1).collect();
    let mut response = identity();
    let rc = match args.as_ref() {
        [flag] if flag == "--identity" => 0,
        [flag, profile] if flag == "--identity" && profile == "redelivery" => {
            response = redelivery::identity();
            0
        }
        [flag, profile, plan, root, p, ppin, rest @ ..]
            if profile == "redelivery"
                && ((flag == "--freeze" && rest.is_empty())
                    || (flag == "--replay" && rest.len() == 2)) =>
        {
            response = redelivery::identity();
            response["outcome"] = json!("unknown");
            response["decision"] = Value::Null;
            response["transfer"] = Value::Null;
            response["payment"] = json!("not_checked");
            response["execution"] = json!("not_checked");
            response["projection"] = json!("not_checked");
            let after = match rest {
                [j, jpin] => Some((j.as_os_str(), jpin.as_os_str())),
                _ => None,
            };
            if let Err(error) = redelivery::run(plan, root, p, ppin, after, &mut response) {
                response["reason"] = json!(error)
            }
            match response["outcome"].as_str() {
                Some("matched" | "frozen") => 0,
                _ => 1,
            }
        }
        [flag, p, ppin, rest @ ..]
            if (flag == "--freeze" && rest.is_empty())
                || (flag == "--replay" && rest.len() == 2) =>
        {
            response["outcome"] = json!("unknown");
            response["decision"] = Value::Null;
            response["transfer"] = Value::Null;
            response["payment"] = json!("not_checked");
            response["execution"] = json!("not_checked");
            response["projection"] = json!("not_checked");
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
                "usage: paid-exposure --identity | --freeze P PPIN | --replay P PPIN J JPIN < E | --identity redelivery | --freeze redelivery PLAN ROOT P PPIN | --replay redelivery PLAN ROOT P PPIN J JPIN < E"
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
