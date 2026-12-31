//! Recheck a two-publication chain with five externally supplied SHA-256 pins.
//! Callers compare --identity and independently validate each local observation.
//! This profile never authorizes a read, a payment, or a final decision.
#![forbid(unsafe_code)]

#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;
use credit_wire::{Name, Reject, Result, Rows, hash};
use serde::{Deserialize, de::DeserializeOwned};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env,
    ffi::{OsStr, OsString},
    fs::File,
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_proof::{admission::MAX_BYTES, paid_chain as core};
use wire::Object;

const WIDTH: usize = 128;

fn identity() -> Value {
    let mut h = blake3::Hasher::new_derive_key("Verum paid chain checker v1");
    for text in [
        core::PROFILE,
        include_str!("paid-chain.rs"),
        include_str!("credit_wire/mod.rs"),
        include_str!("graph_replay/wire.rs"),
        include_str!("../src/paid_chain.rs"),
    ] {
        h.update(&(text.len() as u64).to_le_bytes());
        h.update(text.as_bytes());
    }
    h.update(&(MAX_BYTES as u64).to_le_bytes());
    json!({"profile": core::PROFILE, "checker": h.finalize().to_hex().as_str()})
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Probe {
    id: Name,
    cost: u64,
    #[serde(deserialize_with = "Option::deserialize")]
    available: Option<bool>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct World {
    id: Name,
    decision: Name,
    predictions: Rows<Option<Name>, WIDTH>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    session: Name,
    budget: u64,
    probes: Rows<Object<Probe>, WIDTH>,
    worlds: Rows<Object<World>, WIDTH>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Row {
    world: Name,
    observation: Name,
    decision: Name,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Publication {
    session: Name,
    pin: Name,
    probe: Name,
    cost: u64,
    predictions: Rows<Object<Row>, WIDTH>,
}

impl Publication {
    fn rows(&self) -> Result<Box<[core::Published<'_>]>> {
        Ok(self
            .predictions
            .get()?
            .iter()
            .map(|Object(row)| core::Published {
                world: &row.world,
                observation: &row.observation,
                decision: &row.decision,
            })
            .collect())
    }

    fn forecast<'a>(&'a self, rows: &'a [core::Published<'a>]) -> core::Forecast<'a> {
        core::Forecast {
            session: &self.session,
            pin: &self.pin,
            probe: &self.probe,
            cost: self.cost,
            predictions: rows,
        }
    }
}

// Do not decode the tagged union via Value or serde's buffered Content.
// The former hides duplicate keys, the latter would materialize oversized rows.
// Optional fields below may be absent but must never be null when present.
fn present<'de, D, T>(d: D) -> std::result::Result<Option<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    T::deserialize(d).map(Some)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Record {
    kind: Name,
    #[serde(default, deserialize_with = "present")]
    reply: Option<Name>,
    #[serde(default, deserialize_with = "present")]
    observed: Option<Name>,
    #[serde(default, deserialize_with = "present")]
    signal: Option<Name>,
    #[serde(default, deserialize_with = "present")]
    survivors: Option<Rows<usize, WIDTH>>,
}

impl Record {
    fn entry(&self) -> Result<core::Entry<'_>> {
        let parts = (
            self.kind.as_ref(),
            self.reply.as_deref(),
            self.observed.as_deref(),
            self.signal.as_deref(),
            self.survivors.as_ref(),
        );
        Ok(match parts {
            ("interrupted", None, None, None, None) => core::Entry::Interrupted,
            ("loss", None, Some(observed), None, None) => core::Entry::Loss { observed },
            ("unmeasured", Some(reply), Some(observed), None, None) => {
                core::Entry::Unmeasured { reply, observed }
            }
            ("measured", Some(reply), Some(observed), Some(signal), Some(survivors)) => {
                core::Entry::Measured {
                    reply,
                    observed,
                    signal,
                    survivors: survivors.get()?,
                }
            }
            _ => return Err(Reject::Malformed),
        })
    }
}

fn decode<T: DeserializeOwned>(input: impl Read, pin: &OsStr, digest: &mut Value) -> Result<T> {
    let expected = hash(pin.to_str().ok_or(Reject::Malformed)?)?;
    let mut bytes = Default::default();
    input
        .take(MAX_BYTES as u64 + 1)
        .read_to_end(&mut bytes)
        .map_err(|_| Reject::Io)?;
    if bytes.len() > MAX_BYTES {
        return Err(Reject::ResourceExhausted);
    }
    let actual: [u8; 32] = Sha256::digest(&bytes).into();
    let mut hex = [0u8; 64];
    let mut sink = &mut hex[..];
    for byte in actual {
        write!(sink, "{byte:02x}").map_err(|_| Reject::Io)?;
    }
    *digest = json!(std::str::from_utf8(&hex).map_err(|_| Reject::Malformed)?);
    if expected != actual {
        return Err(Reject::InputMismatch);
    }
    serde_json::from_slice::<Object<T>>(&bytes)
        .map(|v| v.0)
        .map_err(|_| Reject::Malformed)
}

fn report(error: core::Failure, reply: &mut Value) {
    use core::Failure::*;
    let (reason, step) = match error {
        Limit => ("resource_exhausted", None),
        InvalidPlan => ("invalid_plan", None),
        Session(i) => ("session_mismatch", Some(i)),
        NoChoice(i) => ("no_choice", Some(i)),
        Selection(i) => ("selection_mismatch", Some(i)),
        Pin(i) => ("pin_mismatch", Some(i)),
        Roster(i) => ("roster_mismatch", Some(i)),
        ForecastRow { step, row } => {
            reply["row"] = json!(row);
            ("forecast_row_mismatch", Some(step))
        }
        Receipt(i) => ("receipt_mismatch", Some(i)),
        Survivors(i) => ("survivors_mismatch", Some(i)),
        InvalidSignal(i) => ("invalid_signal", Some(i)),
        InterruptedPrefix => ("interrupted_prefix", Some(0)),
    };
    reply["reason"] = json!(reason);
    if let Some(i) = step {
        reply["step"] = json!(i);
    }
}

fn replay(args: &[OsString], reply: &mut Value) -> Result<()> {
    let [p, p_sha, f, f_sha, a, a_sha, s, s_sha, b_sha] = args else {
        return Err(Reject::Malformed);
    };
    let open = |path: &OsStr| File::open(path).map_err(|_| Reject::Io);
    reply["stage"] = json!("plan");
    let plan: Plan = decode(open(p)?, p_sha, &mut reply["plan_sha256"])?;
    let probes: Box<[_]> = plan
        .probes
        .get()?
        .iter()
        .map(|Object(p)| core::Probe {
            id: &p.id,
            cost: p.cost,
            available: p.available,
        })
        .collect();
    let worlds = plan.worlds.get()?;
    let columns = worlds
        .iter()
        .map(|Object(w)| {
            let row = w.predictions.get()?;
            if row.len() != probes.len() {
                return Err(Reject::Incomplete);
            }
            Ok(row.iter().map(Option::as_deref).collect::<Box<[_]>>())
        })
        .collect::<Result<Box<[_]>>>()?;
    let worlds: Box<[_]> = worlds
        .iter()
        .zip(columns.iter())
        .map(|(Object(w), predictions)| core::World {
            id: &w.id,
            decision: &w.decision,
            predictions,
        })
        .collect();
    let plan = core::Plan {
        session: &plan.session,
        budget: plan.budget,
        probes: &probes,
        worlds: &worlds,
    };

    reply["stage"] = json!("first");
    let first: Publication = decode(open(f)?, f_sha, &mut reply["first_sha256"])?;
    let rows1 = first.rows()?;
    reply["stage"] = json!("one");
    let one: Record = decode(open(a)?, a_sha, &mut reply["one_sha256"])?;
    let entry1 = one.entry()?;
    reply["one_kind"] = json!(one.kind);
    reply["stage"] = json!("second");
    let second: Publication = decode(open(s)?, s_sha, &mut reply["second_sha256"])?;
    let rows2 = second.rows()?;
    reply["stage"] = json!("two");
    let two: Record = decode(io::stdin().lock(), b_sha, &mut reply["two_sha256"])?;
    let entry2 = two.entry()?;
    reply["two_kind"] = json!(two.kind);
    reply["stage"] = json!("verify");
    let result = core::verify(
        plan,
        first.forecast(&rows1),
        entry1,
        second.forecast(&rows2),
        entry2,
    );
    match result {
        Err(error) => report(error, reply),
        Ok(t) => {
            reply["first_active"] = json!(t.first_active);
            reply["active"] = json!(t.active);
            reply["remaining"] = json!(t.remaining);
            reply["recorded"] = json!(t.recorded);
            reply["status"] = json!(match t.status {
                core::Status::Absent => "absent",
                core::Status::Observed => "observed",
                core::Status::Refuted => "refuted",
                core::Status::Interrupted => "interrupted",
            });
            if t.status == core::Status::Interrupted {
                reply["reason"] = json!("interrupted");
                reply["step"] = json!(1);
            } else {
                reply["outcome"] = json!("matched");
                reply["completion"] = json!("recorded");
            }
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    let args: Box<[_]> = env::args_os().skip(1).collect();
    let mut reply = identity();
    let rc = match args.as_ref() {
        [flag] if flag == "--identity" => 0,
        [flag, rest @ ..] if flag == "--replay" && rest.len() == 9 => {
            reply["outcome"] = json!("unknown");
            reply["completion"] = json!("unknown");
            reply["decision"] = Value::Null;
            reply["payment"] = json!("not_checked");
            reply["execution"] = json!("not_checked");
            reply["projection"] = json!("not_checked");
            if let Err(error) = replay(rest, &mut reply) {
                reply["reason"] = json!(error);
            }
            if reply["outcome"] == "matched" { 0 } else { 1 }
        }
        _ => {
            eprintln!(
                "usage: paid-chain --identity | --replay PLAN SHA FIRST SHA ONE SHA SECOND SHA TWO_SHA < TWO"
            );
            return ExitCode::from(2);
        }
    };
    let mut out = io::stdout().lock();
    if serde_json::to_writer(&mut out, &reply).is_err()
        || out.write_all(b"\n").is_err()
        || out.flush().is_err()
    {
        return ExitCode::from(2);
    }
    ExitCode::from(rc)
}
