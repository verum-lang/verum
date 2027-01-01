//! Check an independently pinned ASCII row inventory before reading any saved document.
//! No search, event selection, source authentication, or payment.
#![forbid(unsafe_code)]

#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;

use credit_wire::{Name, Reject, Result, Rows, frame, hash};
use serde::{Deserialize, de::DeserializeOwned};
use serde_json::{Value, json};
use std::{
    env,
    ffi::OsStr,
    fs::File,
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_proof::{paid_prefix as model, paid_suffix as core};
use wire::Object;

fn identity() -> Value {
    let mut h = blake3::Hasher::new_derive_key("Verum paid ASCII first stop checker v1");
    h.update(core::checker_identity().as_bytes());
    for text in [
        model::PROFILE,
        include_str!("paid-prefix.rs"),
        include_str!("../src/paid_prefix.rs"),
        include_str!("../src/paid_domain.rs"),
        include_str!("credit_wire/mod.rs"),
        include_str!("graph_replay/wire.rs"),
    ] {
        h.update(&(text.len() as u64).to_le_bytes());
        h.update(text.as_bytes());
    }
    json!({"profile":model::PROFILE,"checker":h.finalize().to_hex().as_str()})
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
struct Row {
    query: Object<Span>,
    delimiter: usize,
    mark: char,
    #[serde(deserialize_with = "Option::deserialize")]
    first_stop: Option<usize>,
    available_rows: usize,
    #[serde(deserialize_with = "Option::deserialize")]
    repeat_of: Option<Object<Span>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    profile: Name,
    checker: Name,
    owner: Name,
    prefix: Name,
    boundary: usize,
    closed: bool,
    windows: Rows<Object<Row>, 127>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Document {
    profile: Name,
    checker: Name,
    plan_blake3: Name,
    root: Name,
    closed: bool,
    owner: Name,
    document: Name,
    boundary: usize,
}

fn decode<T: DeserializeOwned>(
    input: impl Read,
    digest: &mut Value,
    expected: Option<&str>,
) -> Result<T> {
    let mut actual = None;
    let bytes = frame(input, &mut actual)?;
    *digest = json!(actual);
    if expected.is_some() && actual.as_deref() != expected {
        return Err(Reject::ApprovalMismatch);
    }
    serde_json::from_slice::<Object<T>>(&bytes)
        .map(|o| o.0)
        .map_err(|_| Reject::Malformed)
}

fn check_identity(profile: &str, checker: &str, reply: &Value) -> Result<()> {
    if reply["profile"] != profile {
        return Err(Reject::ProfileMismatch);
    }
    if reply["checker"] != checker {
        return Err(Reject::CheckerMismatch);
    }
    Ok(())
}

fn refuse(reply: &mut Value, why: model::Failure) {
    use model::Failure::*;
    reply["reason"] = json!(match why {
        Unsupported => "unsupported",
        Limit => "resource_exhausted",
        Approval => "root_mismatch",
        Boundary => "boundary_mismatch",
        Open => "open_plan",
        Missing(_) => "missing_window",
        Extra(_) => "extra_window",
        Mismatch(_) => "window_mismatch",
        Owner => "owner_mismatch",
        Prefix => "prefix_mismatch",
    });
    if let Missing(i) | Extra(i) | Mismatch(i) = why {
        reply["window"] = json!(i);
    }
}

fn run(
    path: &OsStr,
    ppin: &OsStr,
    root: Option<&OsStr>,
    epin: Option<&OsStr>,
    reply: &mut Value,
) -> Result<()> {
    reply["stage"] = json!("plan");
    let ppin = ppin.to_str().ok_or(Reject::Malformed)?;
    let expected = hash(ppin)?;
    let p: Request = decode(
        File::open(path).map_err(|_| Reject::Io)?,
        &mut reply["plan_blake3"],
        Some(ppin),
    )?;
    check_identity(&p.profile, &p.checker, reply)?;
    if !p.closed {
        reply["reason"] = json!("open_plan");
        return Ok(());
    }
    let windows = p
        .windows
        .get()?
        .iter()
        .map(|Object(r)| {
            if !matches!(r.mark, '.' | '!' | '?' | ';') {
                return Err(Reject::Unsupported);
            }
            Ok(model::Window {
                query: r.query.0.range(),
                delimiter: r.delimiter,
                mark: r.mark as u8,
                first_stop: r.first_stop,
                available_rows: r.available_rows,
                repeat_of: r.repeat_of.as_ref().map(|Object(s)| s.range()),
            })
        })
        .collect::<Result<Box<[_]>>>()?;
    let plan = model::Plan {
        owner: &p.owner,
        prefix: &p.prefix,
        boundary: p.boundary,
    };
    reply["stage"] = json!("freeze");
    let approved = match root {
        Some(s) => hash(s.to_str().ok_or(Reject::Malformed)?)?,
        None => match plan.pin() {
            Ok(v) => v,
            Err(e) => {
                refuse(reply, e);
                return Ok(());
            }
        },
    };
    let frozen = match model::freeze(plan, approved, p.closed, &windows) {
        Ok(v) => v,
        Err(e) => {
            refuse(reply, e);
            return Ok(());
        }
    };
    reply["root"] = json!(blake3::Hash::from(approved).to_hex().as_str());
    if root.is_none() {
        reply["outcome"] = json!("frozen");
        return Ok(());
    }

    reply["stage"] = json!("evidence");
    let epin = epin.and_then(OsStr::to_str).ok_or(Reject::Malformed)?;
    hash(epin)?;
    let e: Document = decode(
        io::stdin().lock(),
        &mut reply["evidence_blake3"],
        Some(epin),
    )?;
    check_identity(&e.profile, &e.checker, reply)?;
    if hash(&e.plan_blake3)? != expected {
        reply["reason"] = json!("evidence_plan_mismatch");
        return Ok(());
    }
    if hash(&e.root)? != approved {
        reply["reason"] = json!("evidence_root_mismatch");
        return Ok(());
    }
    if !e.closed {
        reply["reason"] = json!("open_document");
        return Ok(());
    }
    reply["stage"] = json!("verify");
    if let Err(e) = frozen.check_prefix(&e.owner, &e.document, e.boundary) {
        refuse(reply, e);
        return Ok(());
    }
    let counts = (0..frozen.windows())
        .map(|i| frozen.source_rows(i).ok_or(Reject::Incomplete))
        .collect::<Result<Box<[_]>>>()?;
    reply["outcome"] = json!("matched");
    reply["windows"] = json!(counts.len());
    reply["source_rows"] = json!(counts);
    Ok(())
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).take(6).collect::<Box<[_]>>();
    let mut reply = identity();
    let rc = match args.as_ref() {
        [flag] if flag == "--identity" => 0,
        [flag, path, pin, rest @ ..]
            if (flag == "--freeze" && rest.is_empty())
                || (flag == "--replay" && rest.len() == 2) =>
        {
            reply["outcome"] = json!("unknown");
            reply["decision"] = Value::Null;
            reply["observation"] = json!("not_checked");
            reply["execution"] = json!("not_checked");
            reply["payment"] = json!("not_checked");
            if let Err(e) = run(
                path,
                pin,
                rest.first().map(|s| s.as_os_str()),
                rest.get(1).map(|s| s.as_os_str()),
                &mut reply,
            ) {
                reply["reason"] = json!(e);
            }
            u8::from(reply["outcome"] == "unknown")
        }
        _ => {
            eprintln!(
                "usage: paid-prefix --identity | --freeze PLAN PPIN | --replay PLAN PPIN ROOT EPIN < E"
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
