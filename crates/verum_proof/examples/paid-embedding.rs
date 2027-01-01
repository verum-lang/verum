//! Replay of a supplied monotone embedding relation. The externally approved
//! file fixes both complete sequences, the matrix, checker and scan budget.
//! No inference of admissible pairs, authentication or paid execution.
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
use verum_proof::{paid_embedding as model, paid_suffix as core};
use wire::Object;

fn identity() -> Value {
    let mut h = blake3::Hasher::new_derive_key("Verum ASCII monotone embedding checker v1");
    h.update(core::checker_identity().as_bytes());
    for text in [
        model::PROFILE,
        include_str!("paid-embedding.rs"),
        include_str!("../src/paid_embedding.rs"),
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
struct Sequence {
    owner: Name,
    text: Name,
}
impl Sequence {
    fn borrow(&self) -> model::Sequence<'_> {
        model::Sequence {
            owner: &self.owner,
            text: &self.text,
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    profile: Name,
    checker: Name,
    closed: bool,
    root: Name,
    left: Object<Sequence>,
    right: Object<Sequence>,
    relation: Rows<u8, 16384>,
    budget: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Span {
    start: usize,
    end: usize,
}
impl Span {
    fn site(&self) -> core::Span {
        core::Span {
            start: self.start,
            end: self.end,
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Image {
    left: Object<Span>,
    right: Object<Span>,
}

// Decode directly into bounded arrays even when "kind" follows "path".
// Omission is permitted only for fields absent from that variant, never null.
fn supplied<'de, D: Deserializer<'de>, T: Deserialize<'de>>(
    d: D,
) -> std::result::Result<Option<T>, D::Error> {
    T::deserialize(d).map(Some)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Claim {
    kind: Name,
    #[serde(default, deserialize_with = "supplied")]
    path: Option<Rows<Object<Image>, 128>>,
    #[serde(default, deserialize_with = "supplied")]
    at: Option<Object<Span>>,
}

impl Claim {
    fn images(&self) -> Result<Box<[model::Image]>> {
        let Some(path) = &self.path else {
            return Ok(Box::new([]));
        };
        Ok(path
            .get()?
            .iter()
            .map(|Object(p)| model::Image {
                left: p.left.0.site(),
                right: p.right.0.site(),
            })
            .collect())
    }
    fn witness<'a>(&self, path: &'a [model::Image]) -> Result<model::Witness<'a>> {
        match (self.kind.as_ref(), self.path.is_some(), &self.at) {
            ("missing", false, None) => Ok(model::Witness::Missing),
            ("full", true, None) => Ok(model::Witness::Full(path)),
            ("blocked", true, Some(at)) => Ok(model::Witness::Blocked {
                path,
                at: at.0.site(),
            }),
            _ => Err(Reject::Malformed),
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    profile: Name,
    checker: Name,
    closed: bool,
    plan_blake3: Name,
    root: Name,
    earliest: Object<Claim>,
    latest: Object<Claim>,
}

fn decode<T: DeserializeOwned>(
    input: impl Read,
    out: &mut Value,
    field: &str,
    expected: Option<&str>,
) -> Result<T> {
    let mut digest = None;
    let bytes = frame(input, &mut digest)?;
    out[field] = json!(digest);
    if expected.is_some() && expected != digest.as_deref() {
        return Err(Reject::ApprovalMismatch);
    }
    serde_json::from_slice::<Object<T>>(&bytes)
        .map(|o| o.0)
        .map_err(|_| Reject::Malformed)
}

fn check(profile: &str, checker: &str, out: &Value) -> Result<()> {
    if out["profile"] != profile {
        return Err(Reject::ProfileMismatch);
    }
    if out["checker"] != checker {
        return Err(Reject::CheckerMismatch);
    }
    Ok(())
}

fn reject(out: &mut Value, failure: model::Failure) -> Result<()> {
    use model::{Direction, Failure::*};
    out["reason"] = json!(match failure {
        Unsupported => "unsupported",
        Incomplete => "incomplete",
        ExtraCells => "extra_cells",
        Approval => "root_mismatch",
        Limit => "resource_exhausted",
        Budget => "budget_exhausted",
        Mismatch(Direction::Earliest) => "earliest_mismatch",
        Mismatch(Direction::Latest) => "latest_mismatch",
    });
    Ok(())
}

fn span(s: core::Span) -> Value {
    json!({"start":s.start,"end":s.end})
}

fn run(file: &OsStr, expected: &OsStr, replay: bool, out: &mut Value) -> Result<()> {
    out["stage"] = json!("plan");
    let pp = expected.to_str().ok_or(Reject::Malformed)?;
    hash(pp)?;
    let p: Plan = decode(
        File::open(file).map_err(|_| Reject::Io)?,
        out,
        "plan_blake3",
        Some(pp),
    )?;
    check(&p.profile, &p.checker, out)?;
    let approved = hash(&p.root)?;
    let matrix = p
        .relation
        .get()?
        .iter()
        .map(|cell| match cell {
            0 => Ok(model::Cell::Forbidden),
            1 => Ok(model::Cell::Allowed),
            2 => Ok(model::Cell::Unknown),
            _ => Err(Reject::Malformed),
        })
        .collect::<Result<Box<[_]>>>()?;
    let plan = model::Plan {
        left: p.left.0.borrow(),
        right: p.right.0.borrow(),
        relation: &matrix,
        closed: p.closed,
    };
    match plan.pin() {
        Err(e) => return reject(out, e),
        Ok(root) if root != approved => return reject(out, model::Failure::Approval),
        Ok(_) => out["root"] = json!(p.root),
    }
    if !replay {
        out["outcome"] = json!("frozen");
        return Ok(());
    }

    out["stage"] = json!("evidence");
    let e: Evidence = decode(io::stdin().lock(), out, "evidence_blake3", None)?;
    check(&e.profile, &e.checker, out)?;
    hash(&e.plan_blake3)?;
    if e.plan_blake3.as_ref() != pp {
        out["reason"] = json!("plan_mismatch");
        return Ok(());
    }
    let pin = hash(&e.root)?;
    if pin != approved {
        return reject(out, model::Failure::Approval);
    }
    if !e.closed {
        return Err(Reject::Incomplete);
    }
    let first = e.earliest.0.images()?;
    let last = e.latest.0.images()?;
    let evidence = model::Evidence {
        pin,
        earliest: e.earliest.0.witness(&first)?,
        latest: e.latest.0.witness(&last)?,
    };
    let result = match model::verify(plan, approved, evidence, p.budget) {
        Ok(x) => x,
        Err(e) => return reject(out, e),
    };
    out["steps"] = json!(result.steps);
    match result.outcome {
        model::Outcome::Unique => out["outcome"] = json!("unique"),
        model::Outcome::Ambiguous {
            at,
            earliest,
            latest,
        } => {
            out["outcome"] = json!("ambiguous");
            out["at"] = span(at);
            out["earliest"] = span(earliest);
            out["latest"] = span(latest);
        }
        model::Outcome::Impossible { forward, backward } => {
            out["outcome"] = json!("impossible");
            out["forward"] = span(forward);
            out["backward"] = span(backward);
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).take(4).collect::<Box<[_]>>();
    let mut out = identity();
    let rc = match args.as_ref() {
        [flag] if flag == "--identity" => 0,
        [flag, file, pin] if flag == "--freeze" || flag == "--replay" => {
            out["outcome"] = json!("unknown");
            if let Err(err) = run(file, pin, flag == "--replay", &mut out) {
                out["reason"] = json!(err);
            }
            u8::from(out["outcome"] == "unknown")
        }
        _ => {
            eprintln!(
                "usage: paid-embedding --identity | --freeze PLAN PPIN | --replay PLAN PPIN < E"
            );
            return ExitCode::from(2);
        }
    };
    let mut stdout = io::stdout().lock();
    if serde_json::to_writer(&mut stdout, &out).is_err()
        || stdout.write_all(b"\n").is_err()
        || stdout.flush().is_err()
    {
        return ExitCode::from(2);
    }
    ExitCode::from(rc)
}
