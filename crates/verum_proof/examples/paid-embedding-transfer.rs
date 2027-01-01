//! Single typed slot. File hashes and their typed interpretation are externally
//! registered together. Opaque files are not parsed or admitted by this client.
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;
use credit_wire::{Name, Reject, Result, Rows, frame, hash};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    env,
    ffi::{OsStr, OsString},
    fs::File,
    io::{self, Write},
    process::ExitCode,
};
use verum_proof::{
    admission::MAX_BYTES,
    paid_embedding as path, paid_embedding_scope as scope, paid_embedding_slots as slots,
    paid_embedding_transfer as transfer,
    paid_suffix::{self, Span},
};
use wire::Object;

const PROFILE: &str = "verum-typed-embedding-transfer/1";

fn identity() -> Value {
    let mut h = blake3::Hasher::new_derive_key("Verum typed embedding transfer checker v1");
    h.update(paid_suffix::checker_identity().as_bytes());
    for s in [
        PROFILE,
        include_str!("paid-embedding-transfer.rs"),
        include_str!("../src/paid_embedding.rs"),
        include_str!("../src/paid_embedding_scope.rs"),
        include_str!("../src/paid_embedding_slots.rs"),
        include_str!("../src/paid_embedding_transfer.rs"),
        include_str!("credit_wire/mod.rs"),
        include_str!("graph_replay/wire.rs"),
    ] {
        h.update(&(s.len() as u64).to_le_bytes());
        h.update(s.as_bytes());
    }
    json!({"profile":PROFILE,"checker":h.finalize().to_hex().as_str()})
}

type Counts = Rows<(Name, usize, usize), 128>;
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Prior {
    profile: Name,
    checker: Name,
    id: u64,
    closed: bool,
    files: [Name; 2],
    root: Name,
    budget: usize,
    axes: [(Name, Name); 2],
    cells: Rows<u8, 16384>,
    masks: [Rows<usize, 128>; 2],
    counts: [Counts; 2],
}

type Bound = (Rows<[usize; 4], 128>, Option<[usize; 2]>);
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Proof {
    profile: Name,
    checker: Name,
    id: u64,
    closed: bool,
    approval_blake3: Name,
    root: Name,
    extrema: [Bound; 2],
}

fn counts(rows: &Counts) -> Result<Box<[scope::Count<'_>]>> {
    Ok(rows
        .get()?
        .iter()
        .map(|(word, total, selected)| scope::Count {
            word,
            total: *total,
            selected: *selected,
        })
        .collect())
}

fn images(bound: &Bound) -> Result<Box<[path::Image]>> {
    Ok(bound
        .0
        .get()?
        .iter()
        .map(|&[a, b, c, d]| path::Image {
            left: Span { start: a, end: b },
            right: Span { start: c, end: d },
        })
        .collect())
}

fn witness<'a>(bound: &Bound, path: &'a [path::Image]) -> path::Witness<'a> {
    match bound.1 {
        Some([start, end]) => path::Witness::Blocked {
            path,
            at: Span { start, end },
        },
        None => path::Witness::Full(path),
    }
}

fn file(name: &OsStr, pin: &str) -> Result<Box<[u8]>> {
    hash(pin)?;
    let mut digest = None;
    let bytes = frame(File::open(name).map_err(|_| Reject::Io)?, &mut digest)?;
    if digest.as_deref() != Some(pin) {
        return Err(Reject::ApprovalMismatch);
    }
    if bytes.is_empty() {
        return Err(Reject::Incomplete);
    }
    Ok(bytes.into_boxed_slice())
}

fn envelope(out: &Value, profile: &str, checker: &str, closed: bool) -> Result<()> {
    if out["profile"] != profile {
        return Err(Reject::ProfileMismatch);
    }
    if out["checker"] != checker {
        return Err(Reject::CheckerMismatch);
    }
    if !closed {
        return Err(Reject::Incomplete);
    }
    Ok(())
}

fn span(s: Span) -> [usize; 2] {
    [s.start, s.end]
}

fn describe(
    out: &mut Value,
    checked: &transfer::Checked<'_>,
    lo: &[path::Image],
    hi: &[path::Image],
) {
    let embedding = &checked.embedding;
    out["steps"] = json!(embedding.result.steps);
    out["embedding"] = match embedding.result.outcome {
        path::Outcome::Unique => json!({"outcome":"unique"}),
        path::Outcome::Ambiguous {
            at,
            earliest,
            latest,
        } => json!({"outcome":"ambiguous",
            "at":span(at),"earliest":span(earliest),"latest":span(latest)}),
        path::Outcome::Impossible { forward, backward } => json!({"outcome":"impossible",
            "forward":span(forward),"backward":span(backward)}),
    };
    let selected = embedding.slot.masks[0];
    // Equality of the two checked image tuples is equivalent to uniqueness
    // on this subset, independent of whether the requested right mask agrees.
    out["image"] = if checked.transfer == transfer::Outcome::NoEmbedding {
        json!({"outcome":"no_embedding"})
    } else if selected.is_empty() {
        json!({"outcome":"empty"})
    } else {
        let restrict = |path: &[path::Image]| {
            selected
                .iter()
                .map(|&i| span(path[i].right))
                .collect::<Box<[_]>>()
        };
        let a = restrict(lo);
        let b = restrict(hi);
        json!({"outcome":if a==b {"unique"}else{"ambiguous"},"earliest":a,"latest":b})
    };
    out["transfer"] = match checked.transfer {
        transfer::Outcome::Universal => json!({"outcome":"universal"}),
        transfer::Outcome::NoEmbedding => json!({"outcome":"no_embedding"}),
        transfer::Outcome::EmptyMasks => json!({"outcome":"empty_masks"}),
        transfer::Outcome::DifferentSizes => json!({"outcome":"different_sizes"}),
        transfer::Outcome::Counterexample {
            rank,
            direction,
            image,
            actual,
            required,
        } => {
            let side = match direction {
                path::Direction::Earliest => "earliest",
                path::Direction::Latest => "latest",
            };
            json!({"outcome":"counterexample","rank":rank,"direction":side,
                "left":span(image.left),"right":span(image.right),"actual":actual,"required":required})
        }
    };
    out["outcome"] = json!("checked");
}

fn run(args: &[OsString], out: &mut Value) -> Result<()> {
    out["stage"] = json!("registration");
    let approved = args[2].to_str().ok_or(Reject::Malformed)?;
    let Object(p): Object<Prior> =
        serde_json::from_slice(&file(&args[1], approved)?).map_err(|_| Reject::Malformed)?;
    envelope(out, &p.profile, &p.checker, p.closed)?;
    out["approval_blake3"] = json!(approved);
    let plan_bytes = file(&args[3], &p.files[0])?;
    let scope_bytes = file(&args[4], &p.files[1])?;
    if plan_bytes.len() + scope_bytes.len() > MAX_BYTES {
        return Err(Reject::ResourceExhausted);
    }
    let cells = p
        .cells
        .get()?
        .iter()
        .map(|n| match n {
            0 => Ok(path::Cell::Forbidden),
            1 => Ok(path::Cell::Allowed),
            2 => Ok(path::Cell::Unknown),
            _ => Err(Reject::Malformed),
        })
        .collect::<Result<Box<[_]>>>()?;
    let [a, b] = &p.axes;
    let plan = path::Plan {
        left: path::Sequence {
            owner: &a.0,
            text: &a.1,
        },
        right: path::Sequence {
            owner: &b.0,
            text: &b.1,
        },
        relation: &cells,
        closed: p.closed,
    };
    let slot = slots::Slot {
        id: p.id,
        ppin: hash(&p.files[0])?,
        spin: hash(&p.files[1])?,
        root: hash(&p.root)?,
        budget: p.budget,
        masks: [p.masks[0].get()?, p.masks[1].get()?],
    };
    let lc = counts(&p.counts[0])?;
    let rc = counts(&p.counts[1])?;
    let scopes = [
        scope::Scope {
            mask: slot.masks[0],
            counts: &lc,
            closed: p.closed,
        },
        scope::Scope {
            mask: slot.masks[1],
            counts: &rc,
            closed: p.closed,
        },
    ];
    scope::check(plan, slot.root, scopes).map_err(|e| match e {
        scope::Error::Plan(path::Failure::Limit) => Reject::ResourceExhausted,
        scope::Error::Plan(path::Failure::Unsupported) => Reject::Unsupported,
        scope::Error::Plan(path::Failure::Incomplete) => Reject::Incomplete,
        scope::Error::Plan(path::Failure::Approval) => Reject::InputMismatch,
        _ => Reject::InvalidScope,
    })?;
    out["id"] = json!(slot.id);
    out["files"] = json!(p.files);
    out["root"] = json!(p.root);
    if args[0] == "--freeze" {
        out["outcome"] = json!("frozen");
        return Ok(());
    }

    out["stage"] = json!("evidence");
    let mut digest = None;
    let raw = frame(io::stdin().lock(), &mut digest)?;
    out["evidence_blake3"] = json!(digest);
    let Object(e): Object<Proof> = serde_json::from_slice(&raw).map_err(|_| Reject::Malformed)?;
    envelope(out, &e.profile, &e.checker, e.closed)?;
    if e.id != slot.id || e.approval_blake3.as_ref() != approved || e.root != p.root {
        return Err(Reject::InputMismatch);
    }
    let lo = images(&e.extrema[0])?;
    let hi = images(&e.extrema[1])?;
    let evidence = path::Evidence {
        pin: hash(&e.root)?,
        earliest: witness(&e.extrema[0], &lo),
        latest: witness(&e.extrema[1], &hi),
    };
    let registry = slots::Registry {
        closed: p.closed,
        slots: &[slot],
    };
    let item = slots::Submission {
        id: e.id,
        plan_bytes: &plan_bytes,
        scope_bytes: &scope_bytes,
        plan,
        scopes,
        evidence,
    };
    match transfer::verify(registry, &[item]) {
        Ok(result) => describe(out, &result[0], &lo, &hi),
        Err(err) => {
            use path::Failure as F;
            out["reason"] = json!(match err {
                slots::Failure::Replay(_, F::Budget) => "budget_exhausted",
                slots::Failure::Replay(_, F::Incomplete) => "incomplete",
                slots::Failure::Replay(_, F::Mismatch(path::Direction::Earliest)) =>
                    "earliest_mismatch",
                slots::Failure::Replay(_, F::Mismatch(path::Direction::Latest)) =>
                    "latest_mismatch",
                _ => "slot_mismatch",
            });
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).take(6).collect::<Box<[_]>>();
    let mut out = identity();
    let rc = match args.as_ref() {
        [flag] if flag == "--identity" => 0,
        [flag, ..] if args.len() == 5 && (flag == "--freeze" || flag == "--replay") => {
            out["outcome"] = json!("unknown");
            if let Err(e) = run(&args, &mut out) {
                out["reason"] = json!(e);
            }
            u8::from(out["outcome"] == "unknown")
        }
        _ => {
            eprintln!(
                "usage: paid-embedding-transfer --identity | --freeze APPROVAL APIN PLAN SCOPE | --replay APPROVAL APIN PLAN SCOPE < PROOF"
            );
            return ExitCode::from(2);
        }
    };
    let mut w = io::stdout().lock();
    if serde_json::to_writer(&mut w, &out).is_err()
        || w.write_all(b"\n").is_err()
        || w.flush().is_err()
    {
        return ExitCode::from(2);
    }
    ExitCode::from(rc)
}
