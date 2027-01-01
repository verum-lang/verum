//! Opt-in preflight for one canonical paid-embedding-transfer approval.
//! No path, stdin or claim about the origin of the selected words.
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
    paid_embedding as path,
    paid_embedding_relation::{self as relation, Error},
    paid_embedding_scope as scope,
    paid_embedding_slots::Slot,
    paid_suffix,
};
use wire::Object;

const TRANSFER: &str = "verum-typed-embedding-transfer/1";

fn identity() -> Value {
    fn bind(domain: &str, base: blake3::Hash, pieces: &[&str]) -> blake3::Hash {
        let mut h = blake3::Hasher::new_derive_key(domain);
        h.update(base.as_bytes());
        for s in pieces {
            h.update(&(s.len() as u64).to_le_bytes());
            h.update(s.as_bytes());
        }
        h.finalize()
    }
    let transfer = bind(
        "Verum typed embedding transfer checker v1",
        paid_suffix::checker_identity(),
        &[
            TRANSFER,
            include_str!("paid-embedding-transfer.rs"),
            include_str!("../src/paid_embedding.rs"),
            include_str!("../src/paid_embedding_scope.rs"),
            include_str!("../src/paid_embedding_slots.rs"),
            include_str!("../src/paid_embedding_transfer.rs"),
            include_str!("credit_wire/mod.rs"),
            include_str!("graph_replay/wire.rs"),
        ],
    );
    let checker = bind(
        "Verum ASCII embedding relation checker v1",
        transfer,
        &[
            relation::PROFILE,
            include_str!("paid-embedding-relation.rs"),
            include_str!("../src/paid_embedding_relation.rs"),
        ],
    );
    json!({"profile":relation::PROFILE,"checker":checker.to_hex().as_str(),
    "transfer_profile":TRANSFER,"transfer_checker":transfer.to_hex().as_str()})
}

type Counts = Rows<(Name, usize, usize), 128>;
type Question = (Name, Name, Rows<usize, 128>, Counts);

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    profile: Name,
    checker: Name,
    closed: bool,
    slot: (u64, usize, [Name; 2]),
    questions: [Question; 2],
    proposal: (Name, Rows<u8, 16384>),
}

fn file(name: &OsStr, pin: &OsStr) -> Result<Box<[u8]>> {
    let pin = pin.to_str().ok_or(Reject::Malformed)?;
    hash(pin)?;
    let mut actual = None;
    let raw = frame(File::open(name).map_err(|_| Reject::Io)?, &mut actual)?;
    if actual.as_deref() != Some(pin) {
        return Err(Reject::ApprovalMismatch);
    }
    Ok(raw.into_boxed_slice())
}

fn counts(c: &Counts) -> Result<Box<[scope::Count<'_>]>> {
    Ok(c.get()?
        .iter()
        .map(|(word, n, m)| scope::Count {
            word,
            total: *n,
            selected: *m,
        })
        .collect())
}

fn diagnose(out: &mut Value, e: Error) -> &'static str {
    use path::Failure as F;
    match e {
        Error::Pair {
            left,
            right,
            expected,
        } => {
            out["site"] = json!({"left":left,"right":right,"expected":u8::from(expected==path::Cell::Allowed)});
            "pair_mismatch"
        }
        Error::Shape => "unsupported_shape",
        Error::Mask(i) | Error::Scope(scope::Error::Mask(i)) => {
            out["site"] = json!({"side":i});
            "mask_mismatch"
        }
        Error::Scope(scope::Error::Inventory(i)) => {
            out["site"] = json!({"side":i});
            "inventory_mismatch"
        }
        Error::Scope(scope::Error::Multiplicity { side, group }) => {
            out["site"] = json!({"side":side,"group":group});
            "multiplicity_mismatch"
        }
        Error::Plan(f) | Error::Scope(scope::Error::Plan(f)) => match f {
            F::Incomplete => "incomplete",
            F::ExtraCells => "extra_cells",
            F::Limit => "resource_exhausted",
            F::Unsupported => "unsupported",
            F::Approval => "root_mismatch",
            F::Budget | F::Mismatch(_) => "unexpected_path_failure",
        },
    }
}

fn run(args: &[OsString], out: &mut Value) -> Result<()> {
    out["stage"] = json!("request");
    let Object(req): Object<Request> =
        serde_json::from_slice(&file(&args[1], &args[2])?).map_err(|_| Reject::Malformed)?;
    if out["profile"] != req.profile.as_ref() {
        return Err(Reject::ProfileMismatch);
    }
    if out["checker"] != req.checker.as_ref() {
        return Err(Reject::CheckerMismatch);
    }
    if !req.closed {
        return Err(Reject::Incomplete);
    }
    out["request_blake3"] = json!(args[2].to_str());
    let [a, b] = &req.questions;
    let (id, budget, files) = req.slot;
    let (root, rows) = req.proposal;
    let cells = rows.get()?;
    let slot = Slot {
        id,
        budget,
        ppin: hash(&files[0])?,
        spin: hash(&files[1])?,
        root: hash(&root)?,
        masks: [a.2.get()?, b.2.get()?],
    };
    let ac = a.3.get()?;
    let bc = b.3.get()?;
    let matrix = cells
        .iter()
        .map(|v| match v {
            0 => Ok(path::Cell::Forbidden),
            1 => Ok(path::Cell::Allowed),
            2 => Ok(path::Cell::Unknown),
            _ => Err(Reject::Malformed),
        })
        .collect::<Result<Box<[_]>>>()?;
    let plan = path::Plan {
        left: path::Sequence {
            owner: &a.0,
            text: &a.1,
        },
        right: path::Sequence {
            owner: &b.0,
            text: &b.1,
        },
        relation: &matrix,
        closed: true,
    };
    let lc = counts(&a.3)?;
    let rc = counts(&b.3)?;
    let scopes = [
        scope::Scope {
            mask: slot.masks[0],
            counts: &lc,
            closed: true,
        },
        scope::Scope {
            mask: slot.masks[1],
            counts: &rc,
            closed: true,
        },
    ];
    out["stage"] = json!("relation");
    if let Err(e) = relation::check(slot, plan, scopes) {
        let reason = diagnose(out, e);
        out["reason"] = json!(reason);
        return Ok(());
    }
    // A single canonical serialization, not a second parser for the old
    // protocol. The consumer must pass this same APIN into the transfer client.
    out["stage"] = json!("approval");
    let actual = file(&args[3], &args[4])?;
    let prior = json!({"axes":[[a.0,a.1],[b.0,b.1]],"budget":budget,"cells":cells,
        "checker":out["transfer_checker"],"closed":true,"counts":[ac,bc],"files":files,
        "id":id,"masks":slot.masks,"profile":TRANSFER,"root":root});
    let mut bytes = serde_json::to_vec(&prior).map_err(|_| Reject::Malformed)?;
    bytes.push(b'\n');
    if actual.as_ref() != bytes.as_slice() {
        return Err(Reject::InputMismatch);
    }
    out["approval_blake3"] = json!(args[4].to_str());
    out["outcome"] = json!("relation_checked");
    out["root"] = json!(root);
    out["id"] = json!(id);
    out["cells"] = json!(cells.len());
    Ok(())
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).take(6).collect::<Box<[_]>>();
    let mut out = identity();
    let rc = match args.as_ref() {
        [flag] if flag == "--identity" => 0,
        [flag, _, _, _, _] if flag == "--check" => {
            out["outcome"] = json!("unknown");
            if let Err(e) = run(&args, &mut out) {
                out["reason"] = json!(e);
            }
            u8::from(out["outcome"] == "unknown")
        }
        _ => {
            eprintln!(
                "usage: paid-embedding-relation --identity | --check REQUEST RPIN APPROVAL APIN"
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
