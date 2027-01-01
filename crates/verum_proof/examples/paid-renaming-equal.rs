//! A plan contains the complete two lessons, but no proposed records.
//! Its file pin and the independent strict pin are checked before stdin.
//! A registration commits the input only. No future trial is read.
#![forbid(unsafe_code)]
#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
mod renaming_wire;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;

use credit_wire::{Name, Reject, Result, Rows, hash};
use renaming_wire::{
    Lessons, Pattern, Programs, Records, Slots, Span, check_identity, checker, decode,
    decode_records, inputs, pin, refuse,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    env,
    ffi::OsString,
    fs::File,
    io::{self, Write},
    process::ExitCode,
};
use verum_proof::{
    paid_embedding::Image, paid_embedding_equal as equal, paid_provenance::renaming as model,
    paid_suffix::Span as Range,
};
use wire::Object;

fn identity() -> Value {
    let digest = checker(
        "Verum ASCII equal question checker v1",
        &[
            equal::PROFILE,
            include_str!("paid-renaming-equal.rs"),
            include_str!("../src/paid_embedding.rs"),
            include_str!("../src/paid_embedding_equal.rs"),
        ],
    );
    json!({"profile":equal::PROFILE,"checker":digest.to_hex().as_str()})
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    profile: Name,
    checker: Name,
    closed: bool,
    root: Name,
    lessons: Lessons,
    slots: Slots,
    pattern: Pattern,
    programs: Programs,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Pivot {
    rank: usize,
    position: usize,
    mask_ranks: [usize; 2],
    anchors: [Object<Span>; 2],
    sources: [Object<Span>; 2],
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Packet {
    profile: Name,
    checker: Name,
    closed: bool,
    plan_blake3: Name,
    root: Name,
    approval: Name,
    records: Records,
    words: Rows<[usize; 4], 128>,
    pivots: Rows<Object<Pivot>, 128>,
}

fn reject(out: &mut Value, error: equal::Error) {
    use equal::Error::*;
    let (reason, site) = match error {
        Lessons(e) => return refuse(out, e),
        Approval => ("approval_mismatch", Value::Null),
        Open => ("open", Value::Null),
        Limit => ("resource_exhausted", Value::Null),
        Unsupported => ("unsupported", Value::Null),
        WordCount => ("word_count", Value::Null),
        ProgramCount => ("program_count", Value::Null),
        Word { side, position } => ("word_mismatch", json!({"side":side,"position":position})),
        Ambiguous { side, program } => ("ambiguous_anchor", json!({"side":side,"program":program})),
        Pivot(program) => ("pivot_mismatch", json!({"program":program})),
        MaskRank { side, program } => {
            ("mask_rank_mismatch", json!({"side":side,"program":program}))
        }
        Address { side, program } => ("address_mismatch", json!({"side":side,"program":program})),
    };
    out["reason"] = json!(reason);
    if !site.is_null() {
        out["site"] = site;
    }
}

fn run(args: &[OsString], out: &mut Value) -> Result<()> {
    out["stage"] = json!("plan");
    let pp = pin(&args[2])?;
    let plan: Plan = decode(
        File::open(&args[1]).map_err(|_| Reject::Io)?,
        &mut out["plan_blake3"],
        Some(pp),
    )?;
    check_identity(&plan.profile, &plan.checker, out)?;
    if !plan.closed {
        return Err(Reject::Incomplete);
    }
    let terms = inputs(&plan.lessons, &plan.slots, &plan.pattern, &plan.programs)?;
    let pair = terms.pair();
    let root = match pair.pin() {
        Ok(pin) => pin,
        Err(e) => {
            refuse(out, e);
            return Ok(());
        }
    };
    if hash(&plan.root)? != root {
        refuse(out, model::Failure::Approval);
        return Ok(());
    }
    let approved = equal::pin(root);
    if args.len() == 4 && hash(pin(&args[3])?)? != approved {
        return Err(Reject::ApprovalMismatch);
    }
    out["pair_root"] = json!(plan.root);
    out["approval"] = json!(blake3::Hash::from_bytes(approved).to_hex().as_str());
    if args.len() == 3 {
        out["outcome"] = json!("registered");
        return Ok(());
    }
    out["stage"] = json!("evidence");
    let packet: Packet = decode(io::stdin().lock(), &mut out["evidence_blake3"], None)?;
    check_identity(&packet.profile, &packet.checker, out)?;
    if !packet.closed {
        return Err(Reject::Incomplete);
    }
    if packet.plan_blake3.as_ref() != pp || packet.root != plan.root {
        return Err(Reject::InputMismatch);
    }
    if hash(&packet.approval)? != approved {
        return Err(Reject::ApprovalMismatch);
    }
    let records = decode_records(&packet.records)?;
    let words = packet
        .words
        .get()?
        .iter()
        .map(|&[a, b, c, d]| Image {
            left: Range { start: a, end: b },
            right: Range { start: c, end: d },
        })
        .collect::<Box<[_]>>();
    let pivots = packet
        .pivots
        .get()?
        .iter()
        .map(|Object(p)| equal::Pivot {
            rank: p.rank,
            position: p.position,
            mask_ranks: p.mask_ranks,
            anchors: p.anchors.each_ref().map(|x| x.0.range()),
            sources: p.sources.each_ref().map(|x| x.0.range()),
        })
        .collect::<Box<[_]>>();
    let evidence = equal::Evidence {
        closed: true,
        lessons: model::Evidence {
            pin: root,
            closed: true,
            records: &records,
        },
        words: &words,
        pivots: &pivots,
    };
    match equal::verify(approved, pair, evidence) {
        Err(e) => reject(out, e),
        Ok(_) => {
            out["outcome"] = json!("checked_equal");
            out["records"] = json!(records.len());
            out["words"] = json!(words.len());
            out["programs"] = json!(pivots.len());
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).take(5).collect::<Box<[_]>>();
    let mut out = identity();
    let rc = match args.as_ref() {
        [flag] if flag == "--identity" => 0,
        [flag, ..]
            if (flag == "--freeze" && args.len() == 3)
                || (flag == "--replay" && args.len() == 4) =>
        {
            out["outcome"] = json!("unknown");
            if let Err(e) = run(&args, &mut out) {
                out["reason"] = json!(e);
            }
            u8::from(out["outcome"] == "unknown")
        }
        _ => {
            eprintln!(
                "usage: paid-renaming-equal --identity | --freeze PLAN PPIN | --replay PLAN PPIN EPIN < EVIDENCE"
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
