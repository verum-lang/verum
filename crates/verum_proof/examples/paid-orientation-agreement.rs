//! Check all signed paths for agreement under three independently named windows.
//! Reuses the paid-orientation program and path shapes. No decision or reply input.
#![forbid(unsafe_code)]

#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
#[allow(dead_code)]
mod renaming_wire;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;

use credit_wire::{Name, Reject, Result, Rows, hash};
use renaming_wire::{Span, check_identity, checker, decode, pin};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    env,
    ffi::OsString,
    fs::File,
    io::{self, Write},
    process::ExitCode,
};
use verum_proof::{paid_orientation_agreement as group, paid_provenance::orientation as signed};
use wire::Object;

fn identity() -> Value {
    let digest = checker(
        "Verum signed ASCII orientation agreement checker v1",
        &[
            group::PROFILE,
            signed::PROFILE,
            include_str!("paid-orientation-agreement.rs"),
            include_str!("../src/paid_orientation_agreement.rs"),
            include_str!("../src/paid_provenance/orientation.rs"),
            include_str!("../src/paid_provenance/variable_interval.rs"),
        ],
    );
    json!({"profile":group::PROFILE, "checker":digest.to_hex().as_str()})
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Program {
    id: Name,
    rule_json: Name,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Plan {
    profile: Name,
    checker: Name,
    closed: bool,
    owners: [Name; 3],
    root: Name,
    lessons: [Name; 2],
    facts: Name,
    question: Name,
    programs: Rows<Object<Program>, 128>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Reference {
    query: Object<Span>,
    anchor: Object<Span>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Orientation {
    sign: i8,
    // Missing is malformed. Only an explicit null can claim a boundary.
    #[serde(deserialize_with = "Option::deserialize")]
    reference: Option<Object<Reference>>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Path {
    window: usize,
    program: Name,
    query: Object<Span>,
    anchor: Object<Span>,
    event: Object<Span>,
    orientation: Object<Orientation>,
    mention: Object<Span>,
    source: Object<Span>,
    value: Rows<Name, 128>,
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
    paths: Rows<Object<Path>, 4096>,
}

fn refuse(out: &mut Value, error: group::Failure) {
    use group::Failure as G;
    use signed::Failure::*;
    let why = match error {
        G::Open => "open",
        G::Owner(i) => {
            out["window"] = json!(i);
            "invalid_owner"
        }
        G::Limit => "resource_exhausted",
        G::Approval => "approval_mismatch",
        G::Orientation(e) => {
            match e {
                NoContrast(i) => out["program"] = json!(i),
                AmbiguousLesson { window, program }
                | Unoriented { window, program }
                | Uncovered { window, program }
                | Lesson { window, program } => {
                    out["window"] = json!(window);
                    out["program"] = json!(program);
                }
                Missing(i) | Extra(i) | Position(i) | Sign(i) | SecondContact(i)
                | CopyMismatch(i) => out["path"] = json!(i),
                _ => {}
            }
            match e {
                Approval => "root_mismatch",
                Unsupported => "unsupported",
                Limit => "resource_exhausted",
                Roster => "invalid_roster",
                NoContrast(_) => "no_contrast",
                AmbiguousLesson { .. } => "ambiguous_lesson",
                Unoriented { .. } => "unoriented",
                Uncovered { .. } => "uncovered_contact",
                Lesson { .. } => "lesson_mismatch",
                Missing(_) => "missing_path",
                Extra(_) => "extra_path",
                Position(_) => "position_mismatch",
                Sign(_) => "sign_mismatch",
                SecondContact(_) => "reference_mismatch",
                CopyMismatch(_) => "copy_mismatch",
            }
        }
    };
    out["reason"] = json!(why);
}

fn run(args: &[OsString], out: &mut Value) -> Result<()> {
    out["stage"] = json!("plan");
    let pp = pin(&args[2])?;
    let p: Plan = decode(
        File::open(&args[1]).map_err(|_| Reject::Io)?,
        &mut out["plan_blake3"],
        Some(pp),
    )?;
    check_identity(&p.profile, &p.checker, out)?;
    if !p.closed {
        out["reason"] = json!("open_plan");
        return Ok(());
    }
    let programs = p
        .programs
        .get()?
        .iter()
        .map(|Object(r)| signed::Program {
            id: &r.id,
            rule_json: &r.rule_json,
        })
        .collect::<Box<[_]>>();
    let plan = group::Plan {
        closed: p.closed,
        owners: p.owners.each_ref().map(|s| s.as_ref()),
        orientation: signed::Plan {
            lessons: p.lessons.each_ref().map(|s| s.as_ref()),
            facts: &p.facts,
            question: &p.question,
            programs: &programs,
        },
    };
    out["stage"] = json!("freeze");
    let root = hash(&p.root)?;
    match plan.orientation.pin() {
        Ok(x) if x == root => {}
        Ok(_) => {
            out["reason"] = json!("root_mismatch");
            return Ok(());
        }
        Err(e) => {
            refuse(out, group::Failure::Orientation(e));
            return Ok(());
        }
    }
    let approved = match args.get(3) {
        Some(s) => hash(pin(s)?)?,
        None => match plan.pin() {
            Ok(pin) => pin,
            Err(e) => {
                refuse(out, e);
                return Ok(());
            }
        },
    };
    let frozen = match group::freeze(plan, approved) {
        Ok(f) => f,
        Err(e) => {
            refuse(out, e);
            return Ok(());
        }
    };
    out["root"] = json!(p.root);
    out["approval"] = json!(blake3::Hash::from(approved).to_hex().as_str());
    if args.len() == 3 {
        out["outcome"] = json!("frozen");
        return Ok(());
    }

    out["stage"] = json!("evidence");
    let e: Packet = decode(io::stdin().lock(), &mut out["evidence_blake3"], None)?;
    check_identity(&e.profile, &e.checker, out)?;
    let problem = if e.plan_blake3.as_ref() != pp {
        Some("evidence_plan_mismatch")
    } else if hash(&e.approval)? != approved {
        Some("evidence_approval_mismatch")
    } else if hash(&e.root)? != root {
        Some("evidence_root_mismatch")
    } else if !e.closed {
        Some("open_journal")
    } else {
        None
    };
    if let Some(reason) = problem {
        out["reason"] = json!(reason);
        return Ok(());
    }

    let paths = e.paths.get()?;
    let values = paths
        .iter()
        .map(|Object(p)| {
            Ok(p.value
                .get()?
                .iter()
                .map(|w| w.as_ref())
                .collect::<Box<[&str]>>())
        })
        .collect::<Result<Box<[_]>>>()?;
    let records = paths
        .iter()
        .zip(values.iter())
        .map(|(Object(p), value)| signed::Path {
            window: p.window,
            program: &p.program,
            query: p.query.0.range(),
            anchor: p.anchor.0.range(),
            event: p.event.0.range(),
            sign: p.orientation.0.sign,
            reference: p
                .orientation
                .0
                .reference
                .as_ref()
                .map(|Object(r)| signed::Reference {
                    query: r.query.0.range(),
                    anchor: r.anchor.0.range(),
                }),
            mention: p.mention.0.range(),
            source: p.source.0.range(),
            value,
        })
        .collect::<Box<[_]>>();
    out["stage"] = json!("verify");
    let proof = group::Evidence {
        pin: approved,
        closed: e.closed,
        orientation: signed::Evidence {
            pin: root,
            paths: &records,
        },
    };
    match frozen.verify(proof) {
        Err(err) => refuse(out, err),
        Ok(c) => {
            out["outcome"] = json!("checked_agreement");
            out["paths"] = json!(c.orientation.paths);
            out["scene_paths"] = json!(c.orientation.scene_paths);
            out["witness"] = json!(c.witness);
            out["repeated_pivot"] = json!(c.repeated_pivot);
            out["agreement"] = json!(match c.agreement {
                group::Agreement::SingleAddress => "single_address",
                group::Agreement::CompetingAddresses => "competing_addresses",
                group::Agreement::ConflictingText => "conflicting_text",
            });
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
            out["decision"] = Value::Null;
            out["execution"] = json!("not_checked");
            out["payment"] = json!("not_checked");
            if let Err(e) = run(&args, &mut out) {
                out["reason"] = json!(e);
            }
            u8::from(out["outcome"] == "unknown")
        }
        _ => {
            eprintln!(
                "usage: paid-orientation-agreement --identity | --freeze PLAN PPIN | --replay PLAN PPIN APIN < EVIDENCE"
            );
            return ExitCode::from(2);
        }
    };
    let mut output = io::stdout().lock();
    if serde_json::to_writer(&mut output, &out).is_err()
        || output.write_all(b"\n").is_err()
        || output.flush().is_err()
    {
        return ExitCode::from(2);
    }
    ExitCode::from(rc)
}
