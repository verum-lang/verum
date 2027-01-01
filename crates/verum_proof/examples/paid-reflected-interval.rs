//! One approved direct contact pair, variable width, either physical order.
//! The held-out scene has no reply. Freeze the program before reading evidence.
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
use verum_proof::paid_provenance::variable_interval::{self as interval, reflected};
use wire::Object;

fn identity() -> Value {
    let digest = checker(
        "Verum reflected ASCII variable interval checker v1",
        &[
            reflected::PROFILE,
            interval::PROFILE,
            include_str!("paid-reflected-interval.rs"),
            include_str!("../src/paid_provenance/variable_interval.rs"),
        ],
    );
    json!({"profile":reflected::PROFILE, "checker":digest.to_hex().as_str()})
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Lesson {
    owner: Name,
    text: Name,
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
    lessons: [Object<Lesson>; 2],
    owner: Name,
    facts: Name,
    question: Name,
    programs: Rows<Object<Program>, 128>,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum Opposite {
    Contact {
        query: Object<Span>,
        anchor: Object<Span>,
    },
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Path {
    window: usize,
    program: Name,
    query: Object<Span>,
    anchor: Object<Span>,
    event: Object<Span>,
    context: Object<Span>,
    opposite: Object<Opposite>,
    mention: Object<Span>,
    source: Object<Span>,
    value: Rows<Name, 128>,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Evidence {
    profile: Name,
    checker: Name,
    closed: bool,
    plan_blake3: Name,
    root: Name,
    paths: Rows<Object<Path>, 4096>,
    signs: Rows<i8, 4096>,
}

fn refuse(out: &mut Value, error: reflected::Failure) {
    use interval::Failure::*;
    use reflected::Failure as R;
    let reason = match error {
        R::Approval => "root_mismatch",
        R::Open => "open",
        R::MissingSign(i) | R::ExtraSign(i) | R::Sign(i) => {
            out["path"] = json!(i);
            match error {
                R::MissingSign(_) => "missing_sign",
                R::ExtraSign(_) => "extra_sign",
                _ => "sign_mismatch",
            }
        }
        R::Interval(e) => {
            match e {
                AmbiguousLesson(i) => out["window"] = json!(i),
                Uncovered { window, program } | LessonMismatch { window, program } => {
                    out["window"] = json!(window);
                    out["program"] = json!(program);
                }
                Missing(i) | Extra(i) | Position(i) | OppositeMismatch(i) | CopyMismatch(i) => {
                    out["path"] = json!(i)
                }
                _ => {}
            }
            match e {
                Approval => "interval_root_mismatch",
                Unsupported => "unsupported",
                Limit => "resource_exhausted",
                Roster => "invalid_roster",
                NoContrast => "no_contrast",
                AmbiguousLesson(_) => "ambiguous_lesson",
                Uncovered { .. } => "uncovered_contact",
                LessonMismatch { .. } => "lesson_mismatch",
                Missing(_) => "missing_path",
                Extra(_) => "extra_path",
                Position(_) => "position_mismatch",
                OppositeMismatch(_) => "opposite_mismatch",
                CopyMismatch(_) => "copy_mismatch",
            }
        }
    };
    out["reason"] = json!(reason);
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
        .map(|Object(q)| interval::Program {
            id: &q.id,
            rule_json: &q.rule_json,
        })
        .collect::<Box<[_]>>();
    let plan = reflected::Plan {
        closed: p.closed,
        interval: interval::Plan {
            lessons: p.lessons.each_ref().map(|Object(l)| interval::Lesson {
                owner: &l.owner,
                text: &l.text,
            }),
            owner: &p.owner,
            facts: &p.facts,
            question: &p.question,
            programs: &programs,
        },
    };
    out["stage"] = json!("freeze");
    let approved = match args.get(3) {
        Some(root) => hash(root.to_str().ok_or(Reject::Malformed)?)?,
        None => match plan.pin() {
            Ok(root) => root,
            Err(e) => return Ok(refuse(out, e)),
        },
    };
    let frozen = match reflected::freeze(plan, approved) {
        Ok(f) => f,
        Err(e) => return Ok(refuse(out, e)),
    };
    out["root"] = json!(blake3::Hash::from(approved).to_hex().as_str());
    let Some(epin) = args.get(4) else {
        out["outcome"] = json!("frozen");
        return Ok(());
    };

    // No attempted read before plan admission and external digest validation.
    out["stage"] = json!("evidence");
    let ep = pin(epin)?;
    let e: Evidence = decode(io::stdin().lock(), &mut out["evidence_blake3"], Some(ep))?;
    check_identity(&e.profile, &e.checker, out)?;
    let root = hash(&e.root)?;
    let refusal = if e.plan_blake3.as_ref() != pp {
        Some("evidence_plan_mismatch")
    } else if root != approved {
        Some("evidence_root_mismatch")
    } else if !e.closed {
        Some("open_journal")
    } else {
        None
    };
    if let Some(reason) = refusal {
        out["reason"] = json!(reason);
        return Ok(());
    }
    let paths = e.paths.get()?;
    let signs = e.signs.get()?;
    let values = paths
        .iter()
        .map(|Object(path)| {
            Ok(path
                .value
                .get()?
                .iter()
                .map(|word| word.as_ref())
                .collect::<Box<[&str]>>())
        })
        .collect::<Result<Box<[_]>>>()?;
    let records = paths
        .iter()
        .zip(values.iter())
        .map(|(Object(p), value)| {
            let Opposite::Contact { query, anchor } = &p.opposite.0;
            interval::Path {
                window: p.window,
                program: &p.program,
                query: p.query.0.range(),
                anchor: p.anchor.0.range(),
                event: p.event.0.range(),
                context: p.context.0.range(),
                opposite: interval::Opposite::Contact {
                    query: query.0.range(),
                    anchor: anchor.0.range(),
                },
                mention: p.mention.0.range(),
                source: p.source.0.range(),
                value,
            }
        })
        .collect::<Box<[_]>>();
    out["stage"] = json!("verify");
    match frozen.verify(reflected::Evidence {
        closed: e.closed,
        pin: root,
        paths: &records,
        signs,
    }) {
        Err(e) => refuse(out, e),
        Ok(checked) => {
            out["outcome"] = json!("matched");
            out["paths"] = json!(records.len());
            out["scene_paths"] = json!(checked.scene_paths);
            out["reflected_scene_paths"] = json!(checked.reflected_scene_paths);
            out["agreement"] = json!(match checked.agreement {
                interval::Agreement::SingleAddress => "single_address",
                interval::Agreement::CompetingAddresses => "competing_addresses",
                interval::Agreement::ConflictingText => "conflicting_text",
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
        [flag, ..]
            if (flag == "--freeze" && args.len() == 3)
                || (flag == "--replay" && args.len() == 5) =>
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
                "usage: paid-reflected-interval --identity | --freeze PLAN PPIN | --replay PLAN PPIN ROOT EPIN < EVIDENCE"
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
