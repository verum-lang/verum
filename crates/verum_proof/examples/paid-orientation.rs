//! Check an independently pinned ASCII orientation before reading any paths.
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
use verum_proof::{paid_provenance::orientation as model, paid_suffix as core};
use wire::Object;

fn identity() -> Value {
    let mut h = blake3::Hasher::new_derive_key("Verum direct ASCII orientation checker v1");
    h.update(core::checker_identity().as_bytes());
    for text in [
        model::PROFILE,
        include_str!("paid-orientation.rs"),
        include_str!("../src/paid_provenance/orientation.rs"),
        include_str!("../src/paid_provenance.rs"),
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
struct Rule {
    id: Name,
    rule_json: Name,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    profile: Name,
    checker: Name,
    closed: bool,
    lessons: [Name; 2],
    facts: Name,
    question: Name,
    programs: Rows<Object<Rule>, 128>,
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
struct Reference {
    query: Object<Span>,
    anchor: Object<Span>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Orientation {
    sign: i8,
    // Explicit null is the boundary reference. Omission must never select it.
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
struct Witness {
    profile: Name,
    checker: Name,
    plan_blake3: Name,
    root: Name,
    closed: bool,
    paths: Rows<Object<Path>, 4096>,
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
    });
    match why {
        NoContrast(i) => reply["program"] = json!(i),
        AmbiguousLesson { window, program }
        | Unoriented { window, program }
        | Uncovered { window, program }
        | Lesson { window, program } => {
            reply["window"] = json!(window);
            reply["program"] = json!(program);
        }
        Missing(i) | Extra(i) | Position(i) | Sign(i) | SecondContact(i) | CopyMismatch(i) => {
            reply["path"] = json!(i)
        }
        _ => {}
    }
}

fn run(path: &OsStr, ppin: &OsStr, root: Option<&OsStr>, reply: &mut Value) -> Result<()> {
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
    let programs = p
        .programs
        .get()?
        .iter()
        .map(|Object(r)| model::Program {
            id: &r.id,
            rule_json: &r.rule_json,
        })
        .collect::<Box<[_]>>();
    let plan = model::Plan {
        lessons: [&p.lessons[0], &p.lessons[1]],
        facts: &p.facts,
        question: &p.question,
        programs: &programs,
    };

    reply["stage"] = json!("freeze");
    let approved = match root {
        Some(s) => hash(s.to_str().ok_or(Reject::Malformed)?)?,
        None => match plan.pin() {
            Ok(pin) => pin,
            Err(why) => {
                refuse(reply, why);
                return Ok(());
            }
        },
    };
    if let Err(why) = model::freeze(plan, approved) {
        refuse(reply, why);
        return Ok(());
    }
    reply["root"] = json!(blake3::Hash::from(approved).to_hex().as_str());
    if root.is_none() {
        reply["outcome"] = json!("frozen");
        return Ok(());
    }

    reply["stage"] = json!("evidence");
    let e: Witness = decode(io::stdin().lock(), &mut reply["evidence_blake3"], None)?;
    check_identity(&e.profile, &e.checker, reply)?;
    if hash(&e.plan_blake3)? != expected {
        reply["reason"] = json!("evidence_plan_mismatch");
        return Ok(());
    }
    let pin = hash(&e.root)?;
    if pin != approved {
        reply["reason"] = json!("evidence_root_mismatch");
        return Ok(());
    }
    if !e.closed {
        reply["reason"] = json!("open_journal");
        return Ok(());
    }
    let paths = e.paths.get()?;
    let values = paths
        .iter()
        .map(|Object(p)| {
            Ok(p.value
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
            let orientation = &p.orientation.0;
            model::Path {
                window: p.window,
                program: &p.program,
                query: p.query.0.range(),
                anchor: p.anchor.0.range(),
                event: p.event.0.range(),
                sign: orientation.sign,
                reference: orientation
                    .reference
                    .as_ref()
                    .map(|Object(r)| model::Reference {
                        query: r.query.0.range(),
                        anchor: r.anchor.0.range(),
                    }),
                mention: p.mention.0.range(),
                source: p.source.0.range(),
                value,
            }
        })
        .collect::<Box<[_]>>();
    reply["stage"] = json!("verify");
    match model::verify(
        plan,
        approved,
        model::Evidence {
            pin,
            paths: &records,
        },
    ) {
        Err(why) => refuse(reply, why),
        Ok(checked) => {
            reply["outcome"] = json!("matched");
            reply["paths"] = json!(checked.paths);
            reply["scene_paths"] = json!(checked.scene_paths);
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).take(5).collect::<Box<[_]>>();
    let mut reply = identity();
    let rc = match args.as_ref() {
        [flag] if flag == "--identity" => 0,
        [flag, path, pin, rest @ ..]
            if (flag == "--freeze" && rest.is_empty())
                || (flag == "--replay" && rest.len() == 1) =>
        {
            reply["outcome"] = json!("unknown");
            reply["decision"] = Value::Null;
            reply["execution"] = json!("not_checked");
            reply["payment"] = json!("not_checked");
            if let Err(e) = run(path, pin, rest.first().map(|s| s.as_os_str()), &mut reply) {
                reply["reason"] = json!(e);
            }
            u8::from(reply["outcome"] == "unknown")
        }
        _ => {
            eprintln!(
                "usage: paid-orientation --identity | --freeze PLAN PPIN | --replay PLAN PPIN ROOT < E"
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
