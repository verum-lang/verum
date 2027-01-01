//! Check an independently pinned ASCII lesson pair before the trial, and both before the reply.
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
use verum_proof::{paid_provenance::renaming as model, paid_suffix as core};
use wire::Object;

fn identity() -> Value {
    let mut h = blake3::Hasher::new_derive_key("Verum ASCII contact renaming checker v1");
    h.update(core::checker_identity().as_bytes());
    for text in [
        model::PROFILE,
        include_str!("paid-renaming.rs"),
        include_str!("../src/paid_provenance/renaming.rs"),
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
struct Lesson {
    owner: Name,
    text: Name,
    mask: Rows<usize, 128>,
}
impl Lesson {
    fn claim(&self) -> Result<model::Lesson<'_>> {
        Ok(model::Lesson {
            owner: &self.owner,
            text: &self.text,
            mask: self.mask.get()?,
        })
    }
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Scene {
    owner: Name,
    facts: Name,
    question: Name,
    mask: Rows<usize, 128>,
}
impl Scene {
    fn claim(&self) -> Result<model::Scene<'_>> {
        Ok(model::Scene {
            owner: &self.owner,
            facts: &self.facts,
            question: &self.question,
            mask: self.mask.get()?,
        })
    }
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Program {
    id: Name,
    rule_json: Name,
}
#[derive(Deserialize)]
#[serde(untagged)]
enum Atom {
    L(Name),
    V(usize),
}
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase", deny_unknown_fields)]
enum Record {
    Row {
        window: usize,
        row: usize,
        event: Object<Span>,
    },
    Contact {
        slot: usize,
        query: Object<Span>,
        anchor: Object<Span>,
    },
    Copy {
        program: Name,
        slot: usize,
        query: Object<Span>,
        anchor: Object<Span>,
        source: Object<Span>,
        value: Name,
    },
}
type Records = Rows<Object<Record>, 4096>;
fn decode_records(r: &Records) -> Result<Box<[model::Record<'_>]>> {
    Ok(r.get()?
        .iter()
        .map(|Object(x)| match x {
            Record::Row { window, row, event } => model::Record::Row {
                window: *window,
                row: *row,
                event: event.0.range(),
            },
            Record::Contact {
                slot,
                query,
                anchor,
            } => model::Record::Contact {
                slot: *slot,
                query: query.0.range(),
                anchor: anchor.0.range(),
            },
            Record::Copy {
                program,
                slot,
                query,
                anchor,
                source,
                value,
            } => model::Record::Copy {
                program,
                slot: *slot,
                query: query.0.range(),
                anchor: anchor.0.range(),
                source: source.0.range(),
                value,
            },
        })
        .collect())
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Pair {
    profile: Name,
    checker: Name,
    closed: bool,
    root: Name,
    lessons: [Object<Lesson>; 2],
    slots: Rows<usize, 128>,
    pattern: Rows<Atom, 128>,
    programs: Rows<Object<Program>, 128>,
    records: Records,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Trial {
    profile: Name,
    checker: Name,
    closed: bool,
    pair_blake3: Name,
    root: Name,
    target: Object<Scene>,
    control: Object<Scene>,
    records: Records,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Observation {
    profile: Name,
    checker: Name,
    closed: bool,
    pair_blake3: Name,
    trial_blake3: Name,
    owner: Name,
    response: Name,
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

fn span(s: core::Span) -> Value {
    json!({"start":s.start,"end":s.end})
}
fn refuse(out: &mut Value, e: model::Failure) {
    use model::Failure::*;
    out["reason"] = json!(match e {
        Limit => "resource_exhausted",
        Unsupported => "unsupported",
        Approval => "root_mismatch",
        Open => "open",
        Roster => "invalid_roster",
        NoReduction => "no_reduction",
        Pattern(_) => "pattern_mismatch",
        Equality(_) => "equality_mismatch",
        Mask(_) => "mask_mismatch",
        Split(_) => "split_contacts",
        AmbiguousLesson(_) => "ambiguous_lesson",
        LessonMismatch(_) => "lesson_mismatch",
        Uncovered { .. } => "uncovered",
        Missing(_) => "missing_record",
        Extra(_) => "extra_record",
        Mismatch(_) => "record_mismatch",
        CompetingAddresses(_) => "competing_addresses",
        ConflictingText(_) => "conflicting_text",
        UnverifiedContact { .. } => "unverified_contact",
        ControlMismatch => "control_mismatch",
    });
    match e {
        Pattern(i) | Equality(i) => out["slot"] = json!(i),
        Mask(i)
        | Split(i)
        | AmbiguousLesson(i)
        | LessonMismatch(i)
        | CompetingAddresses(i)
        | ConflictingText(i) => out["window"] = json!(i),
        Missing(i) | Extra(i) | Mismatch(i) => out["record"] = json!(i),
        Uncovered { window, program } => {
            out["window"] = json!(window);
            out["program"] = json!(program);
        }
        UnverifiedContact {
            window,
            row,
            omitted,
            seeds,
            query,
            anchor,
            source,
        } => {
            out["challenge"] = json!({"window":window,"row":row,"omitted":span(omitted),"seeds":seeds.map(span),
        "query":span(query),"anchor":span(anchor),"source":span(source)});
        }
        _ => {}
    }
}
fn pin(s: &OsStr) -> Result<&str> {
    let t = s.to_str().ok_or(Reject::Malformed)?;
    hash(t)?;
    Ok(t)
}
fn run(args: &[std::ffi::OsString], out: &mut Value) -> Result<()> {
    out["stage"] = json!("pair");
    let pp = pin(&args[2])?;
    let a: Pair = decode(
        File::open(&args[1]).map_err(|_| Reject::Io)?,
        &mut out["pair_blake3"],
        Some(pp),
    )?;
    check_identity(&a.profile, &a.checker, out)?;
    if !a.closed {
        out["reason"] = json!("open_pair");
        return Ok(());
    }
    let pair_pin = hash(&a.root)?;
    let pattern = a
        .pattern
        .get()?
        .iter()
        .map(|x| match x {
            Atom::L(s) => model::Atom::Literal(s),
            Atom::V(i) => model::Atom::Variable(*i),
        })
        .collect::<Box<[_]>>();
    let programs = a
        .programs
        .get()?
        .iter()
        .map(|Object(p)| model::Program {
            id: &p.id,
            rule_json: &p.rule_json,
        })
        .collect::<Box<[_]>>();
    let pair = model::Pair {
        lessons: [a.lessons[0].0.claim()?, a.lessons[1].0.claim()?],
        slots: a.slots.get()?,
        pattern: &pattern,
        programs: &programs,
    };
    let first = decode_records(&a.records)?;
    let frozen = match model::freeze(
        pair,
        pair_pin,
        model::Evidence {
            pin: pair_pin,
            closed: a.closed,
            records: &first,
        },
    ) {
        Ok(x) => x,
        Err(e) => {
            refuse(out, e);
            return Ok(());
        }
    };
    out["pair_root"] = json!(a.root);
    if args.len() == 3 {
        out["outcome"] = json!("frozen");
        return Ok(());
    }

    out["stage"] = json!("trial");
    let tp = pin(&args[4])?;
    let b: Trial = decode(
        File::open(&args[3]).map_err(|_| Reject::Io)?,
        &mut out["trial_blake3"],
        Some(tp),
    )?;
    check_identity(&b.profile, &b.checker, out)?;
    if b.pair_blake3.as_ref() != pp {
        out["reason"] = json!("pair_mismatch");
        return Ok(());
    }
    if !b.closed {
        out["reason"] = json!("open_trial");
        return Ok(());
    }
    let trial_pin = hash(&b.root)?;
    let trial = model::Trial {
        target: b.target.0.claim()?,
        control: b.control.0.claim()?,
    };
    let second = decode_records(&b.records)?;
    let ready = match model::verify(
        &frozen,
        trial,
        trial_pin,
        model::Evidence {
            pin: trial_pin,
            closed: b.closed,
            records: &second,
        },
    ) {
        Ok(x) => x,
        Err(e) => {
            refuse(out, e);
            return Ok(());
        }
    };
    out["trial_root"] = json!(b.root);
    if args.len() == 5 {
        out["outcome"] = json!("ready");
        return Ok(());
    }

    out["stage"] = json!("observation");
    let op = pin(&args[5])?;
    let c: Observation = decode(io::stdin().lock(), &mut out["observation_blake3"], Some(op))?;
    check_identity(&c.profile, &c.checker, out)?;
    if c.pair_blake3.as_ref() != pp {
        out["reason"] = json!("pair_mismatch");
        return Ok(());
    }
    if c.trial_blake3.as_ref() != tp {
        out["reason"] = json!("trial_mismatch");
        return Ok(());
    }
    if !c.closed {
        out["reason"] = json!("open_observation");
        return Ok(());
    }
    if c.owner != b.control.0.owner {
        out["reason"] = json!("owner_mismatch");
        return Ok(());
    }
    match ready.observe(&c.owner, &c.response) {
        Err(e) => refuse(out, e),
        Ok(ok) => {
            out["outcome"] = json!("confirmed");
            out["target"] = json!({"word":ok.word,"source":span(ok.source)});
        }
    }
    Ok(())
}

fn main() -> ExitCode {
    let args = env::args_os().skip(1).take(7).collect::<Box<[_]>>();
    let mut reply = identity();
    let rc = match args.as_ref() {
        [flag] if flag == "--identity" => 0,
        [flag, ..]
            if (flag == "--freeze" && args.len() == 3)
                || (flag == "--prepare" && args.len() == 5)
                || (flag == "--observe" && args.len() == 6) =>
        {
            reply["outcome"] = json!("unknown");
            reply["payment"] = json!("not_checked");
            reply["delivery"] = json!("not_checked");
            if let Err(e) = run(&args, &mut reply) {
                reply["reason"] = json!(e);
            }
            u8::from(reply["outcome"] == "unknown")
        }
        _ => {
            eprintln!(
                "usage: paid-renaming --identity | --freeze P PPIN | --prepare P PPIN T TPIN | --observe P PPIN T TPIN OPIN < O"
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
