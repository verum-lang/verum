//! Check an independently pinned ASCII lesson pair before the trial, and both before the reply.
//! No search, event selection, source authentication, or payment.
#![forbid(unsafe_code)]

#[allow(dead_code)]
#[path = "credit_wire/mod.rs"]
mod credit_wire;
#[allow(dead_code)]
#[path = "graph_replay/wire.rs"]
mod wire;

mod renaming_wire;

use credit_wire::{Name, Reject, Result, Rows, hash};
use renaming_wire::{
    Lessons, Pattern, Programs, Records, Slots, check_identity, checker, decode, decode_records,
    inputs, pin, refuse, span,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    env,
    fs::File,
    io::{self, Write},
    process::ExitCode,
};
use verum_proof::paid_provenance::renaming as model;
use wire::Object;

fn identity() -> Value {
    let h = checker(
        "Verum ASCII contact renaming checker v2",
        &[include_str!("paid-renaming.rs")],
    );
    json!({"profile":model::PROFILE,"checker":h.to_hex().as_str()})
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
struct Pair {
    profile: Name,
    checker: Name,
    closed: bool,
    root: Name,
    lessons: Lessons,
    slots: Slots,
    pattern: Pattern,
    programs: Programs,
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
    let terms = inputs(&a.lessons, &a.slots, &a.pattern, &a.programs)?;
    let pair = terms.pair();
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
