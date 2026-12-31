//! Bind the exact physical support in a separately pinned prior to approved
//! single-contact GST rules. No execution, measurement, or source payment.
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
use verum_proof::{
    paid_domain::{self as domain, Support},
    paid_prior::Prediction,
    paid_provenance::{self as provenance, Failure, Plan, Program},
    paid_readers::Candidate,
    paid_suffix as core,
};
use wire::Object;

fn identity() -> Value {
    let mut h = blake3::Hasher::new_derive_key("Verum contact provenance checker v1");
    h.update(core::checker_identity().as_bytes());
    for text in [
        provenance::PROFILE,
        domain::PROFILE,
        include_str!("paid-provenance.rs"),
        include_str!("../src/paid_provenance.rs"),
        include_str!("credit_wire/mod.rs"),
        include_str!("graph_replay/wire.rs"),
        include_str!("../src/paid_domain.rs"),
        include_str!("../src/paid_prior.rs"),
        include_str!("../src/paid_readers.rs"),
    ] {
        h.update(&(text.len() as u64).to_le_bytes());
        h.update(text.as_bytes());
    }
    json!({"profile":provenance::PROFILE,"checker":h.finalize().to_hex().as_str()})
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Context {
    owner: Name,
    probe: Name,
    pin: Name,
    fact: Name,
    question: Name,
    question_start: usize,
    synthesize: bool,
}
impl Context {
    fn fields(&self) -> core::Context<'_> {
        core::Context {
            owner: &self.owner,
            probe: &self.probe,
            pin: &self.pin,
            fact: &self.fact,
            question: &self.question,
            question_start: self.question_start,
            synthesize: self.synthesize,
        }
    }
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
struct Frame {
    before: Name,
    after: Name,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CopySite {
    address: Object<Span>,
    signal: Name,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Forecast {
    id: Name,
    signal: Name,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Witness {
    id: Name,
    sites: Rows<Object<Span>, 128>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Prior {
    profile: Name,
    checker: Name,
    context: Object<Context>,
    prefix_end: usize,
    expected: Object<Frame>,
    copies: Rows<Object<CopySite>, 128>,
    predictions: Rows<Object<Forecast>, 128>,
    support: Rows<Object<Witness>, 128>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Rules {
    profile: Name,
    checker: Name,
    context: Object<Context>,
    prefix_end: usize,
    expected: Object<Frame>,
    copies: Rows<Object<CopySite>, 128>,
    predictions: Rows<Object<Forecast>, 128>,
    programs: Rows<Object<ProgramRow>, 128>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ProgramRow {
    id: Name,
    cue: Name,
    rule_json: Name,
}

fn object<T: DeserializeOwned>(bytes: &[u8]) -> Result<T> {
    serde_json::from_slice::<Object<T>>(bytes)
        .map(|x| x.0)
        .map_err(|_| Reject::Malformed)
}

fn check_identity(profile: &str, checker: &str, response: &Value) -> Result<()> {
    if response["profile"] != profile {
        return Err(Reject::ProfileMismatch);
    }
    if response["checker"] != checker {
        return Err(Reject::CheckerMismatch);
    }
    Ok(())
}

fn pin(value: &OsStr) -> Result<&str> {
    let s = value.to_str().ok_or(Reject::Malformed)?;
    hash(s)?;
    Ok(s)
}

fn decode<T: DeserializeOwned>(input: impl Read, digest: &mut Value, expected: &str) -> Result<T> {
    let mut actual = None;
    let bytes = frame(input, &mut actual)?;
    *digest = json!(actual);
    if actual.as_deref() != Some(expected) {
        return Err(Reject::ApprovalMismatch);
    }
    object(&bytes)
}

fn refuse(reply: &mut Value, why: Failure) {
    use domain::Failure as F;
    let (reason, position) = match why {
        Failure::Unsupported | Failure::Domain(F::Unsupported) => ("unsupported", None),
        Failure::Limit | Failure::Domain(F::Limit) => ("resource_exhausted", None),
        Failure::Roster | Failure::Domain(F::Roster) => ("invalid_roster", None),
        Failure::Cue(i) => ("cue_mismatch", Some(i)),
        Failure::Uncovered(i) => ("uncovered_contact", Some(i)),
        Failure::Incomplete(i) => ("incomplete_support", Some(i)),
        Failure::Source(i) => ("support_mismatch", Some(i)),
        Failure::Domain(F::Boundary) => ("prefix_end_mismatch", None),
        Failure::Domain(F::Inventory) => ("invalid_inventory", None),
        Failure::Domain(F::Context) => ("invalid_context", None),
        Failure::Domain(F::Support(i)) => ("invalid_support", Some(i)),
        Failure::Domain(F::Frame) => ("frame_mismatch", None),
        Failure::Domain(F::Source(_) | F::NoProjection(_)) => ("unsupported", None),
    };
    reply["reason"] = json!(reason);
    if let Some(i) = position {
        reply["prediction"] = json!(i);
    }
}

fn replay(path: &OsStr, ppin: &OsStr, rpin: &OsStr, reply: &mut Value) -> Result<()> {
    reply["stage"] = json!("prior");
    let ppin = pin(ppin)?;
    let p: Prior = decode(
        File::open(path).map_err(|_| Reject::Io)?,
        &mut reply["prior_blake3"],
        ppin,
    )?;
    check_identity(&p.profile, &p.checker, reply)?;
    reply["stage"] = json!("rules");
    let r: Rules = decode(io::stdin().lock(), &mut reply["rules_blake3"], pin(rpin)?)?;
    check_identity(&r.profile, &r.checker, reply)?;
    reply["stage"] = json!("binding");
    fn copy(Object(c): &Object<CopySite>) -> (core::Span, &str) {
        (c.address.0.range(), c.signal.as_ref())
    }
    fn prediction(Object(w): &Object<Forecast>) -> (&str, &str) {
        (w.id.as_ref(), w.signal.as_ref())
    }
    if p.context.0.fields() != r.context.0.fields()
        || p.prefix_end != r.prefix_end
        || p.expected.0.before != r.expected.0.before
        || p.expected.0.after != r.expected.0.after
        || !p
            .copies
            .get()?
            .iter()
            .map(copy)
            .eq(r.copies.get()?.iter().map(copy))
        || !p.predictions.get()?.iter().map(prediction).eq(r
            .predictions
            .get()?
            .iter()
            .map(prediction))
    {
        reply["reason"] = json!("plan_mismatch");
        return Ok(());
    }
    let copies = p
        .copies
        .get()?
        .iter()
        .map(|Object(c)| Candidate {
            address: c.address.0.range(),
            signal: &c.signal,
        })
        .collect::<Box<[_]>>();
    let predictions = p
        .predictions
        .get()?
        .iter()
        .map(|Object(r)| Prediction {
            id: &r.id,
            signal: &r.signal,
        })
        .collect::<Box<[_]>>();
    let witnesses = p.support.get()?;
    let sets = witnesses
        .iter()
        .map(|Object(w)| {
            Ok(w.sites
                .get()?
                .iter()
                .map(|s| s.0.range())
                .collect::<Box<[_]>>())
        })
        .collect::<Result<Box<[_]>>>()?;
    let support = witnesses
        .iter()
        .zip(sets.iter())
        .map(|(Object(w), sites)| Support { id: &w.id, sites })
        .collect::<Box<[_]>>();
    let programs = r
        .programs
        .get()?
        .iter()
        .map(|Object(r)| Program {
            id: &r.id,
            cue: &r.cue,
            rule_json: &r.rule_json,
        })
        .collect::<Box<[_]>>();
    let plan = Plan {
        context: p.context.0.fields(),
        prefix_end: p.prefix_end,
        expected: core::Frame {
            before: &p.expected.0.before,
            after: &p.expected.0.after,
        },
        copies: &copies,
        predictions: &predictions,
        programs: &programs,
    };
    reply["stage"] = json!("verify");
    if let Err(error) = provenance::verify(plan, &support) {
        refuse(reply, error);
        return Ok(());
    }
    let checked = support
        .iter()
        .enumerate()
        .map(|(i, w)| {
            let sites = w
                .sites
                .iter()
                .map(|s| json!({"start":s.start,"end":s.end}))
                .collect::<Box<[_]>>();
            json!({"id": w.id,"signal": predictions[i].signal,"sites": sites})
        })
        .collect::<Box<[_]>>();
    reply["prefix_end"] = json!(p.prefix_end);
    reply["copies"] = json!(copies.len());
    reply["support"] = json!(checked);
    reply["outcome"] = json!("matched");
    Ok(())
}

fn main() -> ExitCode {
    let args: Box<[_]> = env::args_os().skip(1).collect();
    let mut response = identity();
    let rc = match args.as_ref() {
        [flag] if flag == "--identity" => 0,
        [flag, p, ppin, rpin] if flag == "--replay" => {
            response["outcome"] = json!("unknown");
            response["decision"] = Value::Null;
            response["execution"] = json!("not_checked");
            response["payment"] = json!("not_checked");
            response["projection"] = json!("not_checked");
            if let Err(e) = replay(p, ppin, rpin, &mut response) {
                response["reason"] = json!(e);
            }
            if response["outcome"] == "matched" {
                0
            } else {
                1
            }
        }
        _ => {
            eprintln!("usage: paid-provenance --identity | --replay P PPIN RULES_PIN < RULES");
            return ExitCode::from(2);
        }
    };
    let mut out = io::stdout().lock();
    if serde_json::to_writer(&mut out, &response).is_err()
        || out.write_all(b"\n").is_err()
        || out.flush().is_err()
    {
        return ExitCode::from(2);
    }
    ExitCode::from(rc)
}
