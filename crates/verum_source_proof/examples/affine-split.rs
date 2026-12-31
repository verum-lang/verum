//! Inspect or replay every component of one conditional affine Int plan.
//! Read the source on stdin. P pins independently reviewed int_plan NAME
//! stdout including LF. S is all or a compact JSON array of signed input
//! values in declaration order (Bool false/true encoded as 0/1).
//!
//! affine-split --statement-all NAME P S
//! affine-split --request LABEL NAME P S SLOT PART
//! affine-split --replay-all NAME P S FILE
//!
//! The statement fixes LABEL for each query before any packet is read.
//! Requests are compact JSON without LF. FILE contains canonical signed
//! difference packets, one per line including LF. Give Domain, Then, Else
//! in each selector's declared order, or just each Domain when excluded.
//! Inactive requires an UNSAT certificate for the arm with its antecedent.
//! SAT there cannot decide the pending residual and gives no verdict.
//! Exit 0 means inspection or no violation in the indicated scope only.
//! Exit 1 means counterexample or excluded domain. Exit 2 gives no result.
//! Pin client, reader and checker separately and limit host resources.
//! Neither raw source execution nor CLI certification is established.
use serde_json::{Value, json};
use std::{
    env,
    fs::File,
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_common::{List, Text};
use verum_proof::{
    admission::{MAX_BYTES, MAX_NODES},
    difference_branch as branch, difference_branch_load as wire,
};
use verum_source_proof::{
    guard_intent::plan::{
        Plan,
        difference::{
            ARITHMETIC, ReplayError,
            affine::{
                Failure,
                conditional::{Outcome, Query, Scope, Split, Submission},
            },
            symbolic::{Arm, Selector},
        },
        file::{FilePlan, Scope::Only},
    },
    sha256,
};

#[path = "symbolic_int/diagnostics.rs"]
#[allow(dead_code)]
mod diagnostics;
use diagnostics::{Diagnostic, invalid, projection, unsupported};
type Result<T> = std::result::Result<T, Diagnostic>;

fn error(e: Failure) -> Diagnostic {
    match e {
        Failure::Source(cause) => projection(cause),
        Failure::Unsupported => unsupported("unsupported_projection"),
        Failure::NotDifference => unsupported("not_difference"),
        Failure::ArithmeticRange => invalid("arithmetic_range"),
        Failure::ResourceExhausted => invalid("resource_exhausted"),
        Failure::TraceMismatch => invalid("binding_mismatch"),
        Failure::Missing => invalid("missing_input"),
        Failure::Trailing => invalid("trailing_packet"),
        Failure::Packet(e) => diagnostics::replay(ReplayError::Packet(e)),
    }
}

fn label(q: Query) -> Result<&'static str> {
    use Query::*;
    Ok(match q {
        Domain => "Domain",
        Violation(Arm::Then) => "ViolationThen",
        Violation(Arm::Else) => "ViolationElse",
        Inactive(Arm::Then) => "InactiveThen",
        Inactive(Arm::Else) => "InactiveElse",
        _ => return Err(invalid("invalid_arm")),
    })
}

fn bounded(input: impl Read) -> Result<List<u8>> {
    let mut bytes = List::new();
    io::copy(&mut input.take(MAX_BYTES as u64 + 1), &mut bytes)?;
    if bytes.len() > MAX_BYTES {
        return Err(invalid("byte_limit"));
    }
    Ok(bytes)
}

fn replay(s: &Split<'_>, plan: &Plan, bytes: &[u8]) -> Result<(Outcome, usize)> {
    if bytes.len() > MAX_BYTES {
        return Err(invalid("byte_limit"));
    }
    let n = s.obligations().len();
    let raw = bytes
        .strip_suffix(b"\n")
        .ok_or_else(|| invalid("truncated_packet"))?;
    let mut lines = List::new();
    for item in raw.split(|&c| c == b'\n') {
        if item.is_empty() || item.contains(&b'\r') || lines.len() >= 3 * n {
            return Err(invalid("invalid_packet_sequence"));
        }
        lines.push(item);
    }
    let width = match lines.len() {
        m if m == n => 1,
        m if m == 3 * n => 3,
        _ => return Err(invalid("incomplete_inventory")),
    };
    let submissions: List<_> = s
        .obligations()
        .zip(lines.as_slice().chunks_exact(width))
        .map(|((selector, _), records)| Submission {
            selector,
            domain: records[0],
            arms: &records[1..],
        })
        .collect();
    let outcome = s.replay(submissions.as_slice()).map_err(|cause| {
        let diagnostic = match (cause.error, cause.query) {
            (Failure::Missing, Some(Query::Inactive(_) | Query::Violation(_))) => {
                invalid("missing_arm")
            }
            (Failure::NotDifference, Some(Query::Inactive(_))) => {
                unsupported("active_non_difference")
            }
            (other, _) => error(other),
        };
        match s.obligations().nth(cause.ordinal) {
            Some((selector, _)) => diagnostic.at_selection(plan, selector.slot, selector.component),
            None => diagnostic,
        }
    })?;
    Ok((outcome, width))
}

fn receipt(outcome: Outcome) -> (u8, Value) {
    use Outcome::*;
    match outcome {
        NoViolationInDomain => (0, json!("NoViolationInDomain")),
        NoViolationAtPoint => (0, json!("NoViolationAtPoint")),
        EmptyDomain => (1, json!("EmptyDomain")),
        OutsideDomain => (1, json!("OutsideDomain")),
        Counterexample {
            slot,
            component,
            arm,
            point_result,
        } => (
            1,
            json!({"Counterexample":{
                "slot":slot,"component":component,"arm":arm,"point_result":point_result.map(|n|n.to_string())
            }}),
        ),
    }
}

fn run(
    args: &[&str],
    source: &str,
    load: impl FnOnce(&str) -> Result<List<u8>>,
) -> Result<(u8, List<u8>)> {
    let (name, pin, scope) = match args {
        ["--statement-all", n, p, s]
        | ["--replay-all", n, p, s, _]
        | ["--request", _, n, p, s, _, _] => (*n, *p, *s),
        _ => return Err(invalid("invalid_arguments")),
    };
    let file = FilePlan::prepare(source, Only(&[name])).map_err(projection)?;
    let selected = file
        .selections()
        .next()
        .ok_or_else(|| invalid("missing_declaration"))?;
    let plan = selected.plan();
    let mut encoded = serde_json::to_vec(plan)?;
    encoded.push(b'\n');
    if sha256(&encoded) != pin {
        return Err(invalid("plan_mismatch"));
    }
    let values: Box<[i64]>;
    let scope = if scope == "all" {
        Scope::All
    } else {
        if scope.len() > MAX_BYTES || scope.bytes().filter(|&b| b == b',').count() >= MAX_NODES {
            return Err(invalid("resource_exhausted"));
        }
        values = serde_json::from_str(scope).map_err(|_| invalid("invalid_point"))?;
        if serde_json::to_string(&values)? != scope || values.len() != plan.context.parameters.len()
        {
            return Err(invalid("invalid_point"));
        }
        Scope::Point(&values)
    };
    let bound = Split::from_selection(selected, scope).map_err(error)?;
    let mut selectors = List::new();
    let mut remaining = MAX_BYTES;
    let mut wanted = None;
    for (ordinal, (selector, queries)) in bound.obligations().enumerate() {
        let Selector {
            slot,
            component,
            id,
        } = selector;
        let clause = &plan.ensures[slot];
        let mut requests = List::new();
        for q in queries {
            let at = |e: Diagnostic| e.at_selection(plan, slot, component);
            let bytes = bound
                .with_request(ordinal, q, |req| serde_json::to_vec(&req))
                .map_err(|e| at(error(e)))??;
            remaining = remaining
                .checked_sub(bytes.len())
                .ok_or_else(|| at(invalid("request_limit")))?;
            let name = label(q)?;
            requests.push(json!({"label":name,"query":q,"sha256":sha256(&bytes)}));
            if let ["--request", kind, _, _, _, s, c] = args {
                if *kind == name && *s == slot.to_string() && *c == component.to_string() {
                    wanted = Some(bytes);
                }
            }
        }
        selectors.push(json!({
            "ordinal":ordinal,"slot":slot,"component":component,"id":id,
            "ensures_id":clause.id,"ensures_span":clause.span,
            "component_span":clause.conjuncts[component].formula.span,"requests":requests
        }));
    }
    if args[0] == "--request" {
        return Ok((0, wanted.ok_or_else(|| invalid("unknown_request"))?.into()));
    }
    let mut report = json!({
        "claim":"all_conditional_affine_int_components","scope":scope,
        "profile":branch::PROFILE,"arithmetic":ARITHMETIC,
        "checker":branch::checker_identity().to_hex().as_str(),
        "reader":wire::reader_identity().to_hex().as_str(),
        "int_plan_sha256":pin,"elaborator":plan.context.elaborator,
        "source":plan.context.owner,"input_domain":plan.input_domain,"selectors":selectors
    });
    let mut status = 0;
    if let ["--replay-all", _, _, _, path] = args {
        let bytes = load(path)?;
        let (outcome, width) = replay(&bound, plan, bytes.as_slice())?;
        let (code, body) = receipt(outcome);
        status = code;
        report["outcome"] = body;
        report["packets_per_component"] = json!(width);
        report["evidence_sha256"] = json!(sha256(bytes.as_slice()));
    }
    let mut bytes = serde_json::to_vec(&report)?;
    bytes.push(b'\n');
    if bytes.len() > MAX_BYTES {
        return Err(invalid("report_limit"));
    }
    Ok((status, bytes.into()))
}

fn command() -> Result<ExitCode> {
    let mut args = List::<Text>::new();
    for arg in env::args_os().skip(1) {
        if args.len() >= 7 {
            return Err(invalid("too_many_arguments"));
        }
        args.push(
            arg.to_str()
                .ok_or_else(|| invalid("non_utf8_argument"))?
                .into(),
        );
    }
    let args: List<_> = args.iter().map(Text::as_str).collect();
    let bytes = bounded(io::stdin().lock())?;
    let source = std::str::from_utf8(bytes.as_slice()).map_err(|_| invalid("non_utf8_source"))?;
    let (code, data) = run(args.as_slice(), source, |path| bounded(File::open(path)?))?;
    let mut out = io::stdout().lock();
    out.write_all(data.as_slice())?;
    out.flush()?;
    Ok(ExitCode::from(code))
}

fn main() -> ExitCode {
    command().unwrap_or_else(|e| {
        eprintln!("{}", e.response());
        ExitCode::from(2)
    })
}

#[cfg(test)]
#[path = "../tests/affine_split/cases.rs"]
mod tests;
