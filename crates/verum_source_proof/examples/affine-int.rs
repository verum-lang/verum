//! Replay one direct affine declaration over mathematical Int.
//! Source on stdin. P is the SHA-256 of independently approved int_plan NAME
//! stdout including LF. Review --statement-all before requesting evidence.
//! Pin the executable, source, elaborator, checker and reader independently.
//!
//! affine-int --statement-all NAME P
//! affine-int --request Trace|Domain|Violation NAME P SLOT COMPONENT
//! affine-int --replay-all NAME P FILE
//!
//! Request output is compact JSON without LF. Supply one LF-terminated line
//! per record in FILE. For each selector in order give Trace then the signed
//! difference packets for Domain and Violation. For an empty domain supply
//! just Trace and Domain for EVERY selector. Trace is checked byte-for-byte.
//! Unfixed models contain only source parameters, in declaration order.
//! The result is uniquely determined by the checked direct definition.
//!
//! Exit 0 means inspection or NoViolationInDomain, 1 means EmptyDomain or
//! Counterexample, 2 means no conclusion. Bound host resources separately.
//! No assertion about resolved operators, machine execution or other functions.
use serde_json::{Value, json};
use std::{
    env,
    fs::File,
    io::{self, Read, Write},
    process::ExitCode,
};
use verum_common::{List, Text};
use verum_proof::{
    admission::MAX_BYTES, difference_branch as branch, difference_branch_load as wire,
};
use verum_source_proof::{
    guard_intent::plan::{
        Plan,
        difference::{
            ARITHMETIC, ReplayError,
            affine::{BoundComponent as Target, Definition, Elimination, Failure, Query},
            symbolic::{CompleteOutcome, Outcome, Selector},
        },
        file::{FilePlan, Scope, Selection},
    },
    sha256,
};

#[path = "symbolic_int/diagnostics.rs"]
#[allow(dead_code)] // The symbolic arm selector and its inventory are not needed here.
mod diagnostics;
use diagnostics::{Diagnostic, invalid, projection, unsupported};
type Result<T> = std::result::Result<T, Diagnostic>;

fn failure(error: Failure) -> Diagnostic {
    match error {
        Failure::Source(cause) => projection(cause),
        Failure::Unsupported => unsupported("unsupported_projection"),
        Failure::NotDifference => unsupported("not_difference"),
        Failure::ArithmeticRange => invalid("arithmetic_range"),
        Failure::ResourceExhausted => invalid("resource_exhausted"),
        Failure::TraceMismatch => invalid("trace_mismatch"),
        Failure::Missing => invalid("missing_violation"),
        Failure::Trailing => invalid("trailing_packet"),
        Failure::Packet(cause) => diagnostics::replay(ReplayError::Packet(cause)),
    }
}

fn request(check: &Elimination<'_>, query: Query) -> Result<List<u8>> {
    let bytes = check
        .with_request(query, |req| serde_json::to_vec(&req))
        .map_err(failure)??;
    if bytes.len() > MAX_BYTES {
        return Err(invalid("request_limit"));
    }
    Ok(bytes.into())
}

// Only the receiver constructs targets. Bind even the last sibling before
// opening evidence. The full declaration and its premises are checked once.
fn prepare<'a>(selection: Selection<'a>, pin: &str) -> Result<List<Target<'a>>> {
    let plan = selection.plan();
    let def = Definition::from_selection(selection).map_err(failure)?;
    if def.plan_sha256() != pin {
        return Err(invalid("plan_mismatch"));
    }
    def.complete().map_err(|error| match error.selector {
        Some(s) => failure(error.cause).at_selection(plan, s.slot, s.component),
        None => invalid("incomplete_inventory"),
    })
}

fn statement(plan: &Plan, pin: &str, targets: &[Target<'_>]) -> Result<Value> {
    let mut selectors = List::new();
    for (ordinal, Target { selector, check }) in targets.iter().enumerate() {
        let Selector {
            slot,
            component,
            id,
        } = *selector;
        let clause = &plan.ensures[slot];
        let digest = |query| {
            request(check, query)
                .map(|b| sha256(b.as_slice()))
                .map_err(|e| e.at_selection(plan, slot, component))
        };
        let domain = digest(Query::Domain)?;
        let violation = digest(Query::Violation)?;
        selectors.push(json!({
            "ordinal":ordinal, "slot":slot, "component":component, "id":id,
            "ensures_id":clause.id, "ensures_span":clause.span,
            "component_span":clause.conjuncts[component].formula.span,
            "trace_sha256":sha256(check.trace()),
            "domain_sha256":domain, "violation_sha256":violation
        }));
    }
    Ok(json!({
        "claim":"all_direct_affine_int_components", "profile":branch::PROFILE,
        "checker":branch::checker_identity().to_hex().as_str(),
        "reader":wire::reader_identity().to_hex().as_str(), "arithmetic":ARITHMETIC,
        "int_plan_sha256":pin, "elaborator":plan.context.elaborator,
        "source":plan.context.owner, "input_domain":plan.input_domain,
        "selectors":selectors.as_slice()
    }))
}

fn replay(plan: &Plan, targets: &[Target<'_>], bytes: &[u8]) -> Result<(CompleteOutcome, usize)> {
    if bytes.len() > MAX_BYTES {
        return Err(invalid("byte_limit"));
    }
    let raw = bytes
        .strip_suffix(b"\n")
        .ok_or_else(|| invalid("truncated_packet"))?;
    let mut lines = List::new();
    for line in raw.split(|&b| b == b'\n') {
        if line.is_empty() || line.contains(&b'\r') || lines.len() >= 3 * targets.len() {
            return Err(invalid("invalid_packet_sequence"));
        }
        lines.push(line);
    }
    let stride = match lines.len() {
        n if n == 2 * targets.len() => 2,
        n if n == 3 * targets.len() => 3,
        _ => return Err(invalid("incomplete_inventory")),
    };
    // Stride fixes framing only. Each projection independently requires or
    // forbids Violation on the strength of its own checked Domain certificate.
    let mut outcome = CompleteOutcome::NoViolationInDomain;
    for (target, group) in targets.iter().zip(lines.as_slice().chunks_exact(stride)) {
        let Selector {
            slot, component, ..
        } = target.selector;
        let checked = target
            .check
            .replay(group[0], group[1], group.get(2).copied())
            .map_err(|e| failure(e).at_selection(plan, slot, component))?;
        match checked {
            Outcome::EmptyDomain => outcome = CompleteOutcome::EmptyDomain,
            Outcome::Counterexample(arm) if outcome == CompleteOutcome::NoViolationInDomain => {
                outcome = CompleteOutcome::Counterexample {
                    slot,
                    component,
                    arm,
                };
            }
            _ => {}
        }
    }
    Ok((outcome, stride))
}

fn bounded(input: impl Read) -> Result<List<u8>> {
    let mut bytes = List::new();
    io::copy(&mut input.take(MAX_BYTES as u64 + 1), &mut bytes)?;
    if bytes.len() > MAX_BYTES {
        return Err(invalid("byte_limit"));
    }
    Ok(bytes)
}

fn run(
    args: &[&str],
    source: &str,
    load: impl FnOnce(&str) -> Result<List<u8>>,
) -> Result<(u8, List<u8>)> {
    let (name, pin) = match args {
        ["--statement-all", name, pin]
        | ["--replay-all", name, pin, _]
        | ["--request", _, name, pin, _, _] => (*name, *pin),
        _ => return Err(invalid("invalid_arguments")),
    };
    let file = FilePlan::prepare(source, Scope::Only(&[name])).map_err(projection)?;
    let mut selections = file.selections();
    let selection = selections
        .next()
        .ok_or_else(|| invalid("missing_declaration"))?;
    if selections.next().is_some() {
        return Err(invalid("duplicate"));
    }
    let plan = selection.plan();
    let targets = prepare(selection, pin)?;
    if let ["--request", label, _, _, slot, component] = args {
        let slot = slot.parse::<usize>().map_err(|_| invalid("invalid_slot"))?;
        let component = component
            .parse::<usize>()
            .map_err(|_| invalid("invalid_component"))?;
        let target = targets
            .iter()
            .find(|t| t.selector.slot == slot && t.selector.component == component)
            .ok_or_else(|| invalid("missing_component"))?;
        let bytes = match *label {
            "Trace" => Ok(target.check.trace().to_vec().into()),
            "Domain" => request(&target.check, Query::Domain),
            "Violation" => request(&target.check, Query::Violation),
            _ => Err(invalid("unknown_query")),
        }
        .map_err(|e| e.at_selection(plan, slot, component))?;
        return Ok((0, bytes));
    }
    let mut reply = statement(plan, pin, targets.as_slice())?;
    let mut exit = 0;
    if let ["--replay-all", _, _, path] = args {
        let bytes = load(path)?;
        let (outcome, stride) = replay(plan, targets.as_slice(), bytes.as_slice())?;
        reply["outcome"] = json!(outcome);
        reply["evidence_sha256"] = json!(sha256(bytes.as_slice()));
        reply["records_per_component"] = json!(stride);
        exit = u8::from(outcome != CompleteOutcome::NoViolationInDomain);
    }
    let mut bytes = serde_json::to_vec(&reply)?;
    bytes.push(b'\n');
    if bytes.len() > MAX_BYTES {
        return Err(invalid("report_limit"));
    }
    Ok((exit, bytes.into()))
}

fn command() -> Result<ExitCode> {
    let mut args = List::<Text>::new();
    for arg in env::args_os().skip(1) {
        if args.len() >= 6 {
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
    let (code, output) = run(args.as_slice(), source, |path| bounded(File::open(path)?))?;
    let mut out = io::stdout().lock();
    out.write_all(output.as_slice())?;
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
#[path = "../tests/affine_int/cases.rs"]
mod tests;
