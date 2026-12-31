//! One Int component, a complete Int function or a complete Bool guard.
//! No fixed arguments.
//! P is the SHA-256 of exact "int_plan NAME" stdout including its final LF.
//! Select zero-based ensures S and conjunct C before requesting evidence.
//! Read the complete source on stdin in every mode.
//!
//! symbolic-int --statement NAME P S C
//! symbolic-int --request Domain|Direct|Then|Else NAME P S C
//! symbolic-int --replay NAME P S C DOMAIN.packet [ARM.packet ...]
//! symbolic-int --statement-all NAME P
//! symbolic-int --replay-all NAME P PACKETS.jsonl
//!
//! Bool guards use the entire selected inventory. G is the SHA-256 of
//! exact "int_plan --only NAME" stdout including the final LF.
//!
//! symbolic-int --guard --statement-all NAME G
//! symbolic-int --guard --request Domain|Then|Else NAME G S C
//! symbolic-int --guard --replay-all NAME G PACKETS.jsonl
//!
//! Example with a receiver-approved plan pin G:
//! symbolic-int --guard --request Then authorize_write_guard "$G" 0 0 < LeaseLock.vr
//!
//! Then fixes the result bit to 1 under the body, Else to 0 under its
//! complement. Domain constrains every Bool input and result to 0 or 1.
//! Sibling claims never enter the input domain. A nonempty domain does
//! not imply that every postcondition antecedent is reachable.
//!
//! For the complete function supply one packet per line, each ending in LF.
//! In selector order, give Domain then Direct or Then, Else. For an empty
//! domain give just Domain for every selector. The byte limit is shared.
//!
//! Requests are compact JSON with NO LF. Supply difference_branch_load
//! packets in the reviewed order: Domain, then Direct or both Then and Else.
//! Only an empty domain terminates after its domain packet. Reject unknown
//! selectors, missing arms, extra proofs and point packets. Pin this client,
//! the source, plan, checker and reader independently. Apply host resource
//! limits to untrusted source. The caller owns all paths and selections.
//!
//! Exit 0 for an inspection or a full NoViolationInDomain replay; 1 for a
//! checked Counterexample or EmptyDomain. Exit 2 with a diagnostic on stderr
//! gives no conclusion. Neither inspection nor a single verified component
//! certifies source operators, machine arithmetic, any sibling VC or CLI run.
//! On exit 2, code and reason are the same stable token. Address indices
//! are zero-based and null when unknown. Ordinal, slot and component name
//! the expected occurrence. Branch counts disjunctive cases within one
//! packet (not Then/Else), row is the index reported by the checker.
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
        Plan, build_integer,
        difference::{
            ARITHMETIC,
            symbolic::{
                Arm, Complete, CompleteOutcome, Outcome, Query, Selector, Submission, Symbolic,
            },
        },
        file::{FilePlan, Scope},
    },
    sha256,
};

#[path = "symbolic_int/diagnostics.rs"]
mod diagnostics;
use diagnostics::{Diagnostic, invalid, projection};

type Result<T> = std::result::Result<T, Diagnostic>;

fn read(input: impl Read, left: &mut usize) -> Result<List<u8>> {
    let mut bytes = List::new();
    io::copy(&mut input.take(*left as u64 + 1), &mut bytes)?;
    *left = left
        .checked_sub(bytes.len())
        .ok_or_else(|| invalid("byte_limit"))?;
    Ok(bytes)
}

fn query(name: &str) -> Result<Query> {
    Ok(match name {
        "Domain" => Query::Domain,
        "Direct" => Query::Violation(Arm::Direct),
        "Then" => Query::Violation(Arm::Then),
        "Else" => Query::Violation(Arm::Else),
        _ => return Err(invalid("unknown_query")),
    })
}

fn request(bound: &Symbolic<'_>, q: Query) -> Result<List<u8>> {
    bound
        .with_request(q, encode_request)
        .map_err(diagnostics::query)?
}

fn encode_request(req: branch::Request<'_>) -> Result<List<u8>> {
    let bytes = serde_json::to_vec(&req)?;
    if bytes.len() > MAX_BYTES {
        return Err(invalid("request_limit"));
    }
    Ok(bytes.into())
}

fn line(code: u8, value: &Value) -> Result<(u8, List<u8>)> {
    let mut b = serde_json::to_vec(value)?;
    b.push(b'\n');
    if b.len() > MAX_BYTES {
        return Err(invalid("report_limit"));
    }
    Ok((code, b.into()))
}

fn approved(source: &str, name: &str, pin: &str) -> Result<Plan> {
    let plan = build_integer(source, name).map_err(projection)?;
    check_pin(&plan, pin)?;
    Ok(plan)
}

// Both int_plan modes serialize compact JSON followed by exactly one LF.
// Scalar Int and --only guard plans have different shapes and pins.
fn check_pin(plan: &impl serde::Serialize, pin: &str) -> Result<()> {
    let mut bytes = serde_json::to_vec(plan)?;
    bytes.push(b'\n');
    if sha256(&bytes) != pin {
        return Err(invalid("plan_mismatch"));
    }
    Ok(())
}

fn complete(source: &str, name: &str, pin: &str, file: Option<&str>) -> Result<(u8, List<u8>)> {
    let plan = approved(source, name, pin)?;
    let scope = Complete::prepare(source, &plan, &plan).map_err(projection)?;
    complete_report(&plan, &scope, pin, file)
}

fn coordinates(slot: &str, component: &str) -> Result<(usize, usize)> {
    Ok((
        slot.parse().map_err(|_| invalid("invalid_slot"))?,
        component
            .parse()
            .map_err(|_| invalid("invalid_component"))?,
    ))
}

fn guard(args: &[&str], source: &str) -> Result<(u8, List<u8>)> {
    let (name, pin, file, request) = match args {
        ["--statement-all", name, pin] => (*name, *pin, None, None),
        ["--replay-all", name, pin, file] => (*name, *pin, Some(*file), None),
        ["--request", label, name, pin, slot, part] => {
            (*name, *pin, None, Some((*label, *slot, *part)))
        }
        _ => return Err(invalid("unknown_mode")),
    };
    let selected = FilePlan::prepare(source, Scope::Only(&[name])).map_err(projection)?;
    check_pin(&selected, pin)?;
    let selection = selected
        .selections()
        .next()
        .ok_or_else(|| invalid("missing_component"))?;
    // Even a request for a single packet requires support for the full guard.
    let scope = Complete::guard_from_selection(selection).map_err(projection)?;
    let plan = selection.plan();
    if let Some((label, slot, part)) = request {
        let key = coordinates(slot, part)?;
        let selector = scope
            .selectors()
            .find(|s| (s.slot, s.component) == key)
            .ok_or_else(|| invalid("missing_component"))?;
        let bytes = scope
            .with_request(selector, query(label)?, encode_request)
            .map_err(|e| diagnostics::query(e).at_selection(plan, key.0, key.1))??;
        return Ok((0, bytes));
    }
    complete_report(plan, &scope, pin, file)
}

fn complete_report(
    plan: &Plan,
    scope: &Complete<'_>,
    pin: &str,
    file: Option<&str>,
) -> Result<(u8, List<u8>)> {
    use verum_source_proof::guard_intent::Primitive;
    let claim = match plan.context.result_type {
        Primitive::Int => "all_symbolic_int_components",
        Primitive::Bool => "all_symbolic_bool_components",
    };
    let selectors: List<_> = scope.selectors().collect();
    let mut reply = json!({
        "claim":claim,"profile":branch::PROFILE,
        "checker":branch::checker_identity().to_hex().as_str(),
        "reader":wire::reader_identity().to_hex().as_str(),"arithmetic":ARITHMETIC,
        "int_plan_sha256":pin,"elaborator":plan.context.elaborator,
        "source":plan.context.owner,"input_domain":plan.input_domain,
        "selectors":selectors.as_slice(),"arms":scope.arms()
    });
    let Some(file) = file else {
        return line(0, &reply);
    };
    let mut left = MAX_BYTES;
    let bytes = read(File::open(file)?, &mut left)?;
    let (outcome, stride) = replay_inventory(scope, selectors.as_slice(), bytes.as_slice())?;
    reply["outcome"] = json!(outcome);
    reply["evidence_sha256"] = json!(sha256(bytes.as_slice()));
    reply["packets_per_component"] = json!(stride);
    line(
        u8::from(outcome != CompleteOutcome::NoViolationInDomain),
        &reply,
    )
}

fn replay_inventory(
    scope: &Complete<'_>,
    selectors: &[Selector<'_>],
    bytes: &[u8],
) -> Result<(CompleteOutcome, usize)> {
    let raw = bytes
        .strip_suffix(b"\n")
        .ok_or_else(|| invalid("truncated_packet"))?;
    let width = 1 + scope.arms().len();
    let max = selectors
        .len()
        .checked_mul(width)
        .ok_or_else(|| invalid("count_limit"))?;
    let mut packets = List::new();
    for item in raw.split(|&b| b == b'\n') {
        if item.is_empty() || item.contains(&b'\r') || packets.len() >= max {
            return Err(invalid("invalid_packet_sequence"));
        }
        packets.push(item);
    }
    let stride = match packets.len() {
        n if n == selectors.len() => 1,
        n if n == max => width,
        _ => return Err(invalid("incomplete_inventory")),
    };
    let submitted: List<_> = scope
        .selectors()
        .zip(packets.as_slice().chunks_exact(stride))
        .map(|(selector, group)| Submission {
            selector,
            domain: group[0],
            violations: &group[1..],
        })
        .collect();
    let outcome = scope
        .replay(submitted.as_slice())
        .map_err(|e| diagnostics::inventory(e, selectors))?;
    Ok((outcome, stride))
}

fn run(args: &[&str], source: &str) -> Result<(u8, List<u8>)> {
    let (selector, rest) = match args {
        ["--guard", rest @ ..] => return guard(rest, source),
        ["--statement-all", name, pin] => return complete(source, name, pin, None),
        ["--replay-all", name, pin, path] => return complete(source, name, pin, Some(path)),
        ["--request", label, rest @ ..] => (Some(query(label)?), rest),
        ["--statement" | "--replay", rest @ ..] => (None, rest),
        _ => return Err(invalid("unknown_mode")),
    };
    let [name, pin, slot, part, paths @ ..] = rest else {
        return Err(invalid("expected_name_pin_slot_component"));
    };
    let plan = approved(source, name, pin)?;
    let (slot, part) = coordinates(slot, part)?;
    selected(args[0], selector, paths, &plan, pin, (slot, part), source)
        .map_err(|e| e.at_selection(&plan, slot, part))
}

fn selected(
    mode: &str,
    selector: Option<Query>,
    paths: &[&str],
    plan: &Plan,
    pin: &str,
    (slot, part): (usize, usize),
    source: &str,
) -> Result<(u8, List<u8>)> {
    let bound = Symbolic::prepare(source, plan, plan, slot, part).map_err(projection)?;
    if mode != "--replay" && !paths.is_empty() {
        return Err(invalid("unexpected_evidence"));
    }
    if let Some(q) = selector {
        return Ok((0, request(&bound, q)?));
    }
    let clause = plan.ensures.get(slot).ok_or_else(|| invalid("slot"))?;
    let component = clause
        .conjuncts
        .get(part)
        .ok_or_else(|| invalid("component"))?;
    let mut reply = json!({
        "claim":"one_symbolic_int_component","profile":branch::PROFILE,
        "checker":branch::checker_identity().to_hex().as_str(),
        "reader":wire::reader_identity().to_hex().as_str(),"arithmetic":ARITHMETIC,
        "int_plan_sha256":pin,"elaborator":plan.context.elaborator,
        "source":plan.context.owner,"input_domain":plan.input_domain,
        "ensures_index":slot,"ensures_id":clause.id,"ensures_span":clause.span,
        "component_index":part,"component_id":component.id,"component_span":component.formula.span,
        "arms":bound.arms()
    });
    if mode == "--statement" {
        let mut requests = List::new();
        for q in
            std::iter::once(Query::Domain).chain(bound.arms().iter().copied().map(Query::Violation))
        {
            let digest = sha256(request(&bound, q)?.as_slice());
            requests.push(json!({"query":q,"sha256":digest}));
        }
        reply["requests"] = json!(requests);
        return line(0, &reply);
    }
    let [domain, rest @ ..] = paths else {
        return Err(invalid("missing_domain"));
    };
    if rest.len() > bound.arms().len() {
        return Err(invalid("trailing_packet"));
    }
    let mut left = MAX_BYTES;
    let domain = read(File::open(domain)?, &mut left)?;
    let mut proofs = List::new();
    for path in rest {
        proofs.push(read(File::open(path)?, &mut left)?);
    }
    let packets: List<_> = proofs.iter().map(List::as_slice).collect();
    let outcome = bound
        .replay(domain.as_slice(), packets.as_slice())
        .map_err(diagnostics::replay)?;
    let digests: List<_> = packets
        .iter()
        .map(|bytes| Text::from(sha256(bytes)))
        .collect();
    reply["outcome"] = json!(outcome);
    reply["domain_packet_sha256"] = json!(sha256(domain.as_slice()));
    reply["arm_packet_sha256"] = json!(digests);
    line(u8::from(outcome != Outcome::NoViolationInDomain), &reply)
}

fn command() -> Result<ExitCode> {
    let mut args = List::<Text>::new();
    for arg in env::args_os().skip(1) {
        if args.len() >= 8 {
            return Err(invalid("too_many_arguments"));
        }
        args.push(
            arg.to_str()
                .ok_or_else(|| invalid("non_utf8_argument"))?
                .into(),
        );
    }
    let args: List<_> = args.iter().map(Text::as_str).collect();
    let mut left = MAX_BYTES;
    let source = read(io::stdin().lock(), &mut left)?;
    let source = std::str::from_utf8(source.as_slice()).map_err(|_| invalid("non_utf8_source"))?;
    let (code, output) = run(args.as_slice(), source)?;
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
#[path = "../tests/difference_plan/diagnostics.rs"]
mod tests;
