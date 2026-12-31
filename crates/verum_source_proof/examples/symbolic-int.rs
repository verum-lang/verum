//! One source component, unbounded mathematical Int. No fixed arguments.
//! P is the SHA-256 of exact "int_plan NAME" stdout including its final LF.
//! Select zero-based ensures S and conjunct C before requesting evidence.
//! Read the complete source on stdin in every mode.
//!
//! symbolic-int --statement NAME P S C
//! symbolic-int --request Domain|Direct|Then|Else NAME P S C
//! symbolic-int --replay NAME P S C DOMAIN.packet [ARM.packet ...]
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
    guard_intent::{
        Error,
        plan::{
            build_integer,
            difference::{
                ARITHMETIC,
                symbolic::{Arm, Outcome, Query, Symbolic},
            },
        },
    },
    sha256,
};

fn invalid(error: impl std::fmt::Debug) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, format!("{error:?}"))
}
fn projection(e: Error) -> io::Error {
    if e == Error::Unsupported {
        io::Error::new(io::ErrorKind::Unsupported, "unsupported_projection")
    } else {
        invalid(e)
    }
}
fn read(input: impl Read, left: &mut usize) -> io::Result<List<u8>> {
    let mut bytes = List::new();
    io::copy(&mut input.take(*left as u64 + 1), &mut bytes)?;
    *left = left
        .checked_sub(bytes.len())
        .ok_or_else(|| invalid("byte_limit"))?;
    Ok(bytes)
}

fn query(name: &str) -> io::Result<Query> {
    Ok(match name {
        "Domain" => Query::Domain,
        "Direct" => Query::Violation(Arm::Direct),
        "Then" => Query::Violation(Arm::Then),
        "Else" => Query::Violation(Arm::Else),
        _ => return Err(invalid("unknown_query")),
    })
}

fn request(bound: &Symbolic<'_>, q: Query) -> io::Result<List<u8>> {
    let bytes = bound
        .with_request(q, |req| serde_json::to_vec(&req))
        .map_err(projection)??;
    if bytes.len() > MAX_BYTES {
        return Err(invalid("request_limit"));
    }
    Ok(bytes.into())
}

fn line(code: u8, value: &Value) -> io::Result<(u8, List<u8>)> {
    let mut b = serde_json::to_vec(value)?;
    b.push(b'\n');
    if b.len() > MAX_BYTES {
        return Err(invalid("report_limit"));
    }
    Ok((code, b.into()))
}

fn run(args: &[&str], source: &str) -> io::Result<(u8, List<u8>)> {
    let (selector, rest) = match args {
        ["--request", label, rest @ ..] => (Some(query(label)?), rest),
        ["--statement" | "--replay", rest @ ..] => (None, rest),
        _ => return Err(invalid("unknown_mode")),
    };
    let [name, pin, slot, part, paths @ ..] = rest else {
        return Err(invalid("expected_NAME_PIN_SLOT_COMPONENT"));
    };
    let plan = build_integer(source, name).map_err(projection)?;
    let mut bytes = serde_json::to_vec(&plan)?;
    bytes.push(b'\n');
    if sha256(&bytes) != *pin {
        return Err(invalid("plan_mismatch"));
    }
    drop(bytes);
    let slot = slot.parse::<usize>().map_err(invalid)?;
    let part = part.parse::<usize>().map_err(invalid)?;
    let bound = Symbolic::prepare(source, &plan, &plan, slot, part).map_err(projection)?;
    if args[0] != "--replay" && !paths.is_empty() {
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
    if args[0] == "--statement" {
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
        .map_err(invalid)?;
    let digests: List<_> = packets
        .iter()
        .map(|bytes| Text::from(sha256(bytes)))
        .collect();
    reply["outcome"] = json!(outcome);
    reply["domain_packet_sha256"] = json!(sha256(domain.as_slice()));
    reply["arm_packet_sha256"] = json!(digests);
    line(u8::from(outcome != Outcome::NoViolationInDomain), &reply)
}

fn command() -> io::Result<ExitCode> {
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
    let source = std::str::from_utf8(source.as_slice()).map_err(invalid)?;
    let (code, output) = run(args.as_slice(), source)?;
    let mut out = io::stdout().lock();
    out.write_all(output.as_slice())?;
    out.flush()?;
    Ok(ExitCode::from(code))
}

fn main() -> ExitCode {
    command().unwrap_or_else(|e| {
        let outcome = if e.kind() == io::ErrorKind::Unsupported {
            "unsupported"
        } else {
            "unknown"
        };
        eprintln!("{}", json!({"outcome":outcome,"reason":e.to_string()}));
        ExitCode::from(2)
    })
}
