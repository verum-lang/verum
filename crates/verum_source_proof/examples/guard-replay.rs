//! Bind one ordered Bool component to an independently reviewed native root.
//! Set P to SHA-256 of exact stdout of "int_plan --only NAME < file.vr".
//! Indices S and C are zero-based (ensures, conjunct). All hashes cover LF.
//!
//! guard-replay statement NAME P S C < file.vr > target.json
//! guard-replay emit NAME P S C target.json T < file.vr > evidence.jsonl
//! guard-replay replay NAME P S C target.json T WORKER W evidence.jsonl < file.vr
//! Use replay-exact in place of replay to require every requested OS
//! ceiling, including address space. A missing or stricter ceiling gives
//! unknown (exit 2). The ordinary replay preserves the actual receipt.
//!
//! Before requesting evidence, review target.json and pin its SHA-256 T.
//! Independently pin this example and an immutable verum-proof executable
//! with SHA-256 W. Do not take pins or executable paths from a submission.
//! The caller must isolate untrusted source elaboration and protect paths
//! from replacement. Only the native proof check runs in the bounded child.
//!
//! Evidence is exactly two LF-terminated records: a canonical target binding
//! followed by a native judgment. Proof bytes need not be producer-identical.
//! A proof of the same closed type can be reused under a fresh binding.
//! The checked model has an arbitrary carrier, Nonnegative, Less, and a
//! symmetric Boolean equality. Ge means negated Less. A successful replay
//! checks one symbolic consequence, never Int semantics, source execution,
//! sibling VCs, or a certified CLI run. Only replay can return a native result.
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::{
    env,
    fs::File,
    io::{self, Read, Write},
    path::Path,
    process::ExitCode,
};
use verum_common::{List, Text};
use verum_proof::{
    admission::{self, MAX_BYTES, ReplayOutcome},
    limits::ReplayLimits,
    projection::replay_supervised_at,
    proof_checker::Term,
};
use verum_source_proof::{
    SourceSpan,
    finite::implication::ordered::Obligation,
    guard_intent::plan::file::{FilePlan, Scope},
    sha256,
};

const CLAIM: &str = "one_symbolic_bool_component";
const MODEL: &str = "arbitrary_D_nonnegative_less_symmetric_bool_eq_ge_is_not_less";

#[derive(Debug)]
struct GuardError(&'static str);

impl std::fmt::Display for GuardError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.0)
    }
}
impl std::error::Error for GuardError {}

fn invalid(code: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, GuardError(code))
}

fn projection(error: verum_source_proof::guard_intent::Error) -> io::Error {
    use verum_source_proof::guard_intent::Error::*;
    invalid(match error {
        Parse => "source_parse_error",
        Limit => "resource_exhausted",
        Unsupported => "unsupported_projection",
        UnknownParameter => "unknown_parameter",
        WrongType => "wrong_type",
        Duplicate => "duplicate",
        Missing => "missing_component",
        InvalidSpan => "invalid_span",
        ChangedContext => "changed_context",
        ChangedRoot => "changed_root",
    })
}

fn bounded(reader: impl Read, max: usize) -> io::Result<List<u8>> {
    let mut data = List::new();
    io::copy(&mut reader.take(max as u64 + 1), &mut data)?;
    if data.len() > max {
        return Err(invalid("byte_limit"));
    }
    Ok(data)
}

fn line(value: &impl Serialize) -> io::Result<List<u8>> {
    let mut bytes = List::new();
    serde_json::to_writer(&mut bytes, value)?;
    bytes.push(b'\n');
    if bytes.len() > MAX_BYTES {
        return Err(invalid("byte_limit"));
    }
    Ok(bytes)
}

#[derive(Clone, Copy, Serialize)]
struct Address<'a> {
    source_sha256: &'a str,
    file_plan_sha256: &'a str,
    declaration: &'a str,
    ensures_index: usize,
    ensures_id: &'a str,
    ensures_span: &'a SourceSpan,
    component_index: usize,
    component_id: &'a str,
    component_span: &'a SourceSpan,
}

#[derive(Serialize)]
struct Target<'a> {
    claim: &'static str,
    model: &'static str,
    profile: &'static str,
    limits: ReplayLimits,
    address: Address<'a>,
    file_plan: &'a FilePlan,
    statement: &'a Term,
}

#[derive(Serialize)]
struct Binding<'a> {
    target_sha256: &'a str,
    address: Address<'a>,
}

struct Review<'a> {
    target: List<u8>,
    address: Address<'a>,
    obligation: Obligation<'a>,
}

impl<'a> Review<'a> {
    fn prepare(
        source: &str,
        file: &'a FilePlan,
        pin: &'a str,
        slot: usize,
        part: usize,
    ) -> io::Result<Self> {
        if sha256(line(file)?.as_slice()) != pin {
            return Err(invalid("file_plan_mismatch"));
        }
        let [plan] = file.plans() else {
            return Err(invalid("need_one_declaration"));
        };
        // The receiver holds the full plan. prepare rechecks it against source.
        // Submitted bytes can only be bound after the reviewer fixes the root.
        let obligation = Obligation::prepare(source, plan, plan, slot, part).map_err(projection)?;
        let clause = plan
            .ensures
            .get(slot)
            .ok_or_else(|| invalid("missing_ensures"))?;
        let component = clause
            .conjuncts
            .get(part)
            .ok_or_else(|| invalid("missing_component"))?;
        let address = Address {
            source_sha256: &plan.context.owner.sha256,
            file_plan_sha256: pin,
            declaration: &plan.context.owner.declaration,
            ensures_index: clause.index,
            ensures_id: clause.id.as_str(),
            ensures_span: &clause.span,
            component_index: component.index,
            component_id: component.id.as_str(),
            component_span: &component.formula.span,
        };
        let target = line(&Target {
            claim: CLAIM,
            model: MODEL,
            profile: admission::PROFILE,
            limits: ReplayLimits::default(),
            address,
            file_plan: file,
            statement: obligation.statement(),
        })?;
        Ok(Self {
            target,
            address,
            obligation,
        })
    }

    fn bind(&self, approved: &[u8], pin: &str) -> io::Result<List<u8>> {
        if sha256(approved) != pin || approved != self.target.as_slice() {
            return Err(invalid("target_mismatch"));
        }
        line(&Binding {
            target_sha256: pin,
            address: self.address,
        })
    }
}

fn emit(review: &Review<'_>, mut header: List<u8>) -> io::Result<List<u8>> {
    let candidate = review.obligation.produce().map_err(projection)?;
    header.extend_from_slice(line(&candidate)?.as_slice());
    Ok(header)
}

fn judgment<'a>(header: &[u8], packet: &'a [u8]) -> io::Result<&'a [u8]> {
    let bytes = packet
        .strip_prefix(header)
        .ok_or_else(|| invalid("binding_mismatch"))?;
    let body = bytes
        .strip_suffix(b"\n")
        .ok_or_else(|| invalid("truncated"))?;
    if body.is_empty() || bytes.len() > MAX_BYTES || body.contains(&b'\n') || body.contains(&b'\r')
    {
        return Err(invalid("expected_one_native_judgment"));
    }
    Ok(bytes)
}

fn check_worker(path: &Path, pin: &str) -> io::Result<()> {
    let mut file = File::open(path)?;
    if !file.metadata()?.is_file() {
        return Err(invalid("expected_worker_file"));
    }
    let mut hash = Sha256::new();
    let mut buf = [0u8; 8192];
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        hash.update(&buf[..n]);
    }
    if hex::encode(hash.finalize()) != pin {
        return Err(invalid("worker_mismatch"));
    }
    Ok(())
}

fn run(args: &[&str], source: &str) -> io::Result<(u8, List<u8>)> {
    let [mode, name, plan_pin, slot, part, rest @ ..] = args else {
        return Err(invalid("usage"));
    };
    let file = FilePlan::prepare(source, Scope::Only(&[*name])).map_err(projection)?;
    let review = Review::prepare(
        source,
        &file,
        plan_pin,
        slot.parse().map_err(|_| invalid("invalid_slot"))?,
        part.parse().map_err(|_| invalid("invalid_component"))?,
    )?;
    if *mode == "statement" && rest.is_empty() {
        return Ok((0, review.target));
    }
    let [target, pin, more @ ..] = rest else {
        return Err(invalid("need_approved_target"));
    };
    let approved = bounded(File::open(target)?, MAX_BYTES)?;
    let header = review.bind(approved.as_slice(), pin)?;
    if *mode == "emit" && more.is_empty() {
        return Ok((0, emit(&review, header)?));
    }
    let [worker, worker_pin, evidence] = more else {
        return Err(invalid("need_pinned_worker_and_evidence"));
    };
    if !matches!(*mode, "replay" | "replay-exact") {
        return Err(invalid("unknown_mode"));
    }
    let path = Path::new(worker).canonicalize()?;
    check_worker(&path, worker_pin)?;
    let packet = bounded(File::open(evidence)?, header.len() + MAX_BYTES)?;
    let raw = judgment(header.as_slice(), packet.as_slice())?;
    let policy = ReplayLimits::default();
    if *mode == "replay-exact" {
        // Do not start a child under a known partial policy. This prediction
        // cannot substitute for the independently checked receipt below.
        let predicted = verum_proof::process::effective_limits(policy.process)?;
        let predicted = verum_proof::limits::WorkerReceipt {
            requested: policy,
            installed: Some(predicted),
        };
        if !predicted.has_exact_os_limits(policy) {
            return Err(invalid("exact_os_limits_unavailable"));
        }
    }
    let report = replay_supervised_at(review.obligation.statement(), &path, raw, policy);
    check_worker(&path, worker_pin)?;
    // The supervisor checks the installed ceilings against the host.
    // Preflight refusals can legitimately have no child receipt.
    let accepted = report.outcome == ReplayOutcome::Accepted;
    if report.checker != admission::checker_identity()
        || report.profile != admission::PROFILE
        || !report.is_consistent()
        || report.limits != policy.admission
        || (accepted
            && !report
                .worker
                .is_some_and(|w| w.requested == policy && w.installed.is_some()))
    {
        return Err(invalid("unbound_worker_receipt"));
    }
    if *mode == "replay-exact" && !report.worker.is_some_and(|w| w.has_exact_os_limits(policy)) {
        return Err(invalid("exact_os_limits_unavailable"));
    }
    let binding = Binding {
        target_sha256: pin,
        address: review.address,
    };
    Ok((
        u8::from(!accepted),
        line(&serde_json::json!({
            "claim":CLAIM,"model":MODEL,"binding":binding,
            "worker_sha256":worker_pin,"evidence_sha256":sha256(packet.as_slice()),
            "native_judgment_sha256":sha256(raw),"native":report
        }))?,
    ))
}

fn command() -> io::Result<ExitCode> {
    let mut args = List::<Text>::new();
    for arg in env::args_os().skip(1) {
        if args.len() >= 10 {
            return Err(invalid("too_many_arguments"));
        }
        args.push(
            arg.to_str()
                .ok_or_else(|| invalid("non_utf8_argument"))?
                .into(),
        );
    }
    let args: List<_> = args.iter().map(Text::as_str).collect();
    let source = bounded(io::stdin().lock(), MAX_BYTES)?;
    let source = std::str::from_utf8(source.as_slice()).map_err(|_| invalid("invalid_utf8"))?;
    let (code, output) = run(args.as_slice(), source)?;
    let mut stdout = io::stdout().lock();
    stdout.write_all(output.as_slice())?;
    stdout.flush()?;
    Ok(ExitCode::from(code))
}

fn main() -> ExitCode {
    command().unwrap_or_else(|e| {
        let code = e
            .get_ref()
            .and_then(|cause| cause.downcast_ref::<GuardError>())
            .map_or("io", |cause| cause.0);
        let outcome = if code == "unsupported_projection" {
            "unsupported"
        } else {
            "unknown"
        };
        eprintln!(
            "{}",
            serde_json::json!({"outcome":outcome,"code":code,"error":e.to_string()})
        );
        ExitCode::from(2)
    })
}

#[cfg(test)]
#[path = "../tests/guard_plan/replay_client.rs"]
mod tests;
