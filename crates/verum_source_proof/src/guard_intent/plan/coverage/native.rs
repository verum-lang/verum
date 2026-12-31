//! Recognize the original guard-replay two-line format. Recompute the
//! target on the receiver side, including the single-name FilePlan and the
//! entire closed type. Never interpret a JSON status as a worker receipt.
use super::{
    Failure, Result, Selector, Serialize, Status, admission, digest, sha256, source_error,
};
use crate::{
    SourceSpan, finite::implication::ordered::Obligation, guard_intent::plan::file::Selection,
};
use sha2::{Digest, Sha256};
use std::{fs::File, io::Read, path::Path};
use verum_common::{List, Maybe, Text};
use verum_proof::{limits::ReplayLimits, projection::replay_supervised_at, proof_checker::Term};

/// The reviewer owns an immutable local executable and its external
/// digest. Use neither paths nor digests supplied by the evidence stream.
#[derive(Clone, Copy)]
pub struct Worker<'a> {
    pub path: &'a Path,
    pub sha256: &'a str,
}

fn check(path: &Path, expected: &str) -> Result<()> {
    if expected.len() != 64 || !expected.bytes().all(|c| c.is_ascii_hexdigit()) {
        return Err(Failure::WorkerPin);
    }
    let mut f = File::open(path).map_err(|_| Failure::WorkerPin)?;
    if !f.metadata().map_err(|_| Failure::WorkerPin)?.is_file() {
        return Err(Failure::WorkerPin);
    }
    let mut hash = Sha256::new();
    let mut buf = [0; 8192];
    loop {
        let n = f.read(&mut buf).map_err(|_| Failure::WorkerPin)?;
        if n == 0 {
            break;
        }
        hash.update(&buf[..n]);
    }
    if hex::encode(hash.finalize()) != expected {
        return Err(Failure::WorkerPin);
    }
    Ok(())
}

#[derive(Serialize, Copy, Clone)]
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
struct Goal<'a, T> {
    claim: &'static str,
    model: &'static str,
    profile: &'static str,
    limits: ReplayLimits,
    address: Address<'a>,
    file_plan: T,
    statement: &'a Term,
}
#[derive(Serialize)]
struct Header<'a> {
    target_sha256: &'a str,
    address: Address<'a>,
}
pub(super) struct Bound<'a> {
    pub(super) header: List<u8>,
    root: Obligation<'a>,
}

pub(super) fn bind<'a>(
    selection: Selection<'a>,
    key: Selector<'a>,
    plan_sha256: &str,
    left: &mut usize,
) -> Result<(Bound<'a>, Text)> {
    let plan = selection.plan();
    let root =
        Obligation::from_selection(selection, key.slot, key.component).map_err(source_error)?;
    let slot = &plan.ensures[key.slot];
    let address = Address {
        source_sha256: &plan.context.owner.sha256,
        file_plan_sha256: plan_sha256,
        declaration: &plan.context.owner.declaration,
        ensures_index: key.slot,
        ensures_id: slot.id.as_str(),
        ensures_span: &slot.span,
        component_index: key.component,
        component_id: key.id,
        component_span: &root.component().formula.span,
    };
    let pin = digest(
        &Goal {
            claim: "one_symbolic_bool_component",
            model: "arbitrary_D_nonnegative_less_symmetric_bool_eq_ge_is_not_less",
            profile: admission::PROFILE,
            limits: ReplayLimits::default(),
            address,
            file_plan: selection.single(),
            statement: root.statement(),
        },
        left,
        true,
    )?;
    let mut header = List::new();
    serde_json::to_writer(
        &mut header,
        &Header {
            target_sha256: pin.as_str(),
            address,
        },
    )
    .map_err(|_| Failure::Encoding)?;
    header.push(b'\n');
    Ok((Bound { header, root }, pin))
}

impl Bound<'_> {
    pub(super) fn replay(&self, bytes: &[u8], worker: Maybe<Worker<'_>>) -> Result<Status> {
        let raw = bytes
            .strip_prefix(self.header.as_slice())
            .ok_or(Failure::Packet)?;
        let body = raw.strip_suffix(b"\n").ok_or(Failure::Packet)?;
        if raw.len() > admission::MAX_BYTES {
            return Err(Failure::Limit);
        }
        if body.is_empty() || body.contains(&b'\n') || body.contains(&b'\r') {
            return Err(Failure::Packet);
        }
        let Some(worker) = worker else {
            return Ok(Status::NoWorker);
        };
        let path = worker.path.canonicalize().map_err(|_| Failure::WorkerPin)?;
        check(&path, worker.sha256)?;
        let policy = ReplayLimits::default();
        let report = replay_supervised_at(self.root.statement(), &path, raw, policy);
        check(&path, worker.sha256)?;
        if report.profile != admission::PROFILE
            || report.checker != admission::checker_identity()
            || report.limits != policy.admission
            || !report.is_consistent()
            || report.worker.is_some_and(|w| w.requested != policy)
            || (report.accepted && !report.worker.is_some_and(|w| w.installed.is_some()))
        {
            return Err(Failure::WorkerReceipt);
        }
        Ok(Status::Native {
            worker_sha256: worker.sha256.into(),
            judgment_sha256: sha256(raw).into(),
            report,
        })
    }
}
