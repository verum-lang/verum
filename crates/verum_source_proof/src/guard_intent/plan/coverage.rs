//! Whole-source coverage review. Only the receiver's source, ordered
//! projections and external plan pin select the jobs. Input records are the
//! original evidence streams, never JSON verdicts. An Int stream covers
//! one whole declaration. A guard stream covers one closed symbolic type.
//! Report transport, completed replay, and positive non-vacuous Int results
//! separately. A guard does not establish reachability or Int semantics.
use super::{
    Error, List, Plan, Serialize, Text,
    difference::{
        affine::{
            self, BoundComponent, Definition,
            conditional::{self, Split},
        },
        symbolic::{self, Arm, Complete, Selector},
    },
    file::{FilePlan, Scope},
    sha256,
};
use sha2::{Digest, Sha256};
use verum_common::Maybe;
use verum_proof::{
    admission::{self, MAX_BYTES, MAX_NODES},
    difference_branch as branch, difference_branch_load as wire,
};
pub mod entailment;
mod native;
pub mod violation;
pub use native::Worker;

const TOTAL: usize = 16 * MAX_BYTES;
const MAX_GUARDS: usize = 16;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum Client {
    Symbolic,
    Affine,
    ConditionalAll,
    Guard,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub enum Failure {
    Source,
    FilePin,
    DeclarationOrder,
    Projection,
    Limit,
    Encoding,
    Count,
    Target(usize),
    Packet,
    Unsupported,
    ArithmeticRange,
    WorkerPin,
    WorkerReceipt,
}
type Result<T> = std::result::Result<T, Failure>;

#[derive(Serialize)]
pub struct Target<'a> {
    pub declaration: &'a str,
    pub client: Client,
    pub plan_sha256: Text,
    pub domain_id: &'a str,
    pub selectors: List<Selector<'a>>,
    /// SHA-256 of the canonical guard target, or the complete Int query list
    /// under the reviewed plan, checker and reader (always the whole domain).
    pub target_sha256: Text,
}

pub struct Submission<'a> {
    pub target_sha256: &'a str,
    /// None explicitly records a missing run. It cannot omit the target.
    pub evidence: Maybe<&'a [u8]>,
}

#[derive(Debug, Serialize)]
pub enum Status {
    Missing,
    NoWorker,
    Refused(Failure),
    NoViolationInDomain,
    EmptyDomain,
    Counterexample {
        slot: usize,
        component: usize,
        arm: Arm,
    },
    Native {
        worker_sha256: Text,
        judgment_sha256: Text,
        report: admission::Report,
    },
}

#[derive(Serialize)]
pub struct Record<'a> {
    pub target: &'a Target<'a>,
    pub evidence_sha256: Maybe<Text>,
    pub status: Status,
}

#[derive(Serialize)]
pub struct Audit<'a> {
    pub file_plan_sha256: &'a str,
    pub expected_components: usize,
    pub offered_streams: usize,
    /// Only complete integer replays with Domain SAT and every denial UNSAT.
    pub int_clear: usize,
    pub int_components_replayed: usize,
    pub int_excluded: usize,
    pub int_refuted_streams: usize,
    /// Closed symbolic types accepted by the independently pinned child.
    pub guard_accepted: usize,
    pub records: List<Record<'a>>,
}

pub struct Approved {
    file: FilePlan,
    pin: Text,
}
pub struct Review<'a> {
    pin: &'a str,
    jobs: List<(Target<'a>, Job<'a>)>,
}
enum Job<'a> {
    Symbolic(Complete<'a>),
    Affine(List<BoundComponent<'a>>),
    Conditional(Split<'a>),
    Guard(native::Bound<'a>),
}

// Cap canonical serialization during the write. Most targets need only
// their digest, so never allocate an expanded file or request buffer.
struct Sink {
    hash: Sha256,
    remaining: usize,
}
impl std::io::Write for Sink {
    fn write(&mut self, b: &[u8]) -> std::io::Result<usize> {
        self.remaining = self
            .remaining
            .checked_sub(b.len())
            .ok_or(std::io::ErrorKind::WriteZero)?;
        self.hash.update(b);
        Ok(b.len())
    }
    fn flush(&mut self) -> std::io::Result<()> {
        Ok(())
    }
}

fn digest(v: &impl Serialize, left: &mut usize, lf: bool) -> Result<Text> {
    use std::io::Write;
    let available = (*left).min(MAX_BYTES);
    let mut sink = Sink {
        hash: Sha256::new(),
        remaining: available,
    };
    serde_json::to_writer(&mut sink, v).map_err(|e| {
        if e.is_io() {
            Failure::Limit
        } else {
            Failure::Encoding
        }
    })?;
    if lf {
        sink.write_all(b"\n").map_err(|_| Failure::Limit)?;
    }
    charge(left, available - sink.remaining)?;
    Ok(hex::encode(sink.hash.finalize()).into())
}
fn charge(left: &mut usize, n: usize) -> Result<()> {
    *left = left.checked_sub(n).ok_or(Failure::Limit)?;
    Ok(())
}

fn source_error(e: Error) -> Failure {
    match e {
        Error::Limit => Failure::Limit,
        Error::Unsupported => Failure::Unsupported,
        _ => Failure::Source,
    }
}

fn affine_error(e: affine::Failure) -> Failure {
    match e {
        affine::Failure::Source(e) => source_error(e),
        affine::Failure::NotDifference | affine::Failure::Unsupported => Failure::Unsupported,
        affine::Failure::ResourceExhausted => Failure::Limit,
        affine::Failure::ArithmeticRange => Failure::ArithmeticRange,
        affine::Failure::Packet(wire::Error::ResourceExhausted) => Failure::Limit,
        _ => Failure::Packet,
    }
}

impl Approved {
    /// Never accept Scope::Only, even if all its selected names match.
    pub fn whole(source: &str, pin: &str) -> Result<Self> {
        let file = FilePlan::prepare(source, Scope::WholeFile).map_err(source_error)?;
        let mut budget = MAX_BYTES;
        if digest(&file, &mut budget, true)?.as_str() != pin {
            return Err(Failure::FilePin);
        }
        Ok(Self {
            file,
            pin: pin.into(),
        })
    }

    pub fn prepare(&self, expected: &[(&str, Client)]) -> Result<Review<'_>> {
        if expected.len() != self.file.plans().len() || expected.is_empty() {
            return Err(Failure::Count);
        }
        let mut jobs = List::new();
        let mut left = TOTAL;
        let mut workers = MAX_GUARDS;
        for (s, &(name, client)) in self.file.selections().zip(expected) {
            let plan = s.plan();
            if plan.context.owner.declaration != name {
                return Err(Failure::DeclarationOrder);
            }
            let plan_pin = if client == Client::Guard {
                digest(&s.single(), &mut left, true)?
            } else {
                digest(plan, &mut left, true)?
            };
            let mut selectors = List::new();
            for slot in &plan.ensures {
                for item in &slot.conjuncts {
                    let key = Selector {
                        slot: slot.index,
                        component: item.index,
                        id: item.id.as_str(),
                    };
                    if client == Client::Guard {
                        charge(&mut workers, 1)?;
                        let (bound, pin) = native::bind(s, key, plan_pin.as_str(), &mut left)?;
                        jobs.push((
                            target(plan, client, plan_pin.clone(), List::from_single(key), pin),
                            Job::Guard(bound),
                        ));
                    } else {
                        selectors.push(key);
                    }
                }
            }
            if client == Client::Guard {
                continue;
            }
            let job = match client {
                Client::Symbolic => {
                    Job::Symbolic(Complete::from_selection(s).map_err(source_error)?)
                }
                Client::Affine => Job::Affine(
                    Definition::from_selection(s)
                        .map_err(affine_error)?
                        .complete()
                        .map_err(|e| affine_error(e.cause))?,
                ),
                Client::ConditionalAll => Job::Conditional(
                    Split::from_selection(s, conditional::Scope::All).map_err(affine_error)?,
                ),
                Client::Guard => return Err(Failure::Projection),
            };
            let pin = job.identity(client, &plan_pin, selectors.as_slice(), &mut left)?;
            jobs.push((target(plan, client, plan_pin, selectors, pin), job));
        }
        if jobs.is_empty() || jobs.len() > MAX_NODES {
            return Err(Failure::Count);
        }
        Ok(Review {
            pin: self.pin.as_str(),
            jobs,
        })
    }
}

fn target<'a>(
    plan: &'a Plan,
    client: Client,
    plan_sha256: Text,
    selectors: List<Selector<'a>>,
    target_sha256: Text,
) -> Target<'a> {
    Target {
        declaration: &plan.context.owner.declaration,
        client,
        plan_sha256,
        domain_id: plan.input_domain.id.as_str(),
        selectors,
        target_sha256,
    }
}

impl Job<'_> {
    fn identity(
        &self,
        client: Client,
        pin: &Text,
        selectors: &[Selector<'_>],
        left: &mut usize,
    ) -> Result<Text> {
        if selectors.is_empty() {
            return Err(Failure::Projection);
        }
        let mut hashes = List::<Text>::new();
        let record = |r: verum_proof::difference_branch::Request<'_>,
                      left: &mut usize,
                      hashes: &mut List<Text>|
         -> Result<()> {
            hashes.push(digest(&r, left, false)?);
            Ok(())
        };
        match self {
            Self::Symbolic(s) => {
                if !s.selectors().eq(selectors.iter().copied()) {
                    return Err(Failure::Projection);
                }
                for &selector in selectors {
                    for q in std::iter::once(symbolic::Query::Domain)
                        .chain(s.arms().iter().copied().map(symbolic::Query::Violation))
                    {
                        s.with_request(selector, q, |r| record(r, left, &mut hashes))
                            .map_err(source_error)??;
                    }
                }
            }
            Self::Affine(s) => {
                if !s.iter().map(|t| t.selector).eq(selectors.iter().copied()) {
                    return Err(Failure::Projection);
                }
                for t in s {
                    charge(left, t.check.trace().len())?;
                    hashes.push(sha256(t.check.trace()).into());
                    for q in [affine::Query::Domain, affine::Query::Violation] {
                        t.check
                            .with_request(q, |r| record(r, left, &mut hashes))
                            .map_err(affine_error)??;
                    }
                }
            }
            Self::Conditional(s) => {
                if !s
                    .obligations()
                    .map(|(k, _)| k)
                    .eq(selectors.iter().copied())
                {
                    return Err(Failure::Projection);
                }
                for (i, (_, queries)) in s.obligations().enumerate() {
                    for q in queries {
                        s.with_request(i, q, |r| record(r, left, &mut hashes))
                            .map_err(affine_error)??;
                    }
                }
            }
            Self::Guard(_) => return Err(Failure::Projection),
        }
        digest(
            &(
                "verum-reviewed-int-inventory/1",
                client,
                pin,
                branch::PROFILE,
                branch::checker_identity().to_hex().as_str(),
                wire::reader_identity().to_hex().as_str(),
                selectors,
                hashes,
            ),
            left,
            true,
        )
    }

    fn check(&self, input: &[u8], worker: Maybe<Worker<'_>>) -> Result<Status> {
        match self {
            Self::Guard(item) => item.replay(input, worker),
            Self::Symbolic(s) => {
                let width = 1 + s.arms().len();
                let (lines, step) = groups(input, s.selectors().len(), 1, width)?;
                let sent: List<_> = s
                    .selectors()
                    .zip(lines.as_slice().chunks_exact(step))
                    .map(|(selector, g)| symbolic::Submission {
                        selector,
                        domain: g[0],
                        violations: &g[1..],
                    })
                    .collect();
                let checked = s.replay(sent.as_slice()).map_err(|e| match e {
                    symbolic::CompleteError::Component {
                        error:
                            super::difference::ReplayError::Packet(wire::Error::ResourceExhausted),
                        ..
                    } => Failure::Limit,
                    _ => Failure::Packet,
                })?;
                Ok(match checked {
                    symbolic::CompleteOutcome::EmptyDomain => Status::EmptyDomain,
                    symbolic::CompleteOutcome::NoViolationInDomain => Status::NoViolationInDomain,
                    symbolic::CompleteOutcome::Counterexample {
                        slot,
                        component,
                        arm,
                    } => Status::Counterexample {
                        slot,
                        component,
                        arm,
                    },
                })
            }
            Self::Conditional(s) => {
                let (lines, step) = groups(input, s.obligations().len(), 1, 3)?;
                let sent: List<_> = s
                    .obligations()
                    .zip(lines.as_slice().chunks_exact(step))
                    .map(|((selector, _), g)| conditional::Submission {
                        selector,
                        domain: g[0],
                        arms: &g[1..],
                    })
                    .collect();
                Ok(
                    match s
                        .replay(sent.as_slice())
                        .map_err(|e| affine_error(e.error))?
                    {
                        conditional::Outcome::EmptyDomain => Status::EmptyDomain,
                        conditional::Outcome::NoViolationInDomain => Status::NoViolationInDomain,
                        conditional::Outcome::Counterexample {
                            slot,
                            component,
                            arm,
                            point_result: None,
                        } => Status::Counterexample {
                            slot,
                            component,
                            arm,
                        },
                        _ => return Err(Failure::Projection),
                    },
                )
            }
            Self::Affine(s) => {
                let (lines, step) = groups(input, s.len(), 2, 3)?;
                let mut result = Status::NoViolationInDomain;
                for (target, g) in s.iter().zip(lines.as_slice().chunks_exact(step)) {
                    match target
                        .check
                        .replay(g[0], g[1], g.get(2).copied())
                        .map_err(affine_error)?
                    {
                        symbolic::Outcome::EmptyDomain => result = Status::EmptyDomain,
                        symbolic::Outcome::Counterexample(arm)
                            if matches!(result, Status::NoViolationInDomain) =>
                        {
                            let Selector {
                                slot, component, ..
                            } = target.selector;
                            result = Status::Counterexample {
                                slot,
                                component,
                                arm,
                            };
                        }
                        _ => {}
                    }
                }
                Ok(result)
            }
        }
    }
}

fn groups(input: &[u8], n: usize, excluded: usize, full: usize) -> Result<(List<&[u8]>, usize)> {
    if input.len() > MAX_BYTES {
        return Err(Failure::Limit);
    }
    let raw = input.strip_suffix(b"\n").ok_or(Failure::Packet)?;
    let mut rows = List::new();
    for row in raw.split(|&c| c == b'\n') {
        if row.is_empty() || row.contains(&b'\r') || rows.len() >= n * full {
            return Err(Failure::Packet);
        }
        rows.push(row);
    }
    let step = match rows.len() {
        k if k == excluded * n => excluded,
        k if k == full * n => full,
        _ => return Err(Failure::Packet),
    };
    Ok((rows, step))
}

impl<'a> Review<'a> {
    pub fn targets(&self) -> impl ExactSizeIterator<Item = &Target<'a>> {
        self.jobs.iter().map(|(target, _)| target)
    }
    /// Canonical first line for this guard-replay target. The next line
    /// must independently check against the receiver's exact closed type.
    pub fn guard_header(&self, unit: usize) -> Maybe<&[u8]> {
        match self.jobs.get(unit)? {
            (_, Job::Guard(bound)) => Some(bound.header.as_slice()),
            _ => None,
        }
    }
    /// Verify the complete address sequence before the first worker. A
    /// malformed stream remains Refused even if an earlier component passed.
    /// An absent run is explicit and is never silently removed from coverage.
    pub fn replay(
        &self,
        submitted: &[Submission<'_>],
        worker: Maybe<Worker<'_>>,
    ) -> Result<Audit<'_>> {
        if submitted.len() != self.jobs.len() {
            return Err(Failure::Count);
        }
        let mut left = TOTAL;
        for (i, (expected, item)) in self.targets().zip(submitted).enumerate() {
            if item.target_sha256 != expected.target_sha256.as_str() {
                return Err(Failure::Target(i));
            }
            if let Some(stream) = item.evidence {
                charge(&mut left, stream.len())?;
            }
        }
        let mut audit = Audit {
            file_plan_sha256: self.pin,
            expected_components: 0,
            offered_streams: 0,
            int_clear: 0,
            int_components_replayed: 0,
            int_excluded: 0,
            int_refuted_streams: 0,
            guard_accepted: 0,
            records: List::new(),
        };
        for ((target, job), item) in self.jobs.iter().zip(submitted) {
            let count = target.selectors.len();
            audit.expected_components += count;
            let status = match item.evidence {
                None => Status::Missing,
                Some(raw) => {
                    audit.offered_streams += 1;
                    job.check(raw, worker).unwrap_or_else(Status::Refused)
                }
            };
            if matches!(
                &status,
                Status::NoViolationInDomain | Status::EmptyDomain | Status::Counterexample { .. }
            ) {
                audit.int_components_replayed += count;
            }
            match &status {
                Status::NoViolationInDomain => audit.int_clear += count,
                Status::EmptyDomain => audit.int_excluded += count,
                Status::Counterexample { .. } => audit.int_refuted_streams += 1,
                Status::Native { report, .. }
                    if report.outcome == admission::ReplayOutcome::Accepted =>
                {
                    audit.guard_accepted += 1
                }
                _ => {}
            }
            audit.records.push(Record {
                target,
                evidence_sha256: item.evidence.map(|d| sha256(d).into()),
                status,
            });
        }
        Ok(audit)
    }
}
