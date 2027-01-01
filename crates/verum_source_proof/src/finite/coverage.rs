//! Checked finite proofs across more than one bounded induction tree.
//!
//! A leaf proves the original contract with a fixed constructor prefix. A
//! branch proves a closed function from the *exact* child judgments to the
//! parent judgment by induction. Applying that function uses closed terms,
//! so no variable substitution or extra axiom is needed between workers.
//! The traversal and source are chosen by the verifier, never by a receipt.
//!
//! The coordinator owns the in-memory frontier. An interrupted worker may
//! retry the same job. A new coordinator starts from the source and must
//! recheck earlier jobs. It cannot import a previous success counter.
//! The ordinary finite worker still enforces its single-proof limits.
//!
//! ```no_run
//! use std::path::Path;
//! use verum_source_proof::{SourceRequest, scoped::Error};
//! use verum_source_proof::finite::coverage::{CheckedCoverage, Coverage};
//!
//! fn check(request: &SourceRequest, verifier: &Path) -> Result<CheckedCoverage, Error> {
//!     // Run source admission in a bounded host and configure the trusted
//!     // verum-proof executable independently of the request.
//!     let mut plan = Coverage::new(request)?;
//!     while let Some(job) = plan.next_job()? {
//!         plan.replay(verifier, &job)?;
//!     }
//!     plan.finish()
//! }
//! ```
mod sharing;
use super::{ImplementationBinding, Result, abstract_over, boolean, collect, input_cases, proof};
use crate::{SourceBinding, SourceRequest, scoped::Error};
use std::path::Path;
use verum_common::{List, Maybe, Text};
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    process,
    proof_checker::{self as kernel, Certificate, Context, Term},
};

// Limit the number of independent checks as well as work in a single check.
// No job can consume the budget of another one.
const MAX_JOBS: usize = 1024;
const TARGET_LEAVES: usize = 256;
const MAX_BRANCHES: usize = 32;

fn exhausted(message: impl Into<Text>) -> Error {
    Error::Inconclusive {
        code: "finite_coverage_limit",
        message: message.into().into(),
    }
}

struct Predicate {
    domains: List<Term>,
    arities: List<usize>,
    body: Term,
}

struct Node {
    obligation: usize,
    prefix: List<usize>,
    branches: usize,
}

impl Predicate {
    fn closed(&self, body: Term) -> Term {
        Term::Let {
            value: Box::new(self.body.clone()),
            body: Box::new(body),
        }
    }

    fn statement(&self, prefix: &[Term]) -> Term {
        self.closed(proof::goal(
            &self.domains.as_slice()[prefix.len()..],
            prefix,
            &boolean(),
            0,
        ))
    }

    fn candidate(&self, node: &Node) -> Certificate {
        let mut prefix: List<_> = node
            .prefix
            .iter()
            .zip(&self.domains)
            .map(|(&index, domain)| proof::value(domain, index))
            .collect();
        let suffix = &self.domains.as_slice()[prefix.len()..];
        let mut claimed_type = self.statement(&prefix);
        let mut term = if node.branches == 0 {
            self.closed(proof::induction(
                suffix,
                &self.arities.as_slice()[prefix.len()..],
                &mut prefix,
                &boolean(),
                0,
            ))
        } else {
            let Term::Pi(domain, motive) = proof::goal(suffix, &prefix, &boolean(), 1) else {
                unreachable!("only nonempty telescopes branch")
            };
            // The scrutinee and predicate let lie inside the child hypotheses.
            // The first constructor corresponds to the outermost hypothesis.
            self.closed(Term::lam(
                suffix[0].clone(),
                Term::Induct {
                    scrutinee: Box::new(Term::var(0)),
                    motive: Box::new(Term::Lam(domain, motive)),
                    cases: (0..node.branches).rev().map(|i| Term::var(i + 2)).collect(),
                },
            ))
        };
        for index in (0..node.branches).rev() {
            prefix.push(proof::value(&suffix[0], index));
            let child = self.statement(&prefix);
            prefix.pop();
            claimed_type = Term::pi(child.clone(), claimed_type);
            term = Term::lam(child, term);
        }
        Certificate {
            term,
            claimed_type,
            metadata: Default::default(),
        }
    }
}

#[derive(Default)]
struct Plan {
    predicates: List<Predicate>,
    nodes: List<Node>,
}

impl Plan {
    fn append(&mut self, domains: &[Term], predicate: Term) -> Result<()> {
        if domains.len() > proof::MAX_PARAMETERS {
            return Err(exhausted("finite coverage exceeds its parameter budget"));
        }
        let arities = domains
            .iter()
            .map(proof::constructors)
            .collect::<Result<List<_>>>()?;
        let count = input_cases(domains)?;
        let mut pending = List::new();
        pending.push((List::new(), count, false));
        while let Some((prefix, remaining, visited)) = pending.pop() {
            let branches = if remaining > TARGET_LEAVES {
                arities[prefix.len()]
            } else {
                0
            };
            if branches > MAX_BRANCHES || self.nodes.len() + pending.len() + 1 > MAX_JOBS {
                return Err(exhausted(format!(
                    "finite coverage requires more than {MAX_JOBS} jobs or {MAX_BRANCHES} premises per join"
                )));
            }
            if branches == 0 || visited {
                self.nodes.push(Node {
                    obligation: self.predicates.len(),
                    prefix,
                    branches,
                });
                continue;
            }
            pending.push((prefix.clone(), remaining, true));
            for index in (0..branches).rev() {
                let mut child = prefix.clone();
                child.push(index);
                pending.push((child, remaining / branches, false));
            }
        }
        let body = abstract_over(domains, predicate);
        let ty = domains
            .iter()
            .rev()
            .fold(boolean(), |ty, domain| Term::pi(domain.clone(), ty));
        kernel::check(&Context::new(), &body, &ty)?;
        let body = sharing::factor(body, ty)?;
        self.predicates.push(Predicate {
            body,
            domains: domains.to_vec().into(),
            arities,
        });
        Ok(())
    }
}

/// Only generated by elaboration. No caller-provided spans, branch counts,
/// evidence hashes or saved success booleans are admissible as a proof.
pub struct Coverage {
    source: SourceBinding,
    implementation: ImplementationBinding,
    plan: Plan,
    cursor: usize,
    conclusions: List<Term>,
    // Source-derived bytes stay private even when an untrusted client holds
    // a copy of the job. A retry cannot change the expected statement.
    pending: Maybe<(Job, Term)>,
}

impl Coverage {
    /// As with ordinary source replay, run source admission inside a bounded
    /// worker. This does not change single-worker budgets or the wire profile.
    pub fn new(request: &SourceRequest) -> Result<Self> {
        if request.profile != super::PROFILE {
            return Err(Error::Unsupported(
                "coverage requires the finite source profile".into(),
            ));
        }
        if request.source.len() > admission::MAX_BYTES {
            return Err(exhausted("finite source exceeds its input budget"));
        }
        let module = verum_fast_parser::FastParser::new()
            .parse_module_str(&request.source, verum_common::span::FileId::new(0))
            .map_err(|_| Error::Rejected("source parse error".into()))?;
        let mut plan = Plan::default();
        let (source, implementation, _) = collect(
            &request.source,
            &module,
            &request.declaration,
            super::Surface::Finite,
            &mut |domains, predicate, _| plan.append(domains, predicate),
        )?;
        Ok(Self {
            source,
            implementation,
            plan,
            cursor: 0,
            conclusions: List::new(),
            pending: None,
        })
    }

    pub fn progress(&self) -> (usize, usize) {
        (self.cursor, self.plan.nodes.len())
    }

    fn prepare(&mut self) -> Result<()> {
        if self.pending.is_some() {
            return Ok(());
        }
        let Some(node) = self.plan.nodes.get(self.cursor) else {
            return Ok(());
        };
        let certificate = self.plan.predicates[node.obligation].candidate(node);
        let statement = certificate.claimed_type.clone();
        let judgment = Judgment {
            profile: admission::PROFILE.into(),
            certificate,
            statement,
        };
        let bytes = serde_json::to_vec(&judgment)
            .map_err(|_| exhausted("cannot encode native judgment"))?;
        if bytes.len() > admission::MAX_BYTES {
            return Err(exhausted(format!(
                "coverage job {} requires {} bytes",
                self.cursor,
                bytes.len()
            )));
        }
        let job = Job {
            source: self.source.clone(),
            ordinal: self.cursor,
            judgment: bytes.into(),
        };
        self.pending = Some((job, judgment.statement));
        Ok(())
    }

    /// A resumable job is a source-bound position and the complete native
    /// judgment. Calling this twice returns the same job until replay succeeds.
    pub fn next_job(&mut self) -> Result<Maybe<Job>> {
        self.prepare()?;
        Ok(self.pending.as_ref().map(|(job, _)| job.clone()))
    }

    /// Replay one job under the standard native worker policy. The executable
    /// is local verifier configuration, never part of the job. A failed check
    /// leaves the frontier untouched, so the same job can be retried.
    pub fn replay(&mut self, verifier: &Path, job: &Job) -> Result<()> {
        self.check_job(job, |bytes| process::replay(verifier, bytes))
    }

    /// Replay inside a resource-limited process. For untrusted artifacts use
    /// a separate native process per job via replay.
    pub fn replay_embedded(&mut self, job: &Job) -> Result<()> {
        self.check_job(job, admission::replay)
    }

    fn check_job(
        &mut self,
        job: &Job,
        check: impl FnOnce(&[u8]) -> admission::Report,
    ) -> Result<()> {
        if job.ordinal != self.cursor || job.source != self.source {
            return Err(Error::Rejected("wrong source or coverage position".into()));
        }
        self.prepare()?;
        let Some((expected, statement)) = &self.pending else {
            return Err(Error::Rejected("unexpected trailing coverage job".into()));
        };
        if job.judgment != expected.judgment {
            return Err(Error::Rejected(
                "coverage judgment differs from the source".into(),
            ));
        }
        let node = &self.plan.nodes[self.cursor];
        let native = check(expected.judgment.as_slice());
        if !native.is_consistent()
            || native.profile != admission::PROFILE
            || native.checker != admission::checker_identity()
            || native.limits != admission::AdmissionLimits::DEFAULT
        {
            return Err(exhausted("invalid native worker report"));
        }
        if !native.accepted {
            let diagnostic = native.diagnostic.expect("validated refusal");
            let message = format!(
                "job {} (obligation {}, constructors {:?}): {}: {}",
                self.cursor, node.obligation, node.prefix, diagnostic.code, diagnostic.message
            );
            return Err(match native.outcome {
                ReplayOutcome::Rejected => Error::Rejected(message),
                ReplayOutcome::Unsupported => Error::Unsupported(message),
                _ => Error::Inconclusive {
                    code: "finite_coverage_worker",
                    message,
                },
            });
        }
        // Eliminate exactly the closed premises of this kernel-checked
        // function in constructor order. This compares types, never counts
        // or external reports. A child cannot be reused in another branch.
        let begin = self
            .conclusions
            .len()
            .checked_sub(node.branches)
            .ok_or_else(|| Error::Rejected("missing coverage premise".into()))?;
        let mut conclusion = statement;
        for child in &self.conclusions.as_slice()[begin..] {
            let Term::Pi(domain, result) = conclusion else {
                return Err(Error::Rejected("expected a coverage implication".into()));
            };
            if domain.as_ref() != child {
                return Err(Error::Rejected("different coverage premise".into()));
            }
            conclusion = result;
        }
        self.conclusions.truncate(begin);
        self.conclusions.push(conclusion.clone());
        self.pending = None;
        self.cursor += 1;
        Ok(())
    }

    /// Incomplete jobs have no conclusion. Every source obligation, including
    /// guarded calls, must yield its complete original universal type.
    pub fn finish(self) -> Result<CheckedCoverage> {
        if self.cursor != self.plan.nodes.len() {
            return Err(exhausted("incomplete finite coverage"));
        }
        if self.conclusions.is_empty()
            || self.conclusions.len() != self.plan.predicates.len()
            || self.conclusions.len() != self.implementation.obligations.len()
            || self
                .conclusions
                .iter()
                .zip(&self.plan.predicates)
                .any(|(term, predicate)| *term != predicate.statement(&[]))
        {
            return Err(Error::Rejected(
                "incomplete source obligation coverage".into(),
            ));
        }
        Ok(CheckedCoverage {
            source: self.source,
            implementation: self.implementation,
            conclusions: self.conclusions,
        })
    }
}

#[derive(Clone)]
pub struct Job {
    pub source: SourceBinding,
    pub ordinal: usize,
    pub judgment: List<u8>,
}

pub struct CheckedCoverage {
    source: SourceBinding,
    implementation: ImplementationBinding,
    conclusions: List<Term>,
}

impl CheckedCoverage {
    pub fn source(&self) -> &SourceBinding {
        &self.source
    }

    pub fn implementation(&self) -> &ImplementationBinding {
        &self.implementation
    }

    pub fn statements(&self) -> &[Term] {
        self.conclusions.as_slice()
    }
}
