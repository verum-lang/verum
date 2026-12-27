//! Closed Pi/Id proofs across an explicit, finite set of source modules.
//! The caller pins both executables and reviews the entire goal out of band.
//! A proposal or a retained transcript has no authority to admit a theorem.

mod graph;
mod producer;
#[doc(hidden)]
pub use producer::{WORKER, worker};

use crate::{
    PROFILE, REPORT_JSON_NESTING_LIMIT, SourceBinding, SourceSpan, WORKER_LIMITS,
    decode_bounded_json, elaborator_identity, sha256,
    supervised::{diagnostic, interrupted, output_limit, protocol},
};
use serde::{Deserialize, Serialize};
use std::path::Path;
use verum_common::{List, Maybe, Text};
use verum_proof::{
    admission::{self, Diagnostic, Judgment, ReplayOutcome, Report},
    limits::{InstalledLimits, WorkerReceipt},
    process,
};

pub const REQUEST_SCHEMA: &str = "verum-source-modules/1";
const GOAL_SCHEMA: &str = "verum-module-goal/1";

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModuleInput {
    pub name: Text,
    pub source: Text,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModuleRequest {
    pub schema: Text,
    pub profile: Text,
    pub root: Text,
    pub modules: List<ModuleInput>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Import {
    pub alias: Text,
    pub module: Text,
    pub declaration: Text,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PinnedModule {
    pub name: Text,
    pub declaration: Text,
    pub span: SourceSpan,
    /// Only the order of complete, independent mount directives is normalized.
    pub canonical_sha256: Text,
    pub imports: List<Import>,
    /// The full closed Pi type, including the ordered premise telescope.
    pub statement_sha256: Text,
    pub judgment_sha256: Text,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModuleGoal {
    pub schema: Text,
    pub profile: Text,
    pub root: Text,
    pub elaborator: Text,
    pub native_profile: Text,
    pub checker: Text,
    /// The exact reachable closure in deterministic dependency-first order.
    pub nodes: List<PinnedModule>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModuleEvidence {
    pub name: Text,
    /// Always binds the actual, unnormalized bytes in the submitted request.
    pub source: SourceBinding,
    pub canonical_sha256: Text,
    pub imports: List<Import>,
    pub judgment: Judgment,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModuleFailure {
    pub outcome: ReplayOutcome,
    pub diagnostic: Diagnostic,
    pub module: Maybe<Text>,
    pub span: Maybe<SourceSpan>,
}

impl From<Diagnostic> for ModuleFailure {
    fn from(d: Diagnostic) -> Self {
        Self {
            outcome: interrupted(&d),
            diagnostic: d,
            module: None,
            span: None,
        }
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Frame {
    request_sha256: Text,
    elaborator: Text,
    checker: Text,
    installed: InstalledLimits,
    result: Result<List<ModuleEvidence>, ModuleFailure>,
}

#[derive(Debug, Serialize)]
pub struct ModuleReview {
    pub goal: ModuleGoal,
    pub evidence: List<ModuleEvidence>,
}

fn pin(request: &ModuleRequest, evidence: &[ModuleEvidence]) -> Result<ModuleGoal, Diagnostic> {
    if evidence.is_empty()
        || evidence.len() != request.modules.len()
        || evidence.last().is_none_or(|node| node.name != request.root)
    {
        return Err(protocol());
    }
    let mut nodes = List::<PinnedModule>::new();
    for node in evidence {
        let input = request
            .modules
            .iter()
            .find(|item| item.name == node.name)
            .ok_or_else(protocol)?;
        let span = node.source.span.as_ref().ok_or_else(protocol)?;
        let bytes = input.source.as_bytes();
        let exact = bytes
            .get(span.start as usize..span.end as usize)
            .ok_or_else(protocol)?;
        if exact.is_empty()
            || sha256(exact) != span.sha256
            || sha256(bytes) != node.source.sha256
            || nodes.iter().any(|other| other.name == node.name)
            || node.imports.iter().any(|edge| {
                !nodes
                    .iter()
                    .any(|dep| dep.name == edge.module && dep.declaration == edge.declaration)
            })
            || node.judgment.profile != admission::PROFILE
            || node.judgment.certificate.claimed_type != node.judgment.statement
            || node.judgment.certificate.metadata.get("declaration")
                != Some(&node.source.declaration)
        {
            return Err(protocol());
        }
        nodes.push(PinnedModule {
            name: node.name.clone(),
            declaration: node.source.declaration.as_str().into(),
            span: span.clone(),
            canonical_sha256: node.canonical_sha256.clone(),
            imports: node.imports.clone(),
            statement_sha256: sha256(
                &serde_json::to_vec(&node.judgment.statement).map_err(|_| protocol())?,
            )
            .into(),
            judgment_sha256: sha256(&serde_json::to_vec(&node.judgment).map_err(|_| protocol())?)
                .into(),
        });
    }
    Ok(ModuleGoal {
        schema: GOAL_SCHEMA.into(),
        profile: PROFILE.into(),
        root: request.root.clone(),
        elaborator: elaborator_identity().into(),
        native_profile: admission::PROFILE.into(),
        checker: admission::checker_identity().into(),
        nodes,
    })
}

fn unsupported() -> ModuleFailure {
    ModuleFailure {
        outcome: ReplayOutcome::Unsupported,
        ..diagnostic(
            "profile",
            "unsupported_module_profile",
            "Unknown module schema, profile or foundation.",
        )
        .into()
    }
}

fn decode_request(bytes: &[u8]) -> Result<ModuleRequest, ModuleFailure> {
    if bytes.len() > WORKER_LIMITS.admission.max_bytes {
        return Err(diagnostic(
            "decode",
            "byte_limit",
            "Module input exceeds the byte limit.",
        )
        .into());
    }
    let malformed = || ModuleFailure {
        outcome: ReplayOutcome::Rejected,
        ..diagnostic(
            "decode",
            "invalid_module_request",
            "Expected one strict module request.",
        )
        .into()
    };
    // Serde's default struct visitor also accepts positional arrays. Check
    // the typed representation first (including duplicates and unknown keys),
    // then require named JSON records at both levels of this shallow schema.
    let request: ModuleRequest = serde_json::from_slice(bytes).map_err(|_| malformed())?;
    let shape: serde_json::Value = serde_json::from_slice(bytes).map_err(|_| malformed())?;
    if !shape
        .get("modules")
        .and_then(|items| items.as_array())
        .is_some_and(|files| files.iter().all(|file| file.is_object()))
    {
        return Err(malformed());
    }
    if request.profile.as_str() != PROFILE || request.schema.as_str() != REQUEST_SCHEMA {
        return Err(unsupported());
    }
    Ok(request)
}

fn produce(
    worker: &Path,
    bytes: &[u8],
    receipt: &mut ModuleReceipt,
) -> Result<ModuleReview, ModuleFailure> {
    let request = decode_request(bytes)?;
    let expected = process::effective_limits(WORKER_LIMITS.process).map_err(|_| {
        diagnostic(
            "process",
            "sandbox_unavailable",
            "Cannot determine inherited worker limits.",
        )
    })?;
    let response = process::run_worker_with_limits(worker, WORKER, bytes, WORKER_LIMITS)?;
    if response == b"output_limit" {
        return Err(output_limit().into());
    }
    if response == b"sandbox_unavailable" {
        return Err(diagnostic(
            "process",
            "sandbox_unavailable",
            "Cannot install worker limits.",
        )
        .into());
    }
    let frame: Frame = decode_bounded_json(
        &response,
        expected.output_bytes as usize,
        REPORT_JSON_NESTING_LIMIT,
    )
    .map_err(|_| protocol())?;
    if frame.installed != expected
        || Some(&frame.request_sha256) != receipt.request_sha256.as_ref()
        || frame.elaborator.as_str() != elaborator_identity()
        || frame.checker.as_str() != admission::checker_identity()
        || frame
            .result
            .as_ref()
            .is_err_and(|e| e.outcome == ReplayOutcome::Accepted)
    {
        return Err(protocol().into());
    }
    receipt.worker.installed = Some(expected);
    let evidence = frame.result?;
    let goal = pin(&request, &evidence)?;
    Ok(ModuleReview { goal, evidence })
}

/// Produce full statements and certificates for external review. This neither
/// approves the proposed goal nor runs the independent native process.
pub fn review(worker: &Path, bytes: &[u8]) -> Result<ModuleReview, ModuleFailure> {
    produce(worker, bytes, &mut ModuleReceipt::new(bytes))
}

/// A live result. The native reports are aligned by index with review.goal.nodes.
/// Failure may leave a prefix of checks; only the overall outcome is decisive.
#[derive(Debug, Serialize)]
pub struct ModuleReceipt {
    schema: &'static str,
    request_sha256: Maybe<Text>,
    worker: WorkerReceipt,
    review: Maybe<ModuleReview>,
    native: List<Report>,
    outcome: ReplayOutcome,
    failure: Maybe<ModuleFailure>,
}

impl ModuleReceipt {
    fn new(bytes: &[u8]) -> Self {
        Self {
            schema: "verum-module-replay/1",
            request_sha256: (bytes.len() <= WORKER_LIMITS.admission.max_bytes)
                .then(|| sha256(bytes).into()),
            worker: WorkerReceipt {
                requested: WORKER_LIMITS,
                installed: None,
            },
            review: None,
            native: List::new(),
            outcome: ReplayOutcome::Inconclusive,
            failure: None,
        }
    }

    pub fn outcome(&self) -> ReplayOutcome {
        self.outcome
    }
    /// A source rejection concerns the submitted input only. Unless the
    /// closure was bound to the pin, it cannot refute the reviewed goal.
    pub fn diagnostic(&self) -> Maybe<&Diagnostic> {
        self.failure.as_ref().map(|e| &e.diagnostic)
    }
    pub fn failure(&self) -> Maybe<&ModuleFailure> {
        self.failure.as_ref()
    }
    pub fn native(&self) -> &[Report] {
        &self.native
    }
    pub fn review(&self) -> Maybe<&ModuleReview> {
        self.review.as_ref()
    }
    pub fn source_worker(&self) -> &WorkerReceipt {
        &self.worker
    }

    fn check(
        &mut self,
        source: &Path,
        native: &Path,
        bytes: &[u8],
        goal: &ModuleGoal,
    ) -> Result<(), ModuleFailure> {
        if goal.schema.as_str() != GOAL_SCHEMA
            || goal.profile.as_str() != PROFILE
            || goal.native_profile.as_str() != admission::PROFILE
        {
            return Err(unsupported());
        }
        let actual = produce(source, bytes, self)?;
        if &actual.goal != goal {
            let changed = actual
                .goal
                .nodes
                .iter()
                .zip(&goal.nodes)
                .find(|(a, b)| a != b);
            let field = if actual.goal.elaborator != goal.elaborator
                || actual.goal.checker != goal.checker
            {
                "checker or elaborator identity"
            } else if actual.goal.root != goal.root || actual.goal.nodes.len() != goal.nodes.len() {
                "selected root or closure size"
            } else if let Some((observed, expected)) = changed {
                if observed.name != expected.name || observed.declaration != expected.declaration {
                    "module or exported declaration"
                } else if observed.imports != expected.imports {
                    "import aliases or their targets"
                } else if observed.statement_sha256 != expected.statement_sha256 {
                    "closed statement"
                } else if observed.canonical_sha256 != expected.canonical_sha256
                    || observed.span != expected.span
                {
                    "source bytes or declaration span"
                } else {
                    "native judgment"
                }
            } else {
                "module goal"
            };
            return Err(ModuleFailure {
                module: changed.map(|(node, _)| node.name.clone()),
                span: changed.map(|(node, _)| node.span.clone()),
                ..diagnostic(
                    "protocol",
                    "module_goal_mismatch",
                    &format!("The submitted {field} differs from the reviewed goal."),
                )
                .into()
            });
        }
        self.review = Some(actual);
        for node in &self.review.as_ref().ok_or_else(protocol)?.evidence {
            let encoded = serde_json::to_vec(&node.judgment).map_err(|_| protocol())?;
            let report = process::replay(native, &encoded);
            let outcome = report.outcome;
            let diagnostic = report.diagnostic.clone();
            self.native.push(report);
            if outcome != ReplayOutcome::Accepted {
                return Err(ModuleFailure {
                    outcome,
                    diagnostic: diagnostic.unwrap_or_else(protocol),
                    module: Some(node.name.clone()),
                    span: node.source.span.clone(),
                });
            }
        }
        Ok(())
    }
}

/// Rebuild the closure in a supervised producer, compare every dependency
/// before native admission, then independently replay each closed judgment.
/// Paths must name immutable, host-approved executables, never request fields.
pub fn replay(source: &Path, native: &Path, bytes: &[u8], expected: &ModuleGoal) -> ModuleReceipt {
    let mut receipt = ModuleReceipt::new(bytes);
    match receipt.check(source, native, bytes, expected) {
        Ok(()) => receipt.outcome = ReplayOutcome::Accepted,
        Err(failure) => {
            receipt.outcome = match failure.outcome {
                ReplayOutcome::Rejected if receipt.review.is_none() => ReplayOutcome::Inconclusive,
                other => other,
            };
            receipt.failure = Some(failure);
        }
    }
    receipt
}
