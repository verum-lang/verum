//! A host retains an independently reviewed goal and pins the worker outside
//! the request. Only fresh runs may produce a successful receipt.
use super::{Receipt, diagnostic, interrupted, protocol};
use crate::{SourceBinding, SourceProfile, SourceReport, SourceRequest, WORKER_LIMITS, sha256};
use serde::{Deserialize, Serialize};
use std::path::Path;
use verum_common::{Maybe, Text};
use verum_proof::{
    admission::{self, Diagnostic, ReplayOutcome, Report},
    process,
};

const SCHEMA: &str = "verum-closed-goal/1";
const STATEMENT_SCHEMA: &str = "verum-statement-goal/1";

/// Exact target for the intensional, single-file fragment. The context binds
/// telescope order, names, domains, universes and open conclusion. The finite
/// implementation includes the selected function, local dependency closure,
/// source spans and call obligations. Hashes use the typed Rust JSON encoding.
/// No external imports, axioms or additional foundations are admitted.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ClosedGoal {
    pub schema: Text,
    pub source: SourceBinding,
    pub profile: Text,
    pub elaborator: Text,
    pub native_profile: Text,
    pub checker: Text,
    pub context_sha256: Text,
    pub statement_sha256: Text,
    pub implementation_sha256: Maybe<Text>,
}

/// An independent host specification for a closed Pi/Id declaration. Only
/// proof and source bytes may vary. The context digest covers the ordered
/// (telescope, universe_bindings, open conclusion) tuple, including binder
/// names, roles, IDs and domains. The statement digest covers the closed
/// native Term. Both use SHA-256 of serde_json::to_vec on typed values.
/// Never take either digest or a tool identity from the submission.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StatementGoal {
    pub schema: Text,
    pub declaration: Text,
    pub profile: Text,
    pub elaborator: Text,
    pub native_profile: Text,
    pub checker: Text,
    pub context_sha256: Text,
    pub statement_sha256: Text,
}

#[derive(Clone, Copy)]
enum Target<'a> {
    Exact(&'a ClosedGoal),
    Statement(&'a StatementGoal),
}

impl Target<'_> {
    fn supported(self) -> bool {
        match self {
            Self::Exact(goal) => {
                goal.schema.as_str() == SCHEMA
                    && goal.native_profile.as_str() == admission::PROFILE
                    && SourceProfile::ALL
                        .iter()
                        .any(|p| p.as_str() == goal.profile.as_str())
            }
            Self::Statement(goal) => {
                goal.schema.as_str() == STATEMENT_SCHEMA
                    && goal.native_profile.as_str() == admission::PROFILE
                    && goal.profile.as_str() == crate::PROFILE
            }
        }
    }

    fn bind(self, actual: &ClosedGoal) -> Result<(), Diagnostic> {
        let goal = match self {
            Self::Exact(goal) if goal == actual => return Ok(()),
            Self::Exact(_) => return Err(mismatch()),
            Self::Statement(goal) => goal,
        };
        if goal.profile != actual.profile
            || goal.native_profile != actual.native_profile
            || goal.declaration.as_str() != actual.source.declaration.as_str()
            || actual.implementation_sha256.is_some()
        {
            return Err(mismatch());
        }
        if goal.elaborator != actual.elaborator || goal.checker != actual.checker {
            return Err(diagnostic(
                "protocol",
                "identity_mismatch",
                "Unreviewed elaborator or native checker.",
            ));
        }
        if goal.statement_sha256 != actual.statement_sha256 {
            return Err(diagnostic(
                "protocol",
                "statement_mismatch",
                "The closed native type differs from the reviewed statement.",
            ));
        }
        if goal.context_sha256 != actual.context_sha256 {
            return Err(diagnostic(
                "protocol",
                "context_mismatch",
                "The declaration context differs from the reviewed context.",
            ));
        }
        Ok(())
    }
}

fn digest(value: &impl Serialize) -> Result<Text, Diagnostic> {
    let bytes = serde_json::to_vec(value).map_err(|_| protocol())?;
    Ok(sha256(&bytes).into())
}

fn mismatch() -> Diagnostic {
    diagnostic(
        "protocol",
        "closed_goal_mismatch",
        "Live source replay did not establish the exact reviewed declaration, environment, identities and typed goal.",
    )
}

impl ClosedGoal {
    /// Extract a candidate for *review* from a bounded direct report. This is
    /// not admission. In particular the retained bytes cannot certify their
    /// AST spans, dependencies or a proof by themselves.
    pub fn candidate(request: &SourceRequest, retained: &[u8]) -> Result<Self, Diagnostic> {
        if request.source.len() > WORKER_LIMITS.admission.max_bytes {
            return Err(diagnostic(
                "decode",
                "byte_limit",
                "Source exceeds its byte budget.",
            ));
        }
        let (report, status) =
            SourceReport::decode_for(retained, request).map_err(|_| protocol())?;
        if super::classify(&report, status)?.0 != ReplayOutcome::Accepted {
            return Err(protocol());
        }
        Self::project(&report)
    }

    fn project(report: &SourceReport) -> Result<Self, Diagnostic> {
        let judgment = report.judgment.as_ref().ok_or_else(protocol)?;
        Ok(Self {
            schema: SCHEMA.into(),
            source: report.source.clone(),
            profile: report.profile.as_str().into(),
            elaborator: report.elaborator.as_str().into(),
            native_profile: judgment.profile.as_str().into(),
            checker: admission::checker_identity().into(),
            context_sha256: digest(&(
                &report.telescope,
                &report.universe_bindings,
                &report.conclusion,
            ))?,
            statement_sha256: digest(&judgment.statement)?,
            implementation_sha256: report.implementation.as_ref().map(digest).transpose()?,
        })
    }
}

/// A live host result, never deserialized as authority. The embedded source
/// check keeps worker=null on its native evidence. The separate native report
/// records the actual second process and its own applied limits.
#[derive(Serialize)]
pub struct ClosedReceipt {
    schema: &'static str,
    // The requested statement stays identifiable on refusal too. The
    // submitted source and the actual goal remain separate evidence.
    #[serde(skip_serializing_if = "Option::is_none")]
    statement_goal_sha256: Maybe<Text>,
    goal: Maybe<ClosedGoal>,
    source: Receipt,
    judgment_sha256: Maybe<Text>,
    native: Maybe<Report>,
    outcome: ReplayOutcome,
    diagnostic: Maybe<Diagnostic>,
}

impl ClosedReceipt {
    pub fn outcome(&self) -> ReplayOutcome {
        self.outcome
    }

    pub fn diagnostic(&self) -> Maybe<&Diagnostic> {
        self.diagnostic.as_ref()
    }

    pub fn source(&self) -> Maybe<&SourceReport> {
        self.source.report.as_ref()
    }

    /// A submitted proof can fail before the reviewed judgment is available.
    pub fn source_diagnostic(&self) -> Maybe<&Diagnostic> {
        self.source.diagnostic.as_ref()
    }

    pub fn native(&self) -> Maybe<&Report> {
        self.native.as_ref()
    }

    fn check(&mut self, worker: &Path, bytes: &[u8], target: Target<'_>) -> Result<(), Diagnostic> {
        if let Target::Statement(reviewed) = target {
            self.statement_goal_sha256 = Some(digest(reviewed)?);
        }
        if !target.supported() {
            self.outcome = ReplayOutcome::Unsupported;
            self.diagnostic = Some(diagnostic(
                "profile",
                "unsupported_closed_goal",
                "Unknown goal version, source profile or native foundation.",
            ));
            return Ok(());
        }
        self.source.closed = true;
        let required = match target {
            Target::Exact(_) => None,
            Target::Statement(_) => Some(SourceProfile::Logical),
        };
        if let Err(error) = self.source.launch(bytes, worker, required) {
            self.source.outcome = interrupted(&error);
            self.source.diagnostic = Some(error);
        }
        match self.source.outcome {
            ReplayOutcome::Accepted => {}
            // Refusals carry no judgment. Even a matching source digest
            // cannot bind a refusal to the expected telescope and statement.
            // Keep the submitted proof's verdict on the source receipt only.
            ReplayOutcome::Rejected => return Err(mismatch()),
            other => {
                self.outcome = other;
                self.diagnostic = self.source.diagnostic.clone();
                return Ok(());
            }
        }
        let report = self.source.report.as_ref().ok_or_else(protocol)?;
        let actual = ClosedGoal::project(report)?;
        target.bind(&actual)?;
        let judgment = report.judgment.as_ref().ok_or_else(protocol)?;
        let encoded = serde_json::to_vec(judgment).map_err(|_| protocol())?;
        self.goal = Some(actual);
        self.judgment_sha256 = Some(sha256(&encoded).into());
        // process::replay checks protocol consistency, checker identity,
        // foundation and requested vs installed limits before yielding success.
        let result = process::replay(worker, &encoded);
        self.outcome = result.outcome;
        self.diagnostic = result.diagnostic.clone();
        self.native = Some(result);
        Ok(())
    }
}

/// Run the pinned verum-source-replay binary twice, first for source
/// elaboration, then for independent native admission of precisely its
/// judgment. The caller must provide a trusted immutable executable path and
/// reviewed goal independently of the submitted bytes. No executable, limit
/// or authorization comes from the request. This checks the main contract
/// only. It does not assert inhabitation of finite input preconditions.
pub fn replay_closed(worker: &Path, bytes: &[u8], goal: &ClosedGoal) -> ClosedReceipt {
    replay_target(worker, bytes, Target::Exact(goal))
}

/// Admit an alternative proof of an independently pinned statement. The
/// host controls both the executable and the goal, outside the request.
/// The closed worker elaborates only the selected declaration, with no
/// imported or ambient definitions. On success the receipt still binds the
/// exact submitted source, AST span and judgment. On either outcome the
/// statement_goal_sha256 field identifies the host's typed StatementGoal
/// encoded with serde_json::to_vec. Use replay_closed for
/// source identity and finite implementations.
pub fn replay_statement(worker: &Path, bytes: &[u8], goal: &StatementGoal) -> ClosedReceipt {
    replay_target(worker, bytes, Target::Statement(goal))
}

fn replay_target(worker: &Path, bytes: &[u8], target: Target<'_>) -> ClosedReceipt {
    let mut receipt = ClosedReceipt {
        schema: match target {
            Target::Exact(_) => "verum-closed-replay/1",
            Target::Statement(_) => "verum-statement-replay/1",
        },
        source: Receipt::new(bytes, false),
        statement_goal_sha256: None,
        goal: None,
        judgment_sha256: None,
        native: None,
        outcome: ReplayOutcome::Inconclusive,
        diagnostic: None,
    };
    if let Err(error) = receipt.check(worker, bytes, target) {
        receipt.outcome = interrupted(&error);
        receipt.diagnostic = Some(error);
    }
    receipt
}
