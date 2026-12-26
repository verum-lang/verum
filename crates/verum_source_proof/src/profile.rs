//! Source proof selection and report binding shared by frontends.
use crate::{
    SourceBinding, SourceReport, SourceRequest, SourceSpan, WORKER_LIMITS, elaborator_identity,
    sha256,
};
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use std::collections::BTreeMap;
use verum_proof::{
    admission::{self, ReplayOutcome},
    limits::AdmissionLimits,
    proof_checker::{DataField, Level, Term},
};

/// Maximum physical JSON container nesting accepted for a serialized `SourceReport`
/// (native judgment wrapper budget `(max_depth + 1) * 8 + 8` plus outer report envelope).
pub const REPORT_JSON_NESTING_LIMIT: usize = (AdmissionLimits::DEFAULT.max_depth + 1) * 8 + 8 + 8;

/// Maximum physical JSON container nesting accepted for a persisted Studio `Receipt`
/// wrapping a serialized `SourceReport`.
pub const RECEIPT_JSON_NESTING_LIMIT: usize = REPORT_JSON_NESTING_LIMIT + 8;

/// Maximum byte length accepted for a serialized `SourceReport` emitted by a worker.
pub const REPORT_BYTE_LIMIT: usize = WORKER_LIMITS.process.output_bytes as usize;

/// Iterative physical JSON container-nesting and bracket-balance check.
/// Runs in O(1) native stack before invoking `serde_json` with its default 128
/// container cap disabled.
pub fn check_json_envelope(bytes: &[u8], max_nesting: usize) -> Result<(), &'static str> {
    let mut containers: Vec<u8> = Vec::new();
    let mut quoted = false;
    let mut escaped = false;
    for &byte in bytes {
        if quoted {
            if escaped {
                escaped = false;
            } else if byte == b'\\' {
                escaped = true;
            } else if byte == b'"' {
                quoted = false;
            }
            continue;
        }
        match byte {
            b'"' => quoted = true,
            b'{' | b'[' => {
                if containers.len() >= max_nesting {
                    return Err("Proof JSON exceeds the physical nesting budget");
                }
                containers.push(byte);
            }
            b'}' | b']' => {
                let expected = if byte == b'}' { b'{' } else { b'[' };
                if containers.pop() != Some(expected) {
                    return Err("Proof JSON has malformed container nesting");
                }
            }
            _ => {}
        }
    }
    if quoted || !containers.is_empty() {
        return Err("Proof JSON is truncated or has unclosed containers");
    }
    Ok(())
}

/// Decode a single strict JSON value after verifying byte and physical nesting
/// budgets iteratively, bypassing serde_json's fixed 128-container cap without
/// disabling structural proof bounds.
pub fn decode_bounded_json<T: DeserializeOwned>(
    bytes: &[u8],
    max_bytes: usize,
    max_nesting: usize,
) -> Result<T, &'static str> {
    if bytes.len() > max_bytes {
        return Err("Proof JSON exceeds the byte budget");
    }
    check_json_envelope(bytes, max_nesting)?;
    let mut decoder = serde_json::Deserializer::from_slice(bytes);
    // Physical container nesting is bounded iteratively by `check_json_envelope` above.
    decoder.disable_recursion_limit();
    let value = T::deserialize(&mut decoder)
        .map_err(|_| "Proof worker returned an invalid JSON payload")?;
    decoder
        .end()
        .map_err(|_| "Proof worker returned trailing bytes after JSON payload")?;
    Ok(value)
}

pub(crate) fn check_terms_logical_limits(
    roots: Vec<(&Term, usize)>,
    limits: AdmissionLimits,
) -> Result<(), &'static str> {
    enum Node<'a> {
        Term(&'a Term, usize),
        Level(&'a Level),
    }
    let mut queue: Vec<(Node<'_>, usize)> = roots
        .into_iter()
        .map(|(term, binders)| (Node::Term(term, binders), 0))
        .collect();
    let mut count = 0usize;
    while let Some((node, depth)) = queue.pop() {
        count = count
            .checked_add(1)
            .ok_or("Proof report exceeds the logical structural node budget")?;
        if count > limits.max_nodes || depth > limits.max_depth {
            return Err("Proof report exceeds the logical structural limits");
        }
        match node {
            Node::Term(term, binders) => match term {
                Term::FunExt {
                    function_type,
                    lhs,
                    rhs,
                    pointwise,
                } => {
                    for child in [function_type, lhs, rhs, pointwise] {
                        queue.push((Node::Term(child, binders), depth + 1));
                    }
                }
                Term::Data {
                    level,
                    indices,
                    constructors,
                    ..
                } => {
                    queue.push((Node::Level(level), depth + 1));
                    for (index, ty) in indices.iter().enumerate() {
                        queue.push((Node::Term(ty, binders + index), depth + 1));
                    }
                    count = count
                        .checked_add(constructors.len())
                        .ok_or("Proof report exceeds the logical structural node budget")?;
                    for fields in constructors {
                        for idx_term in &fields.indices {
                            queue.push((Node::Term(idx_term, binders + fields.len()), depth + 1));
                        }
                        for (index, field) in fields.iter().enumerate() {
                            count = count
                                .checked_add(1)
                                .ok_or("Proof report exceeds the logical structural node budget")?;
                            match field {
                                DataField::Value(ty) => {
                                    queue.push((Node::Term(ty, binders), depth + 1));
                                }
                                DataField::Dependent(ty) => {
                                    queue.push((Node::Term(ty, binders + index), depth + 1));
                                }
                                DataField::Recursive => {}
                                DataField::RecursiveAt(idx_terms) => {
                                    for idx_term in idx_terms {
                                        queue.push((
                                            Node::Term(idx_term, binders + index),
                                            depth + 1,
                                        ));
                                    }
                                }
                            }
                        }
                    }
                    if count > limits.max_nodes {
                        return Err("Proof report exceeds the logical structural limits");
                    }
                }
                Term::Construct { data, args, .. } => {
                    queue.push((Node::Term(data, binders), depth + 1));
                    for arg in args {
                        queue.push((Node::Term(arg, binders), depth + 1));
                    }
                }
                Term::Induct {
                    scrutinee,
                    motive,
                    cases,
                } => {
                    queue.push((Node::Term(scrutinee, binders), depth + 1));
                    queue.push((Node::Term(motive, binders), depth + 1));
                    for case in cases {
                        queue.push((Node::Term(case, binders), depth + 1));
                    }
                }
                Term::Universe(level) => queue.push((Node::Level(level), depth + 1)),
                Term::Var(index) => {
                    if *index >= binders {
                        return Err("Proof report contains an out-of-scope binder reference");
                    }
                }
                Term::Let { value: a, body: b }
                | Term::Pi(a, b)
                | Term::Lam(a, b)
                | Term::Sigma(a, b) => {
                    queue.push((Node::Term(a, binders), depth + 1));
                    queue.push((Node::Term(b, binders + 1), depth + 1));
                }
                Term::App(a, b) | Term::Pair(a, b) => {
                    queue.push((Node::Term(a, binders), depth + 1));
                    queue.push((Node::Term(b, binders), depth + 1));
                }
                Term::Fst(a) | Term::Snd(a) | Term::Refl(a) => {
                    queue.push((Node::Term(a, binders), depth + 1));
                }
                Term::Id {
                    ty: a,
                    lhs: b,
                    rhs: c,
                }
                | Term::J {
                    motive: a,
                    base: b,
                    scrutinee: c,
                }
                | Term::IdElim {
                    motive: a,
                    base: b,
                    scrutinee: c,
                } => {
                    for child in [a, b, c] {
                        queue.push((Node::Term(child, binders), depth + 1));
                    }
                }
            },
            Node::Level(level) => match level {
                Level::Concrete(_) | Level::Var(_) => {}
                Level::Succ(a) | Level::Offset(a, _) => queue.push((Node::Level(a), depth + 1)),
                Level::Max(a, b) => {
                    queue.push((Node::Level(a), depth + 1));
                    queue.push((Node::Level(b), depth + 1));
                }
            },
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub enum SourceProfile {
    #[default]
    #[serde(rename = "verum-source-pi-id/1")]
    Logical,
    #[serde(rename = "verum-source-finite/1")]
    Finite,
}

impl SourceProfile {
    pub const ALL: [Self; 2] = [Self::Logical, Self::Finite];

    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Logical => crate::PROFILE,
            Self::Finite => crate::finite::PROFILE,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SourceOutcome {
    Verified,
    Rejected,
    Unsupported,
    Inconclusive,
    Unavailable,
}

impl SourceSpan {
    /// Validate a half-open UTF-8 range, including diagnostic insertion points.
    pub fn matches_source(&self, source: &str) -> bool {
        source
            .get(self.start as usize..self.end as usize)
            .is_some_and(|text| sha256(text.as_bytes()) == self.sha256)
    }
}

fn bound_to_source(binding: &SourceBinding, source: &str, hash: &str, required: bool) -> bool {
    binding.sha256 == hash
        && match &binding.span {
            Some(span) => span.start < span.end && span.matches_source(source),
            None => !required,
        }
}

impl SourceReport {
    /// Enforce ordinary logical structural limits (`AdmissionLimits::DEFAULT`) on
    /// every carried kernel term without native stack recursion.
    pub fn check_logical_limits(&self) -> Result<(), &'static str> {
        let limits = AdmissionLimits::DEFAULT;
        if let Some(example) = &self.counterexample {
            let judgment = &example.judgment;
            check_terms_logical_limits(
                vec![
                    (&judgment.statement, 0),
                    (&judgment.certificate.term, 0),
                    (&judgment.certificate.claimed_type, 0),
                ],
                limits,
            )?;
        }
        if let Some(judgment) = &self.judgment {
            check_terms_logical_limits(
                vec![
                    (&judgment.statement, 0),
                    (&judgment.certificate.term, 0),
                    (&judgment.certificate.claimed_type, 0),
                ],
                limits,
            )?;
        }
        if let Some(implementation) = &self.implementation {
            check_terms_logical_limits(
                vec![
                    (&implementation.function, 0),
                    (&implementation.function_type, 0),
                ],
                limits,
            )?;
        }
        if let Some(evidence) = self
            .implementation
            .as_ref()
            .and_then(|i| i.requires_evidence.as_ref())
        {
            evidence.check_limits()?;
        }
        if !self.telescope.is_empty() || self.conclusion.is_some() {
            let mut roots = Vec::with_capacity(self.telescope.len() + 1);
            for (index, entry) in self.telescope.iter().enumerate() {
                roots.push((&entry.domain, index));
            }
            if let Some(conclusion) = &self.conclusion {
                roots.push((conclusion, self.telescope.len()));
            }
            check_terms_logical_limits(roots, limits)?;
        }
        Ok(())
    }

    /// Decode a serialized `SourceReport` under explicit byte, physical JSON
    /// nesting, and ordinary logical structural limits.
    pub fn decode_bounded(bytes: &[u8]) -> Result<Self, &'static str> {
        let report: Self =
            decode_bounded_json(bytes, REPORT_BYTE_LIMIT, REPORT_JSON_NESTING_LIMIT)?;
        report.check_logical_limits()?;
        Ok(report)
    }

    /// Decode and protocol-validate a configured worker's live response.
    /// For a report loaded from untrusted storage, use [`Self::recheck_retained`].
    pub fn decode_for(
        bytes: &[u8],
        request: &SourceRequest,
    ) -> Result<(Self, SourceOutcome), &'static str> {
        Self::decode_for_mode(bytes, request, false)
    }

    /// Bind the expected mode too. An old worker or a truncated optional
    /// report must not satisfy a request for constructive input evidence.
    pub fn decode_for_mode(
        bytes: &[u8],
        request: &SourceRequest,
        check_requires: bool,
    ) -> Result<(Self, SourceOutcome), &'static str> {
        let report = Self::decode_bounded(bytes)?;
        let outcome = report.validate_for_mode(request, check_requires)?;
        Ok((report, outcome))
    }

    /// Reconstruct a retained direct report from the caller's original request.
    ///
    /// The caller supplies the trusted, pinned source executable and proof mode
    /// independently of the artifact. Only the isolated worker parses Verum,
    /// elaborates the selected declaration and admits the native judgments.
    /// A successful comparison returns the *fresh* report and its outcome,
    /// which may itself be a refusal. This does not authenticate an old run,
    /// its resource usage or an enclosing supervisor receipt.
    pub fn recheck_retained(
        executable: &std::path::Path,
        request_bytes: &[u8],
        retained: &[u8],
        check_requires: bool,
    ) -> Result<(Self, SourceOutcome), admission::Diagnostic> {
        let error = |code: &str, message: &str| admission::Diagnostic {
            stage: "protocol".into(),
            code: code.into(),
            message: message.into(),
        };
        if request_bytes.len() > WORKER_LIMITS.admission.max_bytes {
            return Err(error(
                "byte_limit",
                "Source request exceeds its byte budget.",
            ));
        }
        let request: SourceRequest = serde_json::from_slice(request_bytes).map_err(|_| {
            error(
                "invalid_source_request",
                "Expected one strict source request.",
            )
        })?;
        let (stored, _) = Self::decode_for_mode(retained, &request, check_requires)
            .map_err(|message| error("invalid_retained_report", message))?;
        let arg = if check_requires {
            "--check-requires"
        } else {
            "--worker"
        };
        let bytes = verum_proof::process::run_worker_with_limits(
            executable,
            arg,
            request_bytes,
            WORKER_LIMITS,
        )?;
        let (fresh, outcome) = Self::decode_for_mode(&bytes, &request, check_requires)
            .map_err(|message| error("worker_protocol", message))?;
        if matches!(
            outcome,
            SourceOutcome::Unavailable | SourceOutcome::Inconclusive
        ) {
            return Err(fresh.diagnostic.unwrap_or_else(|| {
                error(
                    "worker_protocol",
                    "Missing diagnostic for interrupted source replay.",
                )
            }));
        }
        if let Some(crate::finite::reachability::Outcome::Inconclusive { diagnostic }) = fresh
            .implementation
            .as_ref()
            .and_then(|i| i.requires_evidence.as_ref())
        {
            return Err(diagnostic.clone());
        }
        // Compare the entire typed result under the pinned schema, including
        // AST spans, binder names, proof terms, dependencies and witnesses.
        // Re-encoding both typed reports normalizes JSON layout and map order.
        let encode = |report: &Self| {
            serde_json::to_vec(report)
                .map_err(|_| error("worker_protocol", "Cannot encode the source proof report."))
        };
        if encode(&stored)? != encode(&fresh)? {
            return Err(error(
                "source_report_mismatch",
                "The retained report differs from fresh replay of the selected source declaration.",
            ));
        }
        Ok((fresh, outcome))
    }

    /// Validate an isolated, configured worker's response for this request.
    /// This is protocol validation, not a second proof checker or a signature:
    /// the configured executable remains trusted to perform native admission.
    pub fn validate_for(&self, request: &SourceRequest) -> Result<SourceOutcome, &'static str> {
        self.validate_for_mode(request, false)
    }

    // Walk the bounded Pi/Lam prefix in lockstep. The remaining conclusion may
    // itself start with a Pi. This binds the displayed goal to the certificate,
    // but does not independently elaborate the source or authenticate a file.
    fn matches_goal(&self, judgment: &admission::Judgment) -> bool {
        if self.profile == crate::finite::PROFILE {
            return self.telescope.is_empty()
                && self.universe_bindings.is_empty()
                && self.conclusion.as_ref() == Some(&judgment.statement);
        }
        // These tags are emitted by the logical source profile. They have no
        // role in the native kernel or in the finite certificate format.
        let metadata = &judgment.certificate.metadata;
        if metadata.get("profile") != Some(&self.profile)
            || metadata.get("declaration") != Some(&self.source.declaration)
        {
            return false;
        }
        let mut ty = &judgment.statement;
        let mut proof = &judgment.certificate.term;
        let mut previous_id = None;
        for entry in &self.telescope {
            let (Term::Pi(domain, rest), Term::Lam(argument, body)) = (ty, proof) else {
                return false;
            };
            // Elab::fresh also allocates local binders inside parameter types,
            // so IDs increase in declaration order but may contain gaps.
            if previous_id.is_some_and(|id| entry.id <= id)
                || **domain != entry.domain
                || **argument != entry.domain
            {
                return false;
            }
            previous_id = Some(entry.id);
            ty = rest;
            proof = body;
        }
        self.conclusion.as_ref() == Some(ty)
    }

    fn validate_for_mode(
        &self,
        request: &SourceRequest,
        check_requires: bool,
    ) -> Result<SourceOutcome, &'static str> {
        let source_hash = sha256(request.source.as_bytes());
        if !SourceProfile::ALL
            .iter()
            .any(|p| p.as_str() == request.profile)
            || self.profile != request.profile
            || self.source.declaration != request.declaration
            || !bound_to_source(&self.source, &request.source, &source_hash, false)
            || self.elaborator != elaborator_identity()
            || self
                .diagnostic_span
                .as_ref()
                .is_some_and(|span| !span.matches_source(&request.source))
        {
            return Err(
                "Proof report does not match the requested profile, declaration, source or elaborator",
            );
        }
        let outcome = match self.status.as_str() {
            "verified" => SourceOutcome::Verified,
            "rejected" => SourceOutcome::Rejected,
            "unsupported" => SourceOutcome::Unsupported,
            "inconclusive" => SourceOutcome::Inconclusive,
            "unavailable" => SourceOutcome::Unavailable,
            _ => return Err("Unknown source proof outcome"),
        };
        if let Some(native) = &self.native {
            if native.profile != admission::PROFILE
                || native.checker != admission::checker_identity()
                || native.limits != Default::default()
                || !native.is_consistent()
            {
                return Err(
                    "Proof worker returned an inconsistent or different native checker report",
                );
            }
        }
        if let Some(example) = &self.counterexample {
            if !check_requires
                || self.profile != crate::finite::PROFILE
                || outcome != SourceOutcome::Rejected
                || !self
                    .native
                    .as_ref()
                    .is_some_and(|n| n.outcome == ReplayOutcome::Rejected)
                || !self
                    .diagnostic_span
                    .as_ref()
                    .is_some_and(|site| example.validate(request, site))
            {
                return Err("Counterexample is not bound to the rejected finite obligation");
            }
        }
        if outcome == SourceOutcome::Verified {
            let judgment = self
                .judgment
                .as_ref()
                .ok_or("Verified report has no judgment")?;
            if !self.native.as_ref().is_some_and(|native| native.accepted)
                || self.diagnostic.is_some()
                || judgment.profile != admission::PROFILE
                || judgment.statement != judgment.certificate.claimed_type
                || self.implementation.is_some() != (self.profile == crate::finite::PROFILE)
                || self.source.span.is_none()
            {
                return Err("Verified source report lacks consistent native evidence");
            }
            if !self.matches_goal(judgment) {
                return Err("Displayed source goal does not match its declaration and judgment");
            }
            if check_requires && self.profile != crate::finite::PROFILE {
                return Err("Checking input existence requires a finite contract");
            }
            if let Some(implementation) = &self.implementation {
                if implementation.requires_evidence.is_some() != check_requires {
                    return Err("Precondition evidence does not match the requested proof mode");
                }
                if let Some(evidence) = &implementation.requires_evidence {
                    evidence.validate(implementation, &self.source, judgment)?;
                }
                let dependencies: BTreeMap<_, _> = implementation
                    .dependencies
                    .iter()
                    .map(|binding| (binding.declaration.as_str(), binding))
                    .collect();
                let captured = |binding: &SourceBinding| {
                    dependencies
                        .get(binding.declaration.as_str())
                        .is_some_and(|candidate| *candidate == binding)
                };
                if implementation.semantics != self.profile
                    || dependencies.len() != implementation.dependencies.len()
                    || !captured(&self.source)
                    || dependencies.values().any(|binding| {
                        !bound_to_source(binding, &request.source, &source_hash, true)
                    })
                    || implementation.obligations.is_empty()
                {
                    return Err(
                        "Function proof dependencies do not bind exact source declarations",
                    );
                }
                for obligation in &implementation.obligations {
                    if !captured(&obligation.owner) {
                        return Err("Proof obligation owner is not a captured dependency");
                    }
                    use crate::finite::ObligationKind;
                    match (&obligation.kind, &obligation.call, &obligation.callee) {
                        (ObligationKind::FunctionContract, None, None) => {}
                        (
                            ObligationKind::BodyCall
                            | ObligationKind::PreconditionCall
                            | ObligationKind::PostconditionCall,
                            Some(call),
                            Some(callee),
                        ) if captured(callee)
                            && call.start < call.end
                            && call.matches_source(&request.source)
                            && obligation.owner.span.as_ref().is_some_and(|owner| {
                                owner.start <= call.start && call.end <= owner.end
                            }) => {}
                        _ => {
                            return Err(
                                "Proof obligation has an invalid call range or callee binding",
                            );
                        }
                    }
                }
            }
        } else {
            if self.judgment.is_some() || self.implementation.is_some() || self.diagnostic.is_none()
            {
                return Err(
                    "Refused source report contains success evidence or lacks a diagnostic",
                );
            }
            // An interrupted exchange cannot establish a semantic refusal,
            // even when the child could not produce a native judgment.
            if matches!(
                outcome,
                SourceOutcome::Rejected | SourceOutcome::Unsupported
            ) && self
                .diagnostic
                .as_ref()
                .is_some_and(|d| matches!(d.stage.as_str(), "process" | "protocol"))
            {
                return Err("A process or protocol failure cannot establish a semantic refusal");
            }
            if let Some(native) = &self.native {
                let expected = match native.outcome {
                    ReplayOutcome::Rejected => SourceOutcome::Rejected,
                    ReplayOutcome::Unsupported => SourceOutcome::Unsupported,
                    ReplayOutcome::ResourceExhausted | ReplayOutcome::Inconclusive => {
                        SourceOutcome::Inconclusive
                    }
                    ReplayOutcome::Accepted => {
                        return Err("Refused report contains native acceptance");
                    }
                };
                if expected != outcome {
                    return Err("Source outcome changes the native refusal category");
                }
            }
        }
        Ok(outcome)
    }
}
