//! Private producer. Only this resource-limited process parses untrusted code.
use super::{
    Frame, Import, ModuleEvidence, ModuleFailure, ModuleRequest, PROFILE, WORKER_LIMITS,
    decode_request, diagnostic, elaborator_identity, graph, output_limit, protocol, sha256,
};
use crate::scoped;
use std::io::{self, Write};
use verum_common::List;
use verum_proof::{
    admission::{self, Judgment, ReplayOutcome},
    process::install_worker_limits_with_policy,
};

#[doc(hidden)]
pub const WORKER: &str = "--internal-module-proof-worker";

fn elaborate(request: ModuleRequest) -> Result<List<ModuleEvidence>, ModuleFailure> {
    let nodes = graph::resolve(&request.modules, &request.root)?;
    let mut evidence = List::<ModuleEvidence>::with_capacity(nodes.len());
    let mut remaining = WORKER_LIMITS.process.output_bytes;
    let linked = nodes.len() > 1;
    for node in nodes {
        let file = &request.modules[node.index];
        let imports: List<_> = node
            .imports
            .iter()
            .map(|(alias, dep)| (alias.clone(), &evidence[*dep].judgment.certificate))
            .collect();
        let artifact =
            scoped::elaborate_importing(&node.theorem, PROFILE, &imports).map_err(|error| {
                let span = error
                    .span
                    .filter(|span| {
                        node.theorem.span.start <= span.start && span.end <= node.theorem.span.end
                    })
                    .and_then(|span| graph::source_span(file, node.index, span))
                    .or_else(|| node.binding.span.clone());
                let (outcome, stage, code, message) = match error.error {
                    scoped::Error::Scope(m) => (
                        ReplayOutcome::Rejected,
                        "scope",
                        "unbound_or_duplicate_binder",
                        m,
                    ),
                    scoped::Error::Rejected(m) => (
                        ReplayOutcome::Rejected,
                        "elaboration",
                        "ill_typed_source",
                        m,
                    ),
                    scoped::Error::Unsupported(m) => (
                        ReplayOutcome::Unsupported,
                        "elaboration",
                        "unsupported_source_construct",
                        m,
                    ),
                    scoped::Error::Inconclusive { code, message } => (
                        super::interrupted(&diagnostic("elaboration", code, &message)),
                        "elaboration",
                        code,
                        message,
                    ),
                };
                // A scoped diagnostic may include the Debug rendering of an
                // entire expression or type, including literals and comments.
                // Retain the kind of failure without exporting the syntax tree.
                let reason = if message.starts_with("expression form outside pure Pi/Id profile:") {
                    "The expression is outside the supported Pi/Id profile."
                } else if message.starts_with("type form outside pure Pi/Id profile:") {
                    "The type is outside the supported Pi/Id profile."
                } else if message.len() > 512 || message.chars().any(char::is_control) {
                    "See the indicated range in the declaration."
                } else {
                    message.as_str()
                };
                ModuleFailure {
                    outcome,
                    diagnostic: diagnostic(
                        stage,
                        code,
                        &format!("Proof {}. {reason}", node.theorem.name.name),
                    ),
                    module: Some(file.name.clone()),
                    span,
                }
            })?;
        if linked && !artifact.level_bindings.is_empty() {
            return Err(ModuleFailure {
                outcome: ReplayOutcome::Unsupported,
                module: Some(file.name.clone()),
                span: node.binding.span.clone(),
                diagnostic: diagnostic(
                    "elaboration",
                    "unsupported_source_construct",
                    "Imports require concrete universe levels until explicit instantiation is supported.",
                ),
            });
        }
        // Reconstruct the statement from its own binder IR. A certificate's
        // claim alone must never choose the target of admission.
        let statement = scoped::lower(&artifact.scoped_type, &mut Default::default())
            .map_err(|_| protocol())?;
        let judgment = Judgment {
            profile: admission::PROFILE.into(),
            statement,
            certificate: artifact.certificate,
        };
        let bytes = serde_json::to_vec(&judgment).map_err(|_| protocol())?;
        remaining = remaining
            .checked_sub(bytes.len() as u64)
            .ok_or_else(output_limit)?;
        let result = admission::replay(&bytes);
        if result.outcome != ReplayOutcome::Accepted {
            return Err(ModuleFailure {
                outcome: result.outcome,
                module: Some(file.name.clone()),
                span: node.binding.span.clone(),
                diagnostic: result.diagnostic.unwrap_or_else(protocol),
            });
        }
        // Retain only admitted judgments. The AST and scoped IR of completed
        // nodes need not stay live while the rest of the graph is checked.
        let imports = node
            .imports
            .into_iter()
            .map(|(alias, dep)| {
                let target = &evidence[dep];
                Import {
                    alias,
                    module: target.name.clone(),
                    declaration: target.source.declaration.as_str().into(),
                }
            })
            .collect();
        evidence.push(ModuleEvidence {
            name: file.name.clone(),
            source: node.binding,
            canonical_sha256: node.canonical_sha256,
            imports,
            judgment,
        });
    }
    Ok(evidence)
}

#[doc(hidden)]
pub fn worker(input: fn() -> io::Result<List<u8>>) -> io::Result<()> {
    let mut output = io::stdout().lock();
    let Ok(installed) = install_worker_limits_with_policy(WORKER_LIMITS.process) else {
        return output.write_all(b"sandbox_unavailable");
    };
    let bytes = input()?;
    let result = decode_request(&bytes).and_then(elaborate);
    let mut frame = Frame {
        installed,
        request_sha256: sha256(&bytes).into(),
        elaborator: elaborator_identity().into(),
        checker: admission::checker_identity().into(),
        result,
    };
    let encoded = serde_json::to_vec(&frame)?;
    if encoded.len() as u64 > installed.output_bytes {
        frame.result = Err(output_limit().into());
        let reduced = serde_json::to_vec(&frame)?;
        if reduced.len() as u64 > installed.output_bytes {
            return output.write_all(b"output_limit");
        }
        return output.write_all(&reduced);
    }
    output.write_all(&encoded)
}
