//! Model-theoretic discharge of protocol axioms at impl sites.
//!
//! Resolve the protocol in compiler scope. The same verifier as the SMT
//! pass instantiates and checks each obligation. W0503 identifies clauses
//! with no declared axiom, W0504 identifies unproved laws.

use anyhow::Result;
use tracing::info;

use verum_ast::Module;
use verum_diagnostics::{DiagnosticBuilder, Severity};

use super::CompilationPipeline;

impl<'s> CompilationPipeline<'s> {
    pub(super) fn verify_impl_axioms_for_module(&self, module: &Module) -> Result<()> {
        use crate::phases::proof_verification::verify_impl_axioms;
        use verum_ast::decl::{ImplKind, TypeDeclBody};

        use verum_verification::protocol_axioms::{ProtocolAxiomStatus, protocol_record_fields};

        let timeout = std::time::Duration::from_secs(self.session.options().smt_timeout_secs);
        let records = std::cell::OnceCell::new();
        let mut impl_count = 0u32;
        let mut verified_axioms = 0u32;
        let mut unverified_axioms = 0u32;

        for item in module.items.iter() {
            let verum_ast::ItemKind::Impl(impl_decl) = &item.kind else {
                continue;
            };
            let ImplKind::Protocol { protocol, .. } = &impl_decl.kind else {
                // Inherent impls have no axioms to discharge.
                continue;
            };

            // Resolve the protocol AST by path. Protocols declared in
            // the same module are searchable directly; cross-module
            // protocols are looked up via the module registry.
            let protocol_name = match protocol.segments.last().and_then(|seg| match seg {
                verum_ast::ty::PathSegment::Name(ident) => Some(ident.name.as_str()),
                _ => None,
            }) {
                Some(n) => n,
                None => continue,
            };

            let protocol_decl = match self.find_protocol_decl(module, protocol_name) {
                Some(pd) => pd,
                None => continue,
            };

            // Only proceed if the protocol body is actually a protocol
            // (not a stray alias with matching name).
            if !matches!(protocol_decl.body, TypeDeclBody::Protocol(_)) {
                continue;
            }

            impl_count += 1;
            let report = verify_impl_axioms(
                impl_decl,
                &protocol_decl,
                records.get_or_init(|| protocol_record_fields(module)),
                timeout,
            );
            for outcome in &report.outcomes {
                let name = &outcome.axiom_name;
                let unproved = |reason: &str| {
                    (
                        "W0504",
                        format!(
                            "model verification: `implement {protocol_name} for {}` does not discharge axiom `{name}` ({reason})",
                            outcome.for_type_name,
                        ),
                    )
                };
                let (code, message) = match &outcome.status {
                    ProtocolAxiomStatus::Discharged { .. } => {
                        verified_axioms += 1;
                        continue;
                    }
                    ProtocolAxiomStatus::UnknownProofClause => {
                        let known = report
                            .outcomes
                            .iter()
                            .filter(|o| o.instantiated_proposition.is_some())
                            .map(|o| o.axiom_name.as_str())
                            .collect::<verum_common::List<_>>()
                            .as_slice()
                            .join(", ");
                        let hint = if known.is_empty() {
                            format!("`{protocol_name}` declares no axioms")
                        } else {
                            format!("declared axioms: {known}")
                        };
                        (
                            "W0503",
                            format!(
                                "`proof {name}` names no axiom of protocol `{protocol_name}` ({hint})"
                            ),
                        )
                    }
                    ProtocolAxiomStatus::Refuted { reason } => unproved(reason.as_str()),
                    ProtocolAxiomStatus::DisallowedAdmit { tactic } => {
                        unproved(&format!("incomplete proof using `{tactic}`"))
                    }
                };
                unverified_axioms += 1;
                self.session.emit_diagnostic(
                    DiagnosticBuilder::new(Severity::Warning)
                        .code(code)
                        .message(message)
                        .span(crate::phases::ast_span_to_diagnostic_span(
                            outcome.origin_span,
                            Some(self.session),
                        ))
                        .build(),
                );
            }
        }

        if impl_count > 0 {
            info!(
                "Model verification: {} impl blocks, {} axioms verified, {} unverified",
                impl_count, verified_axioms, unverified_axioms
            );
        }

        Ok(())
    }

    /// Look up a protocol's TypeDecl by name. Searches the given
    /// module first, then falls back to the module registry for
    /// cross-module lookup.
    pub(super) fn find_protocol_decl(
        &self,
        module: &Module,
        protocol_name: &str,
    ) -> Option<verum_ast::decl::TypeDecl> {
        // 1. Search this module.
        for item in module.items.iter() {
            if let verum_ast::ItemKind::Type(type_decl) = &item.kind {
                if type_decl.name.name.as_str() == protocol_name {
                    return Some(type_decl.clone());
                }
            }
        }
        // 2. Cross-module lookup: walk every loaded module's items.
        for (_path, loaded) in self.modules.iter() {
            for item in loaded.items.iter() {
                if let verum_ast::ItemKind::Type(type_decl) = &item.kind {
                    if type_decl.name.name.as_str() == protocol_name {
                        return Some(type_decl.clone());
                    }
                }
            }
        }
        None
    }
}
