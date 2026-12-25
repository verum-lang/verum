//! Check source declarations before code generation. Do not execute examples
//! or consult an ambient checkout of the standard library.
use super::{BuildMode, CompilationPipeline};
use crate::lint::LintLevel;
use verum_ast::Module;
use verum_diagnostics::DiagnosticBuilder;

impl CompilationPipeline<'_> {
    pub(super) fn check_documentation(&self, module: &Module) -> anyhow::Result<()> {
        if !matches!(self.build_mode, BuildMode::Normal) {
            return Ok(());
        }
        let config = &self.session.options().lint_config;
        let coverage = config.missing_docs != LintLevel::Allow
            || config.missing_param_docs != LintLevel::Allow;
        if !coverage && config.doc_integrity == LintLevel::Allow {
            return Ok(());
        }
        let strict_integrity = matches!(config.doc_integrity, LintLevel::Deny | LintLevel::Forbid);
        let Some(input) = self.session.get_source(module.file_id) else {
            anyhow::ensure!(
                !coverage && !strict_integrity,
                "Cannot check API documentation without the corresponding source"
            );
            return Ok(());
        };
        let source = input.source.as_str();
        // Duplicate public anchors are meaningful even in a file without
        // comments. Use the same selected declarations for Warn and Deny.
        for issue in verum_modules::documentation::collect(module, source).issues {
            if !issue.public {
                continue;
            }
            let builder = match config.documentation_level(issue.code) {
                LintLevel::Allow => continue,
                LintLevel::Warn => DiagnosticBuilder::warning(),
                LintLevel::Deny | LintLevel::Forbid => DiagnosticBuilder::error(),
            };
            self.session.emit_diagnostic(
                builder
                    .code(issue.code)
                    .message(issue.message)
                    .span(self.session.convert_span(issue.span))
                    .build(),
            );
        }
        Ok(())
    }
}
