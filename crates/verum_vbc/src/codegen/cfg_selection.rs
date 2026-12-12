//! Target selection shared by implementation registration and materialization.
use super::{CodegenError, CodegenErrorKind, CodegenResult, VbcCodegen};
use verum_ast::decl::{ImplDecl, ImplItem};

impl VbcCodegen {
    /// File headers and top-level module metadata share one target-selection rule.
    pub(super) fn selected_source_module(&self, module: &verum_ast::Module, parent: &str) -> CodegenResult<bool> {
        let owner = self.source_file_owner(module, parent);
        self.selected_source_owner(module, &owner)
    }

    /// Select a parsed file whose exact source owner is already retained.
    pub(super) fn selected_source_owner(&self, module: &verum_ast::Module, owner: &str) -> CodegenResult<bool> {
        self.cfg_evaluator.source_module_selection(module, owner)
            .map(|selection| selection.include)
            .map_err(|span| CodegenError::with_span(
                CodegenErrorKind::InvalidSourceSignature("invalid @cfg on module declaration".into()),
                span,
            ))
    }

    /// Preserve the original declaration while projecting the items available
    /// to this compilation target. Validate every cfg, including those after
    /// an already-false condition, before publishing any selected evidence.
    pub(super) fn selected_impl_items<'a>(
        &self,
        declaration: &'a ImplDecl,
    ) -> CodegenResult<Vec<&'a ImplItem>> {
        self.cfg_evaluator.selected_impl_items(declaration)
            .map(Into::into)
            .map_err(|span| CodegenError::with_span(
                CodegenErrorKind::InvalidSourceSignature("invalid @cfg on implementation item".into()),
                span,
            ))
    }
}
