//! Target selection shared by implementation registration and materialization.
use super::{CodegenError, CodegenErrorKind, CodegenResult, VbcCodegen};
use verum_ast::decl::{ImplDecl, ImplItem};

impl VbcCodegen {
    /// Standalone source arrives directly from the parser, unlike a compiler
    /// unit that was selected and expanded before type checking. A generated
    /// implementation has to be present before any body looks it up.
    pub(super) fn prepare_source_items(&self, module: &mut verum_ast::Module) -> CodegenResult<()> {
        crate::source::select_members(&mut module.items, &self.cfg_evaluator)
            .map_err(|span| CodegenError::with_span(
                CodegenErrorKind::InvalidSourceSignature("invalid @cfg in source declaration".into()),
                span,
            ))?;
        crate::source::derives::expand_source_derives(&mut module.items, true)
            .map_err(|error| CodegenError::with_span(
                CodegenErrorKind::InvalidSourceSignature(error.to_string()),
                error.span(),
            ))
    }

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

impl super::MountedSourceFiles<'_> {
    /// Keep the caller's unexpanded header. Member selection removes
    /// disabled module declarations, which still constrain a directory walk.
    pub(super) fn remember_header(&mut self, path: &str, module: &verum_ast::Module) {
        let path = std::path::Path::new(path);
        if path.file_name().is_some_and(|name| name == "mod.vr")
            && let Some(file) = self.filesystem.canonicalize(path)
        {
            self.headers.insert(file.into(), module.clone());
        }
    }

    /// A backing file can be gated by any ancestor's external module
    /// declaration even when the file itself has no attributes. Resolve
    /// from the manifest down before opening any excluded subtree.
    pub(super) fn selected_path(
        &mut self,
        file: &str,
        cfg: &verum_ast::cfg::CfgEvaluator,
    ) -> CodegenResult<bool> {
        use std::path::Path;
        use verum_ast::cfg::SourceModuleSelection;
        let Some(canonical) = self.filesystem.canonicalize(file) else {
            // In-memory project entries need not have a backing path.
            return Ok(true);
        };
        let file = Path::new(&canonical);
        let (Some(root), Some(directory)) = (&self.mount_root, file.parent()) else {
            return Ok(true);
        };
        if !directory.starts_with(root) {
            return Ok(true);
        }
        // Cached decisions belong to this source snapshot and target.
        let mut pending = verum_common::List::new();
        for dir in directory.ancestors() {
            if self.directories.get_borrowed(dir).is_some() {
                break;
            }
            pending.push(dir);
            if dir == root {
                break;
            }
        }
        for dir in pending.into_iter().rev() {
            let mut selection = if let Some(parent) = dir
                .parent()
                .and_then(|path| self.directories.get_borrowed(path))
            {
                let name = dir
                    .file_name()
                    .and_then(|name| name.to_str())
                    .ok_or_else(|| CodegenError::internal("invalid mounted module directory"))?;
                parent.for_child(name)
            } else {
                SourceModuleSelection::unrestricted()
            };
            let header = dir.join("mod.vr");
            if selection.include && self.filesystem.canonicalize(&header).is_some() {
                let path = header
                    .to_str()
                    .ok_or_else(|| CodegenError::internal("invalid mounted module header path"))?;
                if !self.headers.contains_key(&header) {
                    let parsed = self.parse(path)?;
                    self.headers.insert(header.clone(), parsed);
                }
                let parent = self.parent_for(path).unwrap_or_default();
                let source = &self.headers[&header];
                let owner = VbcCodegen::source_file_module_path(&parent, &header, source);
                let local = cfg
                    .source_module_selection(source, &owner)
                    .map_err(|span| {
                        CodegenError::with_span(
                            CodegenErrorKind::InvalidSourceSignature(format!(
                                "invalid @cfg on module declaration in {path}"
                            )),
                            span,
                        )
                    })?;
                selection.intersect(local);
            }
            self.directories.insert(dir.to_owned(), selection);
        }
        let selection = self
            .directories
            .get_borrowed(directory)
            .ok_or_else(|| CodegenError::internal("missing mounted directory selection"))?;
        let stem = file
            .file_stem()
            .and_then(|stem| stem.to_str())
            .ok_or_else(|| CodegenError::internal("invalid mounted source name"))?;
        Ok(selection.include && (stem == "mod" || selection.includes_child(stem)))
    }
}
