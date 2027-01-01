//! Opt-in source linking. The declaration-only mount entry still never
//! manufactures an implementation. Keep the actual selected syntax for
//! exactly one compilation and discard it before publishing the image.
use super::{CodegenError, CodegenErrorKind, CodegenResult, ItemFailurePolicy, VbcCodegen};
use crate::module::VbcModule;
use verum_ast::{FileId, FunctionDecl, Item, ItemKind, Module, Span, decl::ImplItemKind};
use verum_common::{List, Map, Set, Text};

pub(super) struct SelectedSources<'a> {
    pub(super) units: Map<FileId, (Text, Module)>,
    pub(super) check: &'a dyn Fn(&mut [Module], verum_ast::cfg::TargetConfig) -> CodegenResult<()>,
}

impl VbcCodegen {
    /// Compile a mounted entry with the source definitions required by the
    /// finalizer. Check the exact selected units before collecting declarations.
    /// Additional roots must use those same checked syntax trees when emitted.
    pub fn compile_mounted_program(
        &mut self,
        entry: &Module,
        path: &str,
        root: &str,
        check: impl Fn(&mut [Module], verum_ast::cfg::TargetConfig) -> CodegenResult<()>,
        extend: impl FnOnce(&mut Self, VbcModule, &Map<FileId, (Text, Module)>) -> CodegenResult<()>,
    ) -> CodegenResult<VbcModule> {
        let mut sources = SelectedSources { units: Map::new(), check: &check };
        let (image, active) =
            self.compile_mounted_entry_retained(entry, path, root, Some(&mut sources))?;
        if !active {
            return Ok(image);
        }
        extend(self, image, &sources.units)?;
        self.link_selected_sources(&sources.units)?;
        drop(sources);
        self.finalize_module()
    }

    fn link_selected_sources(&mut self, sources: &Map<FileId, (Text, Module)>) -> CodegenResult<()> {
        // Deduplicate by exact declaration ID. Cycles terminate when each
        // selected body has been emitted. Do not grow beyond the input graph.
        let bound = self.declared_callable_descriptors.len();
        let mut visited = Set::new();
        // Type slots can be the sole reference to a mounted implementation.
        // Seed them once from the selected declaration graph, in the original
        // ID space shared with the bytecode. The same checked source lookup
        // and visited bound apply to both kinds of edge.
        let mut requested = List::new();
        {
            let emitted: Set<_> = self.functions.iter().map(|f| f.descriptor.id).collect();
            for ty in &self.types {
                let methods = ty.protocols.iter().chain(&ty.blanket_implementations)
                    .flat_map(|row| row.methods.iter().copied());
                for slot in [ty.drop_fn, ty.clone_fn].into_iter().flatten().chain(methods) {
                    let id = crate::module::FunctionId(slot);
                    if slot != u32::MAX && !emitted.contains(&id)
                        && self.declared_callable_descriptors.contains_key(&id)
                    {
                        requested.push(id);
                    }
                }
            }
        }
        loop {
            self.check_source_declaration_error()?;
            self.compile_pending_constants()?;
            self.compile_pending_tls_inits()?;
            self.emit_missing_stub_descriptors_with_callm(true, Some(&mut requested))?;
            requested.as_mut_slice().sort_unstable_by_key(|id| id.0);
            requested.dedup();
            let mut progress = false;
            for id in requested.drain(..) {
                let Some(declaration) = self.declared_callable_descriptors.get(&id) else { continue };
                // Bodyless declarations and any unresolved targets remain
                // subject to the normal, strict forward contract in finalize.
                if !declaration.has_source_body {
                    continue;
                }
                let Some(site) = self.declared_callable_spans.get(&id).copied() else { continue };
                let Some((owner, module)) = sources.get(&site.file_id) else { continue };
                let expected = declaration.source_definition;
                let invalid = || CodegenError::with_span(CodegenErrorKind::InvalidSourceSignature(
                    format!("no unique selected source body for callable {} from {owner}", id.0),
                ), site);
                if !visited.insert(id) || visited.len() > bound || expected.is_none() {
                    return Err(invalid());
                }
                let declared_owner = declaration.origin_module
                    .and_then(|key| self.ctx.strings.get(key.0 as usize));
                if declared_owner.map(|name| name.as_str()) != Some(owner.as_str()) {
                    return Err(invalid());
                }
                let item = self.selected_source_item(module, site)?.ok_or_else(invalid)?;
                let start = self.functions.len();
                let previous = self.ctx.current_source_module.replace(owner.to_string());
                let result = self.compile_item_for_site(item, ItemFailurePolicy::Strict, Some(site));
                self.ctx.current_source_module = previous;
                result.map_err(|error| error.with_context(format!(
                    "loading mounted implementation {}", self.callable_diagnostic_name(id),
                )))?;
                let mut compiled = self.functions[start..].iter().filter(|body| body.descriptor.id == id);
                let body = compiled.next().ok_or_else(invalid)?;
                if compiled.next().is_some() || !body.descriptor.has_source_body
                    || body.descriptor.source_definition != expected
                {
                    return Err(invalid());
                }
                progress = true;
            }
            if !progress {
                return Ok(());
            }
        }
    }

    fn selected_source_item<'a>(&self, module: &'a Module, span: Span) -> CodegenResult<Option<&'a Item>> {
        let mut matched = None;
        for item in &module.items {
            if !self.should_compile_item(item) {
                continue;
            }
            let mut consider = |function: &FunctionDecl| -> CodegenResult<()> {
                if (function.name.span == span || function.span == span) && function.body.is_some()
                    && matched.replace(item).is_some()
                {
                    return Err(CodegenError::with_span(CodegenErrorKind::InvalidSourceSignature(
                        "ambiguous mounted source function".into(),
                    ), span));
                }
                Ok(())
            };
            match &item.kind {
                ItemKind::Function(function) => consider(function)?,
                ItemKind::Impl(implementation) => {
                    for member in self.selected_impl_items(implementation)? {
                        if let ImplItemKind::Function(function) = &member.kind {
                            consider(function)?;
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(matched)
    }
}
