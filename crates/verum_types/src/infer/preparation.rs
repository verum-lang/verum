//! Shared declaration ordering for compiler and editor analysis.

use super::TypeChecker;
use crate::TypeError;
use verum_ast::{ItemKind, Module};
use verum_common::{List, Set, Shared, Text};

#[cfg(test)]
#[path = "../../tests/unit/prelude_snapshots.rs"]
mod prelude_snapshots;

fn copy_declaration_source(module: &Module) -> Module {
    #[cfg(test)]
    prelude_snapshots::record_copy(module);
    module.clone()
}

// Nested detail only. The compiler already accounts for the entire declaration
// phase. Keep both clock reads and formatting off the normal execution path.
fn preparation_start() -> Option<std::time::Instant> {
    crate::env_flag_set!("VERUM_TRACE_LOADCOST").then(std::time::Instant::now)
}

fn trace_preparation(start: Option<std::time::Instant>, stage: &str, count: usize) {
    if let Some(start) = start {
        eprintln!(
            "[loadcost]     {stage:<23} {:>8.1} ms (inputs={count})",
            start.elapsed().as_secs_f64() * 1e3
        );
    }
}

impl TypeChecker {
    /// Use the compilation target for item, implementation and body selection.
    pub fn set_cfg_target(&mut self, target: verum_ast::cfg::TargetConfig) {
        self.property_inferrer.set_cfg_target(target.clone());
        self.cfg_evaluator = verum_ast::cfg::CfgEvaluator::with_config(target);
        self.source_type_registration.declaring_type_cache.borrow_mut().clear();
    }

    /// Prepare a source module before checking its bodies with [`Self::check_item`].
    ///
    /// The caller supplies module identity, registry, lazy resolver, builtins and
    /// language/backend policy. This is declaration preparation, not whole-project
    /// verification: callers must also report recovered and deferred diagnostics.
    #[must_use]
    pub fn prepare_module_declarations(&mut self, module: &Module) -> List<TypeError> {
        self.with_prepared_module(module, |_| {})
    }

    /// Run body checks inside the same selected lexical snapshot that supplied their declarations.
    /// The callback runs only after every declaration pass succeeds.
    #[must_use]
    pub fn with_prepared_module(&mut self, module: &Module, bodies: impl FnOnce(&mut Self)) -> List<TypeError> {
        self.with_prepared_source(module, false, bodies)
    }

    #[must_use]
    pub(super) fn prepare_evidence_declarations(
        &mut self, module: &Module, inject_prelude: bool,
    ) -> List<TypeError> {
        self.with_prepared_source(module, inject_prelude, |_| {})
    }

    fn with_prepared_source(
        &mut self, source: &Module, inject_prelude: bool, bodies: impl FnOnce(&mut Self),
    ) -> List<TypeError> {
        let injected = inject_prelude.then(|| {
            let mut module = copy_declaration_source(source);
            verum_ast::prelude::inject_implicit_prelude_mount(&mut module);
            Shared::new(module)
        });
        let module = injected.as_deref().unwrap_or(source);
        self.seed_module_properties(&module.items);
        self.prepare_checked_count_file(module);
        self.register_declared_meta_macros(module);
        let parent = self.current_module_path().clone();
        let mut errors = self.prepare_module_imports(module, parent.as_str());
        // Declaration passes consume the original item sequence. Only the
        // lexical scope is filtered. Share this preparation's owned source
        // exactly when those two views agree. A function or type can carry
        // its cfg on the declaration itself, not on the enclosing item.
        let lexical = injected.as_ref()
            .filter(|ast| ast.items.iter().all(|item| self.cfg_evaluator.should_include_item(item)))
            .cloned()
            .unwrap_or_else(|| self.selected_declarations(module));
        self.with_lexical_declarations(lexical, |checker| {
            errors.extend(checker.prepare_module_types_in_source_scope(module));
            errors.extend(checker.prepare_module_values_in_source_scope(module));
            checker.source_type_registration.prepared_source = checker
                .source_type_registration.local_declarations.last().cloned();
            if errors.is_empty() {
                bodies(checker);
            }
        });
        errors
    }

    /// Check the selected file's top-level items while preserving source order
    /// and isolating successful declaration proofs to this body pass.
    #[must_use]
    pub fn check_prepared_module_bodies(&mut self, module: &Module) -> List<TypeError> {
        use super::callable_properties::applied_source_queue::ModuleConsumptionProofs;
        let proofs = self.source_type_registration.local_declarations.last().map(
            |(owner, lexical)| verum_common::Heap::new(ModuleConsumptionProofs::new(
                owner.clone(),
                lexical.clone(),
                self.module_registry.read().clone(),
            )),
        );
        let previous = std::mem::replace(
            &mut self.source_type_registration.module_consumption_proofs,
            proofs,
        );
        let mut errors = List::new();
        let header = module.file_header_index();
        for (index, item) in module.items.iter().enumerate() {
            if Some(index) == header {
                continue;
            }
            if let Err(error) = self.check_item(item) {
                errors.push(error);
                // A named function restores its body scope on every exit.
                // Other declarations can leave partial module-level bindings.
                if !matches!(&item.kind, ItemKind::Function(_))
                    || self.check_analysis_control().is_err()
                {
                    break;
                }
            }
        }
        self.source_type_registration.module_consumption_proofs = previous;
        errors
    }

    /// Establish inline modules and mounts before resolving local declarations.
    ///
    /// The staged entry points let the compiler retain its stdlib registration and
    /// coherence/profile gates between declaration passes without duplicating them.
    #[must_use]
    pub fn prepare_module_imports(
        &mut self,
        module: &Module,
        inline_parent_path: &str,
    ) -> List<TypeError> {
        let start = preparation_start();
        let header = module.file_header_index();
        for (index, item) in module.items.iter().enumerate() {
            if Some(index) == header { continue; }
            if let ItemKind::Module(decl) = &item.kind {
                self.pre_register_module_public(decl, inline_parent_path);
            }
        }
        let owner = self.current_module_path().clone();
        let mut errors = List::new();
        for item in &module.items {
            if let ItemKind::Mount(decl) = &item.kind {
                // Never hold a registry read guard while resolving an import:
                // lazy loading writes this same registry. Refresh each snapshot
                // so declarations loaded by an earlier mount are visible.
                let registry = self.module_registry().read().clone();
                if let Err(error) = self.process_import(decl, owner.as_str(), &registry) {
                    errors.push(error);
                }
            }
        }
        trace_preparation(start, "prep_imports", module.items.len());
        errors
    }

    /// Resolve forward types, contexts, protocols and implementations, in order.
    #[must_use]
    pub fn prepare_module_types(&mut self, module: &Module) -> List<TypeError> {
        let start = preparation_start();
        let errors = self.with_module_declarations(module, |checker| checker.prepare_module_types_in_source_scope(module));
        trace_preparation(start, "prep_types", module.items.len());
        errors
    }

    /// Keep the exact source and its mounts authoritative while checking a
    /// prepared module's bodies. This also supports unsaved or unregistered
    /// files without publishing them into a shared project registry.
    pub fn with_module_declarations<T>(
        &mut self, module: &Module, prepare: impl FnOnce(&mut Self) -> T,
    ) -> T {
        self.with_lexical_declarations(self.selected_declarations(module), prepare)
    }

    fn with_lexical_declarations<T>(
        &mut self, selected: Shared<Module>, prepare: impl FnOnce(&mut Self) -> T,
    ) -> T {
        self.source_type_registration.local_declarations
            .push((self.current_module_path.clone(), selected));
        let result = prepare(self);
        self.source_type_registration.local_declarations.pop();
        result
    }

    fn selected_declarations(&self, module: &Module) -> Shared<Module> {
        let mut selected = copy_declaration_source(module);
        selected.items.retain(|item| self.cfg_evaluator.should_include_item(item));
        Shared::new(selected)
    }

    fn prepare_module_types_in_source_scope(&mut self, module: &Module) -> List<TypeError> {
        // Only type declarations write type_defs between the two placeholder
        // walks. With none, their difference is empty even when imports left
        // unresolved placeholders. Context and alias scopes are independent.
        let previous_placeholders = if module.items.iter().any(|item| matches!(item.kind, ItemKind::Type(_))) {
            let previous: Set<Text> = self
                .verify_no_placeholders()
                .into_iter()
                .filter_map(|error| match error {
                    TypeError::UnresolvedPlaceholder { name, .. } => Some(name),
                    _ => None,
                })
                .collect();
            self.register_all_type_names(&module.items);
            Some(previous)
        } else {
            None
        };
        // Protocol signatures may require contexts declared later in the file.
        // Establish only their declared identities here; full method contracts
        // are elaborated below after nominal type definitions are available.
        for item in &module.items {
            if let ItemKind::Context(decl) = &item.kind {
                self.context_resolver.register_protocol_as_context(decl.name.name.clone());
            }
        }
        self.set_alias_scope_from_items(&module.items);
        let mut errors = List::new();
        if let Some(previous_placeholders) = previous_placeholders {
            let mut resolution_stack = List::new();
            for item in &module.items {
                if let ItemKind::Type(decl) = &item.kind {
                    if let Err(error) = self.resolve_type_definition(decl, &mut resolution_stack) {
                        errors.push(error);
                    }
                }
            }
            errors.extend(self.verify_no_placeholders().into_iter().filter(|error| {
                !matches!(error, TypeError::UnresolvedPlaceholder { name, .. }
                    if previous_placeholders.contains(name))
            }));
        }
        for item in &module.items {
            if let ItemKind::Context(decl) = &item.kind {
                self.register_stdlib_context_full(decl.name.name.clone(), decl.clone());
            }
        }
        for item in &module.items {
            if let ItemKind::Protocol(decl) = &item.kind {
                if let Err(error) = self.register_protocol_decl_item(decl) {
                    errors.push(error);
                }
            }
        }
        for item in &module.items {
            if let ItemKind::Impl(decl) = &item.kind {
                if let Err(error) = self.register_impl_block(decl) {
                    errors.push(error);
                }
            }
        }
        errors
    }

    /// Preload implementations in declaration scope using the same target as lazy imports.
    /// Each defining module checks its complete set of bodies during source admission.
    pub fn prepare_source_library_implementations(
        &mut self,
        modules: &[(Text, std::sync::Arc<Module>)],
    ) {
        let start = preparation_start();
        for (owner, module) in modules {
            // Projected archive modules have exports but no source items.
            // An observing registry still records the defining scope lookup.
            if module.items.is_empty() && !self.module_registry.read().has_observations() {
                continue;
            }
            self.with_source_signature_scope(owner, |checker| {
                for item in &module.items {
                    if let ItemKind::Impl(declaration) = &item.kind
                        && checker.cfg_evaluator.should_include_item(item)
                        && let Err(error) = checker.register_impl_block(declaration)
                    {
                        tracing::debug!(%owner, %error, "Could not preload implementation");
                    }
                }
            });
        }
        trace_preparation(start, "prep_library_impls", modules.len());
    }

    /// Register callable and module storage signatures before checking bodies.
    #[must_use]
    pub fn prepare_module_values(&mut self, module: &Module) -> List<TypeError> {
        let start = preparation_start();
        let errors = self.with_module_declarations(module, |checker| checker.prepare_module_values_in_source_scope(module));
        trace_preparation(start, "prep_values", module.items.len());
        errors
    }

    /// The project and imported-file paths handle storage and externs separately.
    #[must_use]
    pub fn register_module_functions(&mut self, module: &Module) -> List<TypeError> {
        self.register_source_signatures(module, false)
    }

    /// Check every body, even after a declaration error. Fold a repeated
    /// failure only against declarations already reported in this analysis.
    /// Standalone body checks and other source locations remain independent.
    #[must_use]
    pub fn body_diagnostic(
        &mut self,
        item: &verum_ast::Item,
        declarations: &[TypeError],
    ) -> Option<TypeError> {
        let error = self.check_item(item).err()?;
        // Checking an implementation replays conformance registration before
        // its method bodies. Preserve rejection, but report the same registration
        // failure once. Never merge unrelated spans, messages or generated sites.
        if let (ItemKind::Impl(_), TypeError::OtherWithCodeSpanned { code, msg, span }) =
            (&item.kind, &error)
            && !span.is_dummy() && span.start < span.end
            && declarations.iter().any(|prior| matches!(prior,
                TypeError::OtherWithCodeSpanned { code: previous, msg: text, span: at }
                    if code == previous && msg == text && span == at
            ))
        {
            return None;
        }
        if let TypeError::TypeArgumentCount(application) = &error
            && !application.span.is_dummy()
            && application.span.start < application.span.end
            && declarations.iter().any(|prior| {
                matches!(prior, TypeError::TypeArgumentCount(first) if first == application)
            })
        {
            return None;
        }
        if let (ItemKind::Function(function), TypeError::UndefinedContext { name, span }) =
            (&item.kind, &error)
            && !function.contexts.is_empty()
            && declarations.iter().any(|previous| matches!(previous,
                TypeError::UndefinedContext { name: prior, span: at } if prior == name && at == span
            ))
        {
            return None;
        }
        if let TypeError::TypeNotFound { name, span } = &error
            && span.start < span.end
            && (declarations.iter().any(|previous| matches!(previous,
                TypeError::TypeNotFound { name: prior, span: at } if prior == name && at == span
            )) || self.deferred_soundness_errors.iter().any(|previous| matches!(previous,
                TypeError::TypeNotFound { name: prior, span: at } if prior == name && at == span
            )))
        {
            return None;
        }
        Some(error)
    }

    fn register_source_signatures(&mut self, module: &Module, include_axioms: bool) -> List<TypeError> {
        let mut errors = List::new();
        for item in &module.items {
            let result = match &item.kind {
                ItemKind::Function(decl) => self.register_function_signature(decl),
                ItemKind::Axiom(decl) if include_axioms && self.cfg_evaluator.should_include_item(item) => {
                    self.register_axiom_signature(decl)
                }
                _ => continue,
            };
            if let Err(error) = result {
                errors.push(error);
            }
        }
        errors
    }

    fn prepare_module_values_in_source_scope(&mut self, module: &Module) -> List<TypeError> {
        let mut errors = self.register_source_signatures(module, true);
        for item in &module.items {
            if let ItemKind::ExternBlock(block) = &item.kind {
                for decl in &block.functions {
                    if let Err(error) = self.register_function_signature(decl) {
                        errors.push(error);
                    }
                }
            }
        }
        self.pre_register_module_storage(module);
        errors
    }

    /// Publish forward references to module storage. Body checking validates
    /// each initializer and reports declarations whose type fails to resolve.
    pub fn pre_register_module_storage(&mut self, module: &Module) {
        for item in &module.items {
            if !self.cfg_evaluator.should_include_item(item) { continue; }
            match &item.kind {
                ItemKind::Const(decl) => self.pre_register_const(decl),
                ItemKind::Static(decl) => {
                    if let Ok(ty) = self.declared_type(&decl.ty) {
                        self.pre_register_static(&decl.name.name, ty);
                    }
                }
                _ => (),
            }
        }
    }
}
