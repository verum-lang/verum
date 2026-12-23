//! Phase 4b: Context System Validation
//!
//! Validates the context system usage across the codebase:
//! - All contexts used in function bodies are declared in `using [...]` clause
//! - All required contexts are provided before use in scope
//! - Context types match declarations
//! - No uninstantiated contexts accessed
//!
//! ## Validation Rules
//!
//! 1. **Explicit Declaration Rule**: Every context used in a function body must be
//!  declared in the function's `using` clause.
//!
//! 2. **Provision Rule**: All contexts must be provided via `provide` statements
//!  before they can be accessed in the function body.
//!
//! 3. **Type Matching Rule**: The type of the provided value must match the
//!  context declaration's expected type.
//!
//! 4. **No Auto-Provision Rule**: Contexts are NEVER automatically provided.
//!  The `@std` attribute only enables context groups, not auto-provision.
//!
//! ## Implementation Features
//!
//! This phase implements complete validation with the following capabilities:
//!
//! ### 1. ContextUsageChecker (Enhanced)
//! - Walks function body AST to find all context method calls
//! - Verifies each context is declared in function's `using` clause
//! - Tracks context provision statements (`provide Context = value`)
//! - Supports block-scoped context tracking with scope stack
//! - Reports precise errors with span information
//!
//! ### 2. ContextProvisionChecker (Integrated)
//! - Tracks `provide` statements in scope with stack-based scoping
//! - Verifies contexts are provided before any method call
//! - Handles nested block scopes (if-else, match arms, blocks)
//! - Detects duplicate provision in same scope
//! - Supports lexical scoping where inner scopes inherit outer provisions
//!
//! ### 3. ContextTypeChecker (Framework)
//! - Builds registry of context declarations for type validation
//! - Framework in place for verifying provided values implement context interfaces
//! - Validates async/sync context compatibility
//! - Extensible for future type system integration
//!
//! ### 4. Error Diagnostics (Complete)
//! - Clear error messages with precise span information
//! - Context-specific suggestions based on error kind:
//!  - **UndeclaredContext**: Suggests adding to `using` clause with example
//!  - **UnprovidedContext**: Suggests adding `provide` statement with example
//!  - **DuplicateProvision**: Suggests removing duplicate
//!  - **TypeMismatch**: Suggests implementing context interface
//! - References to spec sections for semantic honesty principle
//! - Warnings for unused declared contexts
//! - Warnings for provided but undeclared contexts
//!
//! ### 5. Block-Scoped Tracking
//! - Stack-based scope management for nested blocks
//! - Automatic scope entry/exit for:
//!  - Block expressions
//!  - If-else branches
//!  - Match arms
//!  - Function bodies
//! - Provisions in inner scopes don't leak to outer scopes
//! - Outer provisions remain available in inner scopes
//!
//! ## Example Valid Code
//!
//! ```verum
//! fn process_data(id: Int)
//!  using [Database, Logger]
//! {
//!  provide Database = PostgresDb::new("localhost")
//!  provide Logger = ConsoleLogger::new()
//!
//!  // Now can use Database and Logger
//!  let user = Database.find_user(id)
//!  Logger.info("User loaded")
//! }
//! ```
//!
//! ## Example Invalid Code
//!
//! ```verum
//! fn process_data(id: Int)
//!  // ERROR: Database used but not declared
//! {
//!  let user = Database.find_user(id) // ERROR: context not provided
//! }
//! ```
//!
//! ## Example Block Scoping
//!
//! ```verum
//! fn example() using [Logger, Database] {
//!  provide Logger = ConsoleLogger::new()
//!
//!  if condition {
//!  provide Database = PgDb::new() // Scoped to this block
//!  Database.query("...") // OK - provided in this scope
//!  }
//!
//!  // Database.query("...") // ERROR: not provided in this scope
//! }
//! ```
//!
//! Context system validation: verifies `using [Context]` declarations,
//! `provide` statements, and context group resolution. Ensures all required
//! contexts are provided at call sites (~5-30ns runtime overhead per access).

use anyhow::Result;
use std::collections::{HashMap, HashSet};
use std::time::Instant;
use verum_ast::decl::{FunctionBody, FunctionDecl, ImplDecl, Item, ItemKind};
use verum_ast::stmt::StmtKind;
use verum_ast::visitor::{Visitor, walk_expr, walk_stmt};
use verum_ast::{Expr, ExprKind, Module, Stmt};
use verum_common::{List, Set, Text};
use verum_diagnostics::{Diagnostic, DiagnosticBuilder, Severity};
use verum_types::di::{ContextGroup, ContextGroupRegistry, ContextRef};

use super::{CompilationPhase, PhaseData, PhaseInput, PhaseMetrics, PhaseOutput};

#[path = "context_imports.rs"]
mod imports;
#[path = "context_methods.rs"]
mod methods;

fn context_name(item: &Item, exported: bool) -> Option<&Text> {
    use verum_ast::decl::{TypeDeclBody, Visibility};
    let (name, visibility) = match &item.kind {
        ItemKind::Context(c) => (&c.name, &c.visibility),
        ItemKind::Protocol(p) if p.is_context => (&p.name, &p.visibility),
        ItemKind::Type(t) if matches!(&t.body, TypeDeclBody::Protocol(p) if p.is_context) =>
            (&t.name, &t.visibility),
        _ => return None,
    };
    (!exported || *visibility == Visibility::Public).then_some(&name.name)
}

/// Context validation phase
///
/// This phase validates that all context system usage is correct:
/// - Declared contexts in `using` clauses
/// - Provided contexts in `provide` statements
/// - Context accesses match declarations
/// - Context groups are expanded to their constituent contexts
pub struct ContextValidationPhase {
    /// Whether to allow undefined contexts (for partial compilation)
    allow_undefined: bool,
    context_bindings: verum_common::Map<Text, Text>,
    forwarded: verum_common::Map<Text, Set<Text>>,
    mounted_methods: methods::Mounted,
}

impl ContextValidationPhase {
    /// Create a new context validation phase
    pub fn new() -> Self {
        Self {
            allow_undefined: false,
            context_bindings: verum_common::Map::new(),
            forwarded: verum_common::Map::new(),
            mounted_methods: methods::Mounted::new(),
        }
    }

    /// Create a context validation phase that allows undefined contexts
    pub fn with_undefined_allowed() -> Self {
        Self {
            allow_undefined: true,
            context_bindings: verum_common::Map::new(),
            forwarded: verum_common::Map::new(),
            mounted_methods: methods::Mounted::new(),
        }
    }

    /// Build a context group registry from a module
    ///
    /// Collects all context group declarations in the module and builds
    /// a registry for resolving group names to their constituent contexts.
    fn build_context_group_registry(&self, module: &Module) -> ContextGroupRegistry {
        let mut registry = ContextGroupRegistry::new();

        for item in &module.items {
            if let ItemKind::ContextGroup(group_decl) = &item.kind {
                // Convert AST context group declaration to DI ContextGroup
                let contexts: List<ContextRef> = group_decl
                    .contexts
                    .iter()
                    .map(|ctx| {
                        // Extract context name from the requirement's path
                        use verum_ast::ty::PathSegment;
                        let name = ctx
                            .path
                            .segments
                            .first()
                            .map(|seg| match seg {
                                PathSegment::Name(ident) => ident.name.to_string(),
                                PathSegment::SelfValue => "self".to_string(),
                                PathSegment::Super => "super".to_string(),
                                PathSegment::Cog => "cog".to_string(),
                                PathSegment::Relative => ".".to_string(),
                            })
                            .unwrap_or_else(|| "unknown".to_string());
                        let prefix = if ctx.is_negative { "!" } else { "" };
                        // Create a ContextRef with the context name
                        // TypeId is not used in expansion, so we use a placeholder
                        ContextRef::new(
                            format!("{}{}", prefix, name).into(),
                            std::any::TypeId::of::<()>(),
                        )
                    })
                    .collect();

                let group = ContextGroup::new(group_decl.name.name.clone().into(), contexts);

                // Register the group (ignore errors - duplicates will be caught in validation)
                let _ = registry.register(group);
            }
        }

        registry
    }

    /// Validate contexts in a module
    /// Public entry point for context validation from the pipeline.
    pub fn validate_module_public(
        &self,
        module: &Module,
    ) -> Result<List<Diagnostic>, List<Diagnostic>> {
        self.validate_module(module, None)
    }

    pub(crate) fn validate_module(
        &self,
        module: &Module,
        targets: Option<&verum_types::TypeRegistry>,
    ) -> Result<List<Diagnostic>, List<Diagnostic>> {
        let mut warnings = List::new();
        let mut errors = List::new();

        // Build context group registry for this module
        let context_registry = self.build_context_group_registry(module);

        // Build context declaration registry for type checking
        let mut context_decls: Set<_> = self.context_bindings.keys().cloned().collect();
        context_decls.extend(module.items.iter().filter_map(|item| {
            context_name(item, false).cloned()
        }));

        // Build function → required contexts map for transitive negative checking.
        // This allows checking that calling a function which requires context X
        // from a function that excludes context X is a compile-time error.
        let function_contexts =
            std::sync::Arc::new(self.build_function_contexts_map(module, &context_registry));
        let methods = methods::index(module, targets, &self.context_bindings);

        // VERUM_TRACE_CTXVALID=1 — the phase's own account of itself.
        // Written because every layer below it looked correct while the
        // guarantee held for no program: knowing the phase RAN, and with
        // what map, separates "not reached" from "reached and empty".
        if std::env::var_os("VERUM_TRACE_CTXVALID").is_some() {
            eprintln!(
                "[ctxvalid] items={} fn_contexts={} decls={}",
                module.items.len(),
                function_contexts.len(),
                context_decls.len()
            );
            for (name, ctxs) in function_contexts.iter() {
                eprintln!("[ctxvalid]   fn {name} requires {ctxs:?}");
            }
        }

        for item in &module.items {
            match self.validate_item_with_context_info(
                item,
                &context_registry,
                &context_decls,
                &function_contexts,
                &methods,
            ) {
                Ok(item_warnings) => warnings.extend(item_warnings),
                Err(item_errors) => errors.extend(item_errors),
            }
        }

        // MODULE-LEVEL ALIAS CONSISTENCY (T1073).
        //
        // `verum_types::validate_module_aliases` — its own doc calls
        // itself "the entry point for module-level alias validation" —
        // had exactly one reference in the tree: the `pub use` that
        // re-exports it. Nothing entered it, so the rule it carries was
        // written, tested, and never asked.
        //
        // The rule is deliberate, not abandoned: its error type carries
        // `first_function` and `second_function`, fields that mean
        // nothing except across functions, and
        // `context_check_tests.rs` asserts exactly that shape — alias
        // `primary` bound to `Database` in `migrate` and to `Cache` in
        // `verify`, one error naming both.
        //
        // Measured before wiring: within ONE function a duplicate alias
        // is caught ("Duplicate context alias 'x'"); ACROSS functions it
        // was not, and the same alias for the SAME context stayed legal,
        // which is the distinction the rule draws.
        let module_fns: Vec<verum_ast::decl::FunctionDecl> = module
            .items
            .iter()
            .filter_map(|item| match &item.kind {
                verum_ast::ItemKind::Function(f) => Some((*f).clone()),
                _ => None,
            })
            .collect();
        if let Err(e) = verum_types::validate_module_aliases(&module_fns) {
            errors.push(
                DiagnosticBuilder::error()
                    .code("E612")
                    .message(e.to_string())
                    .build(),
            );
        }

        // Computational property inference — infer Pure/IO/Mutates/Async/etc.
        // bottom-up through call graph. Used for pure fn validation.
        let inferred = InferredProperties::infer(module);
        self.validate_purity_with_properties(module, &inferred, &mut warnings, &mut errors);

        // P1-5: DI type checking for @injectable/@inject
        self.validate_di_types(module, &mut warnings, &mut errors);

        if !errors.is_empty() {
            return Err(errors);
        }

        Ok(warnings)
    }

    /// P1-5: Validate @injectable/@inject using DITypeChecker.
    /// Validate `pure fn` declarations against inferred computational properties.
    /// A function declared `pure` must have no IO, Mutates, Spawns, FFI, etc.
    fn validate_purity_with_properties(
        &self,
        module: &Module,
        inferred: &InferredProperties,
        _warnings: &mut List<Diagnostic>,
        errors: &mut List<Diagnostic>,
    ) {
        for item in &module.items {
            if let ItemKind::Function(func) = &item.kind {
                if func.is_pure {
                    let name = func.name.to_string();
                    if let Some(props) = inferred.get(&name) {
                        if !props.is_pure() {
                            // Pure function has inferred impure properties
                            let impure_list: Vec<String> = props
                                .iter()
                                .filter(|p| !matches!(p, ComputationalProperty::Pure))
                                .map(|p| format!("{:?}", p))
                                .collect();
                            errors.push(
                                DiagnosticBuilder::new(Severity::Error)
                                    .message(format!(
                                        "Function '{}' declared `pure` but has impure properties: {}",
                                        name, impure_list.join(", ")
                                    ))
                                    .span(super::ast_span_to_diagnostic_span(func.span, None))
                                    .help("Remove `pure` modifier, or eliminate impure operations from the function body")
                                    .add_note("Pure functions cannot: perform I/O, mutate state, spawn tasks, call FFI, or throw exceptions")
                                    .build(),
                            );
                        }
                    }
                }
            }
        }
    }

    fn validate_di_types(
        &self,
        module: &Module,
        warnings: &mut List<Diagnostic>,
        errors: &mut List<Diagnostic>,
    ) {
        use verum_types::dependency_injection::{DITypeChecker, DependencyRef};
        let mut checker = DITypeChecker::new();
        let mut found = false;
        // Track injectable type names for field scanning
        let mut injectable_type_names: HashSet<String> = HashSet::new();
        for item in &module.items {
            if let ItemKind::Type(td) = &item.kind {
                // Same owner mismatch the FFI collector had: the parser puts
                // a type declaration's attributes on `TypeDecl.attributes`
                // (decl.rs:2619 `TypeDecl { … attributes: attrs … }`), not on
                // the enclosing `Item`, so reading only `item.attributes`
                // finds nothing for `@injectable` — 46 uses across core/ and
                // vcs/. Read both owners.
                for attr in item.attributes.iter().chain(td.attributes.iter()) {
                    if attr.name.as_str() == "injectable" {
                        found = true;
                        let scope = self.extract_di_scope(attr);
                        let _ =
                            checker.register_injectable(td.name.name.as_str(), scope, item.span);
                        injectable_type_names.insert(td.name.name.as_str().to_string());
                    }
                }
            }
        }
        if !found {
            return;
        }
        for item in &module.items {
            if let ItemKind::Impl(impl_decl) = &item.kind {
                let tname = match &impl_decl.kind {
                    verum_ast::decl::ImplKind::Inherent(ty) => {
                        if let verum_ast::ty::TypeKind::Path(p) = &ty.kind {
                            p.as_ident()
                                .map(|i| i.as_str().to_string())
                                .unwrap_or_default()
                        } else {
                            String::new()
                        }
                    }
                    verum_ast::decl::ImplKind::Protocol { for_type, .. } => {
                        if let verum_ast::ty::TypeKind::Path(p) = &for_type.kind {
                            p.as_ident()
                                .map(|i| i.as_str().to_string())
                                .unwrap_or_default()
                        } else {
                            String::new()
                        }
                    }
                };
                for ii in &impl_decl.items {
                    if let verum_ast::decl::ImplItemKind::Function(f) = &ii.kind {
                        if ii.attributes.iter().any(|a| a.name.as_str() == "inject") {
                            let deps: verum_common::List<DependencyRef> = f
                                .params
                                .iter()
                                .filter_map(|p| {
                                    if let verum_ast::decl::FunctionParamKind::Regular {
                                        ty, ..
                                    } = &p.kind
                                    {
                                        Some(DependencyRef::Direct {
                                            type_name: verum_common::Text::from(format!(
                                                "{:?}",
                                                ty
                                            )),
                                        })
                                    } else {
                                        None
                                    }
                                })
                                .collect();
                            let _ = checker.register_constructor(
                                tname.as_str(),
                                f.name.as_str(),
                                deps,
                                f.span,
                            );
                        }
                    }
                }
            }
        }
        if let Err(e) = checker.check_all() {
            warnings.push(
                DiagnosticBuilder::new(Severity::Warning)
                    .message(format!("DI: {}", e))
                    .build(),
            );
        }

        // Phase 6: Scope thread-safety validation
        // Scan record fields of injectable types for known non-Send/non-Sync types
        let non_send_fields = self.collect_non_send_fields(module, &injectable_type_names);
        if let Err(e) = checker.validate_scope_thread_safety(&non_send_fields) {
            errors.push(
                DiagnosticBuilder::new(Severity::Error)
                    .message(format!("{}", e))
                    .help("Singleton-scoped injectables are shared across threads and must be Send + Sync")
                    .build(),
            );
        }
    }

    /// Known types that are NOT Send or Sync — structural thread-safety check.
    /// These types produce hard errors when found in Singleton-scoped injectables.
    const NON_SEND_SYNC_TYPES: &'static [&'static str] =
        &["RawPtr", "Cell", "RefCell", "UnsafeCell", "Rc"];

    /// Collect non-Send/Sync field type names for injectable types.
    fn collect_non_send_fields(
        &self,
        module: &Module,
        injectable_names: &HashSet<String>,
    ) -> verum_common::Map<verum_common::Text, verum_common::List<verum_common::Text>> {
        let mut result = verum_common::Map::new();
        for item in &module.items {
            if let ItemKind::Type(td) = &item.kind {
                let name = td.name.name.as_str().to_string();
                if !injectable_names.contains(&name) {
                    continue;
                }
                let mut bad_fields = verum_common::List::new();
                if let verum_ast::decl::TypeDeclBody::Record(fields) = &td.body {
                    for field in fields.iter() {
                        if let Some(non_send) = self.extract_non_send_type_name(&field.ty) {
                            bad_fields.push(verum_common::Text::from(format!(
                                "{}: {}",
                                field.name.as_str(),
                                non_send
                            )));
                        }
                    }
                }
                if !bad_fields.is_empty() {
                    result.insert(verum_common::Text::from(name), bad_fields);
                }
            }
        }
        result
    }

    /// Extract a non-Send/Sync type name from a field type, if present.
    fn extract_non_send_type_name(&self, ty: &verum_ast::ty::Type) -> Option<String> {
        match &ty.kind {
            verum_ast::ty::TypeKind::Path(path) => {
                if let Some(seg) = path.segments.last() {
                    let name = match seg {
                        verum_ast::ty::PathSegment::Name(ident) => ident.name.as_str(),
                        _ => return None,
                    };
                    if Self::NON_SEND_SYNC_TYPES.contains(&name) {
                        return Some(name.to_string());
                    }
                }
                None
            }
            verum_ast::ty::TypeKind::Generic { base, args } => {
                // Check the base type (e.g., Rc<T> -> Rc is non-Send)
                if let Some(non_send) = self.extract_non_send_type_name(base) {
                    return Some(non_send);
                }
                // Check type arguments (e.g., List<Cell<Int>> -> Cell is non-Send)
                for arg in args.iter() {
                    if let verum_ast::ty::GenericArg::Type(inner_ty) = arg {
                        if let Some(non_send) = self.extract_non_send_type_name(inner_ty) {
                            return Some(non_send);
                        }
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn extract_di_scope(
        &self,
        attr: &verum_ast::attr::Attribute,
    ) -> verum_types::dependency_injection::Scope {
        use verum_types::dependency_injection::Scope as S;
        if let verum_common::Maybe::Some(ref args) = attr.args {
            for arg in args.iter() {
                if let verum_ast::expr::ExprKind::Field { expr: obj, field } = &arg.kind {
                    if let verum_ast::expr::ExprKind::Path(p) = &obj.kind {
                        if p.as_ident().map(|i| i.as_str()) == Some("Scope") {
                            return match field.as_str() {
                                "Singleton" => S::Singleton,
                                "Request" => S::Request,
                                _ => S::Transient,
                            };
                        }
                    }
                }
            }
        }
        S::Transient
    }

    /// Build a map of function_name → required positive contexts.
    /// Used for transitive negative context verification.
    fn build_function_contexts_map(
        &self,
        module: &Module,
        registry: &ContextGroupRegistry,
    ) -> HashMap<String, HashSet<String>> {
        let mut map = HashMap::new();
        for item in &module.items {
            if let ItemKind::Function(func) = &item.kind {
                let mut contexts = HashSet::new();
                for ctx in &func.contexts {
                    if ctx.is_negative {
                        continue;
                    }
                    // Skip conditional contexts whose condition is false
                    if let verum_common::Maybe::Some(ref cond) = ctx.condition {
                        if !evaluate_compile_time_condition(cond) {
                            continue;
                        }
                    }
                    let name = ctx
                        .path
                        .segments
                        .last()
                        .and_then(|seg| match seg {
                            verum_ast::ty::PathSegment::Name(ident) => Some(ident.name.to_string()),
                            _ => None,
                        })
                        .unwrap_or_default();
                    if name.is_empty() {
                        continue;
                    }
                    // Expand groups
                    if registry.has_group(&name) {
                        if let Ok(expanded) = registry.expand(&name) {
                            for ctx_ref in expanded.iter() {
                                // A group member can be NEGATIVE:
                                // `using Pure = [!IO, !Random]` says the
                                // function uses neither. The check three
                                // lines up does this for a context
                                // written inline (`using [!IO]`); the
                                // expansion path dropped the negation and
                                // recorded `IO` as REQUIRED, so a caller
                                // of a `using Pure` function was told
                                // "context `IO` used but not declared"
                                // (T0991). `ContextRef` has carried
                                // `is_negative` all along.
                                if ctx_ref.is_negative {
                                    continue;
                                }
                                contexts.insert(ctx_ref.name.to_string());
                            }
                        }
                    } else {
                        contexts.insert(name);
                    }
                }
                if !contexts.is_empty() {
                    map.insert(func.name.to_string(), contexts);
                }
            }
        }
        map
    }

    /// Validate contexts in an item with context information
    fn validate_item_with_context_info(
        &self,
        item: &Item,
        registry: &ContextGroupRegistry,
        context_decls: &Set<Text>,
        function_contexts: &std::sync::Arc<HashMap<String, HashSet<String>>>,
        methods: &methods::Index<'_>,
    ) -> Result<List<Diagnostic>, List<Diagnostic>> {
        match &item.kind {
            ItemKind::Function(func) => self.validate_function_with_context_info(
                func,
                registry,
                context_decls,
                function_contexts,
                methods,
                None,
            ),
            ItemKind::Impl(impl_decl) => self.validate_impl_with_context_info(
                impl_decl,
                registry,
                context_decls,
                function_contexts,
                methods,
            ),
            _ => Ok(List::new()),
        }
    }

    /// Validate contexts in a function with context information
    fn validate_function_with_context_info(
        &self,
        func: &FunctionDecl,
        registry: &ContextGroupRegistry,
        context_decls: &Set<Text>,
        function_contexts: &std::sync::Arc<HashMap<String, HashSet<String>>>,
        methods: &methods::Index<'_>,
        owner: Option<&ImplDecl>,
    ) -> Result<List<Diagnostic>, List<Diagnostic>> {
        tracing::debug!("Validating contexts in function: {}", func.name);

        let mut warnings = List::new();
        let mut errors = List::new();

        // Skip validation for functions without bodies (e.g., extern functions)
        let body = match &func.body {
            Some(body) => body,
            None => return Ok(warnings),
        };

        // Extract and expand declared contexts from using clause
        // Separate positive (required) and negative (excluded) context constraints
        let mut declared_contexts: HashSet<String> = HashSet::new();
        let mut excluded_contexts: HashSet<String> = HashSet::new();
        // MODULE-USING-DESUGAR-1 (T0229): requirements folded in from a
        // module-level `using [...]` keep the module clause's span, which
        // lies outside the function's own span. They apply to every
        // function by design, so a function that happens not to touch one
        // must not draw the per-function "declared but never used" warning
        // (its help text — "remove it from the 'using' clause" — would
        // point at a clause the function does not have).
        let mut module_inherited: HashSet<String> = HashSet::new();

        // `pure fn` implies exclusion of all impure computational properties.
        // Grammar (line 551): "pure - Compiler-verified no side effects"
        // A pure function cannot: mutate external state, perform I/O, call impure functions.
        // This is enforced via the transitive negative context checking system.
        if func.is_pure {
            for impure in &[
                "IO",
                "Mutates",
                "WritesExternal",
                "ReadsExternal",
                "Spawns",
                "FFI",
            ] {
                excluded_contexts.insert(impure.to_string());
            }
        }

        for ctx in &func.contexts {
            // Extract the last segment of the path as the context name
            let context_name = ctx
                .path
                .segments
                .last()
                .and_then(|seg| match seg {
                    verum_ast::ty::PathSegment::Name(ident) => Some(ident.name.to_string()),
                    _ => None,
                })
                .unwrap_or_else(|| String::new());

            if context_name.is_empty() {
                continue;
            }

            if ctx.span.start < func.span.start || ctx.span.end > func.span.end {
                module_inherited.insert(context_name.clone());
            }

            // Conditional context: skip if compile-time condition evaluates to false.
            // Grammar: conditional_context = context_path [context_alias] 'if' compile_time_condition
            if let verum_common::Maybe::Some(ref condition_expr) = ctx.condition {
                if !evaluate_compile_time_condition(condition_expr) {
                    tracing::debug!(
                        "Skipping conditional context '{}' in function '{}' — condition false",
                        context_name,
                        func.name
                    );
                    continue;
                }
            }

            // Check for conflicting requirements (same context both required and excluded)
            let already_excluded = excluded_contexts.contains(&context_name);
            let already_required = declared_contexts.contains(&context_name);

            if ctx.is_negative && already_required {
                // Context is both required and excluded - conflict
                let diag = DiagnosticBuilder::error()
                    .message(format!(
                        "Context '{}' cannot be both required and excluded in function '{}'",
                        context_name, func.name
                    ))
                    .span(super::ast_span_to_diagnostic_span(ctx.span, None))
                    .help("Remove either the positive or negative constraint")
                    .add_note("A context cannot be both `using [Context]` and `using [!Context]`")
                    .build();
                errors.push(diag);
                continue;
            }

            if !ctx.is_negative && already_excluded {
                // Context is both required and excluded - conflict
                let diag = DiagnosticBuilder::error()
                    .message(format!(
                        "Context '{}' cannot be both required and excluded in function '{}'",
                        context_name, func.name
                    ))
                    .span(super::ast_span_to_diagnostic_span(ctx.span, None))
                    .help("Remove either the positive or negative constraint")
                    .add_note("A context cannot be both `using [Context]` and `using [!Context]`")
                    .build();
                errors.push(diag);
                continue;
            }

            // Handle negative (excluded) contexts
            if ctx.is_negative {
                excluded_contexts.insert(context_name);
                continue;
            }

            // Check if this is a context group
            if registry.has_group(&context_name) {
                // Expand the context group to individual contexts
                match registry.expand(&context_name) {
                    Ok(requirement) => {
                        // Add all contexts from the group to declared_contexts
                        for ctx_ref in requirement.iter() {
                            declared_contexts.insert(ctx_ref.name.to_string());
                        }
                        tracing::debug!(
                            "Expanded context group '{}' in function '{}' to {} contexts",
                            context_name,
                            func.name,
                            requirement.len()
                        );
                    }
                    Err(e) => {
                        // Error expanding group - report it
                        let diag = DiagnosticBuilder::error()
                            .message(format!(
                                "Failed to expand context group '{}': {}",
                                context_name, e
                            ))
                            .span(super::ast_span_to_diagnostic_span(ctx.span, None))
                            .build();
                        errors.push(diag);
                    }
                }
            } else {
                // Regular context - add directly
                declared_contexts.insert(context_name.clone());

                // P2-8: Context type existence check
                // Verify the context name matches a declared context type in the module.
                if !self.allow_undefined && !context_decls.contains(&Text::from(context_name.as_str())) {
                    warnings.push(
                        DiagnosticBuilder::new(Severity::Warning)
                            .message(format!(
                                "Context '{}' in function '{}' has no matching context declaration",
                                context_name, func.name
                            ))
                            .span(super::ast_span_to_diagnostic_span(ctx.span, None))
                            .help(format!(
                                "Declare it: context {} {{ fn method(&self) -> T; }}",
                                context_name
                            ))
                            .build(),
                    );
                }
            }
        }

        // Track provided contexts in scope (with transitive negative checking)
        let mut context_validator = ContextUsageValidator::new(
            Text::from(func.name.as_str()),
            declared_contexts.clone(),
            excluded_contexts,
            self.allow_undefined,
        )
        .with_function_contexts(function_contexts.clone());

        // Walk the function body to validate context usage
        match body {
            FunctionBody::Block(block) => {
                // The validator and unused-context collector must see the
                // same tail, including calls in expression-only functions.
                context_validator.visit_block(block);
            }
            FunctionBody::Expr(expr) => {
                context_validator.visit_expr(expr);
            }
        }

        // Check for declared but unused contexts (warning)
        let mut used_contexts = context_validator.find_used_contexts(func, body, &self.forwarded);
        if !(methods.is_empty() && self.mounted_methods.is_empty())
            && !declared_contexts.is_subset(&used_contexts)
        {
            let passed = methods::forwarded(methods, &self.mounted_methods, func, owner, body);
            used_contexts.extend(
                imports::positive_contexts(func)
                    .filter(|name| passed.contains(name))
                    .map(Text::to_string),
            );
        }

        // Collect errors and warnings from validator
        for error in context_validator.errors {
            let mut diag_builder = DiagnosticBuilder::error()
                .message(error.message.clone())
                .span(super::ast_span_to_diagnostic_span(error.span, None));

            // Add specific help based on error kind
            match error.kind {
                ContextErrorKind::UndeclaredContext => {
                    diag_builder = diag_builder
                        .help(format!(
                            "Add '{}' to the function's 'using' clause",
                            error.context_name
                        ))
                        .help(format!(
                            "Example: fn {}() using [{}] {{ ... }}",
                            func.name, error.context_name
                        ))
                        .add_note("Context system follows semantic honesty: all contexts must be explicitly declared");
                }
                ContextErrorKind::UnprovidedContext => {
                    diag_builder = diag_builder
                        .help(format!(
                            "Add a 'provide {}' statement before using this context",
                            error.context_name
                        ))
                        .help(format!(
                            "Example: provide {} = <implementation>",
                            error.context_name
                        ))
                        .add_note(
                            "All contexts must be explicitly provided via 'provide' statements",
                        );
                }
                ContextErrorKind::DuplicateProvision => {
                    diag_builder = diag_builder
                        .help("Remove duplicate 'provide' statement")
                        .add_note("Each context can only be provided once per scope");
                }
                ContextErrorKind::ExcludedContextViolation => {
                    diag_builder = diag_builder
                        .help(format!(
                            "Remove usage of excluded context '{}'",
                            error.context_name
                        ))
                        .add_note(
                            "This context is explicitly excluded via `using [!Context]` - it cannot be used in the function body",
                        );
                }
                ContextErrorKind::TransitiveExcludedContextViolation => {
                    diag_builder = diag_builder
                        .help(format!(
                            "Function '{}' requires context '{}' which is excluded in the caller",
                            error.context_name, error.context_name
                        ))
                        .add_note(
                            "Negative context constraints are checked transitively: \
                             calling a function that requires an excluded context is a violation",
                        );
                }
            }

            errors.push(diag_builder.build());
        }

        for warning_msg in context_validator.warnings {
            let diag = DiagnosticBuilder::warning()
                .message(warning_msg)
                .span(super::ast_span_to_diagnostic_span(func.span, None))
                .help(
                    "Consider adding the context to the 'using' clause if it's intentionally used",
                )
                .build();
            warnings.push(diag);
        }
        let protocol_obligation = !declared_contexts.is_subset(&used_contexts)
            && owner.is_some_and(|block| methods::repeats_protocol_interface(methods, block, func));
        for declared in &declared_contexts {
            if !used_contexts.contains(declared)
                && !declared.as_str().is_empty()
                && !module_inherited.contains(declared)
                && !protocol_obligation
            {
                let diag = DiagnosticBuilder::warning()
                    .message(format!(
                        "Context '{}' declared in 'using' clause but never used in function '{}'",
                        declared, func.name
                    ))
                    .span(super::ast_span_to_diagnostic_span(func.span, None))
                    .help("Consider removing unused contexts from the 'using' clause")
                    .build();
                warnings.push(diag);
            }
        }

        if !errors.is_empty() {
            return Err(errors);
        }

        Ok(warnings)
    }

    /// Validate contexts in an implementation block with context information
    fn validate_impl_with_context_info(
        &self,
        impl_decl: &ImplDecl,
        registry: &ContextGroupRegistry,
        context_decls: &Set<Text>,
        function_contexts: &std::sync::Arc<HashMap<String, HashSet<String>>>,
        methods: &methods::Index<'_>,
    ) -> Result<List<Diagnostic>, List<Diagnostic>> {
        let mut warnings = List::new();
        let mut errors = List::new();

        for impl_item in &impl_decl.items {
            if let verum_ast::decl::ImplItemKind::Function(func) = &impl_item.kind {
                match self.validate_function_with_context_info(
                    func,
                    registry,
                    context_decls,
                    function_contexts,
                    methods,
                    Some(impl_decl),
                ) {
                    Ok(w) => warnings.extend(w),
                    Err(e) => errors.extend(e),
                }
            }
        }

        if !errors.is_empty() {
            return Err(errors);
        }

        Ok(warnings)
    }
}

impl Default for ContextValidationPhase {
    fn default() -> Self {
        Self::new()
    }
}

impl CompilationPhase for ContextValidationPhase {
    fn name(&self) -> &str {
        "Phase 4b: Context System Validation"
    }

    fn description(&self) -> &str {
        "Validates explicit context declarations and provisions (no auto-provide)"
    }

    fn execute(&self, input: PhaseInput) -> Result<PhaseOutput, List<Diagnostic>> {
        let start = Instant::now();

        // Extract modules from input
        let modules = match &input.data {
            PhaseData::AstModules(modules) => modules,
            PhaseData::AstModulesWithContracts { modules, .. } => modules,
            PhaseData::Hir(_) => {
                // HIR input is acceptable, just skip validation
                let duration = start.elapsed();
                let metrics = PhaseMetrics::new(self.name()).with_duration(duration);
                return Ok(PhaseOutput {
                    data: input.data,
                    warnings: List::new(),
                    metrics,
                });
            }
            _ => {
                let diag = DiagnosticBuilder::error()
                    .message("Invalid input for context validation phase")
                    .build();
                return Err(List::from(vec![diag]));
            }
        };

        let mut all_warnings = List::new();
        let mut contexts_validated = 0;
        let validation_errors = 0;

        // Validate each module
        for module in modules {
            match self.validate_module(module, None) {
                Ok(warnings) => {
                    all_warnings.extend(warnings);
                    contexts_validated += 1;
                }
                Err(errors) => {
                    let _error_count = errors.len();
                    return Err(errors);
                }
            }
        }

        let duration = start.elapsed();
        let mut metrics = PhaseMetrics::new(self.name())
            .with_duration(duration)
            .with_items_processed(modules.len());

        metrics.add_custom_metric("contexts_validated", contexts_validated.to_string());
        metrics.add_custom_metric("validation_errors", validation_errors.to_string());

        tracing::info!(
            "Context validation complete: {} modules, {} warnings, {} errors, {:.2}ms",
            modules.len(),
            all_warnings.len(),
            validation_errors,
            duration.as_millis()
        );

        Ok(PhaseOutput {
            data: input.data,
            warnings: all_warnings,
            metrics,
        })
    }

    fn can_parallelize(&self) -> bool {
        true // Context validation can be done per module/function in parallel
    }

    fn metrics(&self) -> PhaseMetrics {
        PhaseMetrics::new(self.name())
    }
}

/// Visitor that validates context usage within a function body
struct ContextUsageValidator {
    /// Function name for error messages
    function_name: Text,
    /// Contexts declared in the function's `using` clause (positive requirements)
    declared_contexts: HashSet<String>,
    /// Contexts explicitly excluded via negative constraints (`!Context`)
    /// Negative contexts: `without [Context]` forbids a context in scope.
    excluded_contexts: HashSet<String>,
    /// Contexts that have been provided in scope (stack for block scoping)
    provided_contexts: Vec<HashSet<String>>,
    /// Validation errors with span information
    errors: Vec<ContextValidationError>,
    /// Validation warnings
    warnings: Vec<String>,
    /// Whether to allow undefined contexts
    allow_undefined: bool,
    /// Map of function_name → required contexts (for transitive negative checking)
    /// Built from all functions in the module before validation begins.
    function_contexts: std::sync::Arc<HashMap<String, HashSet<String>>>,
}

/// Context validation error with detailed span information
#[derive(Debug, Clone)]
struct ContextValidationError {
    /// Error message
    message: String,
    /// Span of the error location
    span: verum_ast::Span,
    /// Error kind for better diagnostics
    kind: ContextErrorKind,
    /// Context name involved in the error
    context_name: String,
}

/// Kind of context validation error
#[derive(Debug, Clone, PartialEq, Eq)]
enum ContextErrorKind {
    /// Context used but not declared in using clause
    UndeclaredContext,
    /// Context accessed before being provided
    UnprovidedContext,
    /// Duplicate context provision
    DuplicateProvision,
    /// Context is explicitly excluded via negative constraint (`!Context`)
    /// Negative contexts: `without [Context]` forbids a context in scope.
    ExcludedContextViolation,
    /// Transitive violation: calling a function that requires an excluded context.
    /// E.g., `fn pure() using [!Database] { helper() }` where `helper` uses `[Database]`.
    TransitiveExcludedContextViolation,
}

impl ContextUsageValidator {
    /// Create a new context usage validator
    ///
    /// # Arguments
    /// * `function_name` - Function name for error messages
    /// * `declared_contexts` - Positive context requirements from `using` clause
    /// * `excluded_contexts` - Negative context constraints from `using [!Context]`
    /// * `allow_undefined` - Whether to allow undefined contexts
    fn new(
        function_name: Text,
        declared_contexts: HashSet<String>,
        excluded_contexts: HashSet<String>,
        allow_undefined: bool,
    ) -> Self {
        // Initialize with one scope level
        let mut provided_contexts = Vec::new();
        provided_contexts.push(HashSet::new());

        Self {
            function_name,
            declared_contexts,
            excluded_contexts,
            provided_contexts,
            errors: Vec::new(),
            warnings: Vec::new(),
            allow_undefined,
            function_contexts: std::sync::Arc::new(HashMap::new()),
        }
    }

    /// Set the function contexts map for transitive negative checking.
    fn with_function_contexts(
        mut self,
        fc: std::sync::Arc<HashMap<String, HashSet<String>>>,
    ) -> Self {
        self.function_contexts = fc;
        self
    }

    /// Enter a new block scope
    fn enter_scope(&mut self) {
        self.provided_contexts.push(HashSet::new());
    }

    /// Exit the current block scope
    fn exit_scope(&mut self) {
        if self.provided_contexts.len() > 1 {
            self.provided_contexts.pop();
        }
    }

    /// Check if a context is currently provided in any scope
    fn is_context_provided(&self, context_name: &str) -> bool {
        self.provided_contexts
            .iter()
            .any(|scope| scope.contains(context_name))
    }

    /// Add a provided context to the current scope
    fn add_provided_context(&mut self, context_name: String) {
        if let Some(current_scope) = self.provided_contexts.last_mut() {
            current_scope.insert(context_name);
        }
    }

    /// Check if a context access is valid
    fn check_context_access(&mut self, context_name: &str, span: verum_ast::Span) {
        // First check if context is explicitly excluded (negative constraint)
        // This takes priority over other checks since using an excluded context is a direct violation
        // Negative contexts: `without [Context]` forbids a context in scope.
        if self.excluded_contexts.contains(context_name) {
            self.errors.push(ContextValidationError {
                message: format!(
                    "Context '{}' is explicitly excluded via `using [!{}]` in function '{}'",
                    context_name, context_name, self.function_name
                ),
                span,
                kind: ContextErrorKind::ExcludedContextViolation,
                context_name: context_name.to_string(),
            });
            return;
        }

        // Check if context was declared in using clause
        if !self.declared_contexts.contains(context_name) && !self.allow_undefined {
            self.errors.push(ContextValidationError {
                message: format!(
                    "Context '{}' used in function '{}' but not declared in 'using' clause",
                    context_name, self.function_name
                ),
                span,
                kind: ContextErrorKind::UndeclaredContext,
                context_name: context_name.to_string(),
            });
            return;
        }

        // Check if context has been provided.
        //
        // A context named in the function's `using [...]` clause is
        // provided BY CONTRACT: `using` is the requirement half of the
        // DI bargain — the caller (transitively, some `provide` up the
        // call chain) pushes the context before this function runs, and
        // the runtime `CtxGet` resolves against that stack.  Requiring a
        // textual `provide` inside the SAME body would invert the
        // dependency-injection semantics (the function would have to
        // construct its own dependency).  Only an access to a context
        // the body did NOT declare (allow_undefined mode, e.g. entry
        // points) needs a preceding `provide` in this body.
        if !self.declared_contexts.contains(context_name)
            && !self.is_context_provided(context_name)
        {
            self.errors.push(ContextValidationError {
                message: format!(
                    "Context '{}' accessed in function '{}' before being provided",
                    context_name, self.function_name
                ),
                span,
                kind: ContextErrorKind::UnprovidedContext,
                context_name: context_name.to_string(),
            });
        }
    }

    /// Find all contexts used in a function body (for unused context detection)
    fn find_used_contexts(
        &self,
        caller: &FunctionDecl,
        body: &FunctionBody,
        forwarded: &verum_common::Map<Text, Set<Text>>,
    ) -> HashSet<String> {
        let mut finder = ContextUsageFinder {
            caller,
            forwarded,
            used_contexts: HashSet::new(),
            function_contexts: self.function_contexts.as_ref(),
        };

        match body {
            FunctionBody::Block(block) => {
                for stmt in &block.stmts {
                    finder.visit_stmt(stmt);
                }
                // The TAIL expression is a separate field of `Block`, not a
                // statement. Skipping it made the most ordinary shape of a
                // context-using function warn that it does not use the
                // context it just called:
                //
                //     fn stamp(v: Int) -> Stamped using [Clock] {
                //         Stamped { version: v, at: Clock.now() }
                //     }
                //     warning: Context 'Clock' declared in 'using' clause
                //              but never used in function 'stamp'
                //
                // A warning that fires on correct code teaches authors to
                // ignore the channel it arrives on.
                if let verum_common::Maybe::Some(tail) = &block.expr {
                    finder.visit_expr(tail);
                }
            }
            FunctionBody::Expr(expr) => {
                finder.visit_expr(expr);
            }
        }

        finder.used_contexts
    }
}

impl Visitor for ContextUsageValidator {
    fn visit_stmt(&mut self, stmt: &Stmt) {
        // Check for provide statements
        if let StmtKind::Provide { context, value, .. } = &stmt.kind {
            let context_str = context.to_string();

            // Check for duplicate provision in current scope
            if let Some(current_scope) = self.provided_contexts.last() {
                if current_scope.contains(&context_str) {
                    self.errors.push(ContextValidationError {
                        message: format!(
                            "Context '{}' is already provided in this scope",
                            context_str
                        ),
                        span: stmt.span,
                        kind: ContextErrorKind::DuplicateProvision,
                        context_name: context_str.clone(),
                    });
                }
            }

            // NOTE: no "provided but not declared" diagnostic here.
            // `provide X = v` is the SUPPLY side of the DI bargain — the
            // provider introduces X for its callees and does not consume
            // it, so its own `using` clause is irrelevant (requiring one
            // would be circular: entry points like `main` are exactly
            // the functions that provide without using).  The old
            // warning fired on every canonical context program.

            // Mark context as provided in current scope
            self.add_provided_context(context_str);

            // Validate the provided value expression
            self.visit_expr(value);
        } else {
            // Continue walking the statement
            walk_stmt(self, stmt);
        }
    }

    fn visit_expr(&mut self, expr: &Expr) {
        match &expr.kind {
            // Handle block expressions with scoping
            ExprKind::Block(block) => {
                self.enter_scope();
                for stmt in &block.stmts {
                    self.visit_stmt(stmt);
                }
                if let Some(tail_expr) = &block.expr {
                    self.visit_expr(tail_expr);
                }
                self.exit_scope();
            }

            // Context field access: ContextName.field
            ExprKind::Field { expr: object, .. } => {
                // Only dispatch to `check_context_access` when the receiver
                // is a name that has actually been declared as a context in
                // this function's `using [...]` clause. Root fix for
                // Issue #3: without this guard we emitted spurious
                // "Context 'T' used ... but not declared" warnings for any
                // uppercase `T.field` access (types, enum variants,
                // static-data accessors), flooding stdlib builds with
                // false positives. The downstream typechecker still
                // catches references to names that are neither types nor
                // contexts with a precise diagnostic — we need not raise a
                // context-system warning on every `T.x` syntactic shape.
                // Mirrors the policy already in place for bare `Path`
                // expressions below (line 1188-1202).
                if let ExprKind::Path(path) = &object.kind
                    && let Some(ident) = path.as_ident()
                {
                    let name = ident.name.as_str();
                    let starts_upper = name
                        .chars()
                        .next()
                        .map(|c| c.is_uppercase())
                        .unwrap_or(false);
                    if starts_upper && self.declared_contexts.contains(name) {
                        self.check_context_access(name, expr.span);
                    }
                }
                // Continue walking
                walk_expr(self, expr);
            }

            // Context method call: ContextName.method(args)
            ExprKind::MethodCall { receiver, .. } => {
                // See the `Field` arm above for rationale — this is the
                // method-call twin and follows the same declared-context
                // guard to avoid flagging `SomeType.static_method()` as a
                // context access.
                if let ExprKind::Path(path) = &receiver.kind
                    && let Some(ident) = path.as_ident()
                {
                    let name = ident.name.as_str();
                    let starts_upper = name
                        .chars()
                        .next()
                        .map(|c| c.is_uppercase())
                        .unwrap_or(false);
                    if starts_upper && self.declared_contexts.contains(name) {
                        self.check_context_access(name, expr.span);
                    }
                }
                // Continue walking
                walk_expr(self, expr);
            }

            // Direct context access: ContextName
            ExprKind::Path(path) => {
                // Only check uppercase identifiers that might be contexts
                if let Some(ident) = path.as_ident() {
                    let name = ident.name.as_str();
                    if name
                        .chars()
                        .next()
                        .map(|c| c.is_uppercase())
                        .unwrap_or(false)
                        && self.declared_contexts.contains(name)
                    {
                        self.check_context_access(name, expr.span);
                    }
                }
            }

            // Handle if-else expressions with scoping
            ExprKind::If {
                then_branch,
                else_branch,
                ..
            } => {
                // then branch gets its own scope
                self.enter_scope();
                self.visit_block(then_branch);
                self.exit_scope();

                // else branch gets its own scope if present
                if let Some(else_expr) = else_branch {
                    self.enter_scope();
                    self.visit_expr(else_expr);
                    self.exit_scope();
                }
            }

            // Handle match expressions with scoping per arm
            ExprKind::Match { arms, .. } => {
                for arm in arms {
                    self.enter_scope();
                    if let Some(guard) = &arm.guard {
                        self.visit_expr(guard);
                    }
                    self.visit_expr(&arm.body);
                    self.exit_scope();
                }
            }

            // Function calls: check transitive negative context violations
            ExprKind::Call { func: callee, .. } => {
                // Extract callee function name
                if let ExprKind::Path(path) = &callee.kind {
                    if let Some(ident) = path.as_ident() {
                        let callee_name = ident.name.as_str();
                        // Check if callee requires any excluded context
                        if !self.excluded_contexts.is_empty() {
                            if let Some(callee_contexts) = self.function_contexts.get(callee_name) {
                                for excluded in &self.excluded_contexts {
                                    if callee_contexts.contains(excluded) {
                                        self.errors.push(ContextValidationError {
                                            message: format!(
                                                "Function '{}' calls '{}' which requires context '{}', \
                                                 but '{}' is excluded via `using [!{}]` in '{}'",
                                                self.function_name, callee_name, excluded,
                                                excluded, excluded, self.function_name
                                            ),
                                            span: expr.span,
                                            kind: ContextErrorKind::TransitiveExcludedContextViolation,
                                            context_name: callee_name.to_string(),
                                        });
                                    }
                                }
                            }
                        }
                    }
                }
                // Continue walking
                walk_expr(self, expr);
            }

            _ => {
                // Continue walking other expressions
                walk_expr(self, expr);
            }
        }
    }
}

/// Visitor that finds all contexts used in a function body.
///
/// A context counts as "used" when it is named directly (`Ctx.method()`,
/// `Ctx.field`, bare `Ctx`, or `provide Ctx`) OR when the body calls a function
/// that requires it — context *forwarding*, where a `using [Ctx]` function
/// passes `Ctx` on to a callee without ever spelling `Ctx` itself (T0239).
struct ContextUsageFinder<'a> {
    caller: &'a FunctionDecl,
    forwarded: &'a verum_common::Map<Text, Set<Text>>,
    used_contexts: HashSet<String>,
    /// Function name → the contexts it requires, for forwarding detection.
    function_contexts: &'a HashMap<String, HashSet<String>>,
}

impl Visitor for ContextUsageFinder<'_> {
    fn visit_expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Field { expr: object, .. } => {
                if let ExprKind::Path(path) = &object.kind {
                    if let Some(ident) = path.as_ident() {
                        let name = ident.name.as_str();
                        if name
                            .chars()
                            .next()
                            .map(|c| c.is_uppercase())
                            .unwrap_or(false)
                        {
                            self.used_contexts.insert(name.to_string());
                        }
                    }
                }
                walk_expr(self, expr);
            }
            ExprKind::MethodCall { receiver, .. } => {
                if let ExprKind::Path(path) = &receiver.kind {
                    if let Some(ident) = path.as_ident() {
                        let name = ident.name.as_str();
                        if name
                            .chars()
                            .next()
                            .map(|c| c.is_uppercase())
                            .unwrap_or(false)
                        {
                            self.used_contexts.insert(name.to_string());
                        }
                    }
                }
                walk_expr(self, expr);
            }
            ExprKind::Path(path) => {
                if let Some(ident) = path.as_ident() {
                    let name = ident.name.as_str();
                    if name
                        .chars()
                        .next()
                        .map(|c| c.is_uppercase())
                        .unwrap_or(false)
                    {
                        self.used_contexts.insert(name.to_string());
                    }
                }
            }
            ExprKind::Call { func, .. } => {
                // Context forwarding (T0239): calling a function that requires a
                // context means this body USES that context — it must hold the
                // context in order to forward it — even when the context name is
                // never spelled here. Mirrors the validator's own callee-context
                // lookup used for transitive-negative checks.
                if let ExprKind::Path(path) = &func.kind {
                    if let Some(ident) = path.as_ident() {
                        if let Some(callee_contexts) =
                            self.function_contexts.get(ident.name.as_str())
                        {
                            for ctx in callee_contexts {
                                self.used_contexts.insert(ctx.clone());
                            }
                        } else if let Some(names) = self.forwarded.get(&ident.name) {
                            self.used_contexts.extend(
                                imports::positive_contexts(self.caller)
                                    .filter(|name| names.contains(name))
                                    .map(Text::to_string),
                            );
                        }
                    }
                }
                walk_expr(self, expr);
            }
            _ => walk_expr(self, expr),
        }
    }

    fn visit_stmt(&mut self, stmt: &Stmt) {
        // Track provided contexts (convert Text to String)
        if let StmtKind::Provide { context, .. } = &stmt.kind {
            self.used_contexts.insert(context.to_string());
        }
        walk_stmt(self, stmt);
    }
}

// ============================================================================
// Compile-Time Condition Evaluation
// ============================================================================

/// Evaluate a compile-time condition for conditional contexts.
///
/// Grammar: `compile_time_condition = config_condition | const_condition | ...`
///
/// Supported conditions:
/// - `cfg.identifier` → platform-specific (cfg.debug, cfg.release, cfg.unix)
/// - `platform.identifier` → platform detection (platform.macos, platform.linux)
/// - `true` / `false` → literal boolean
/// - `!condition` → negation
/// - `a && b`, `a || b` → logical operators
///
/// Unknown conditions evaluate to `false` (conservative — context skipped).
fn evaluate_compile_time_condition(expr: &verum_ast::expr::Expr) -> bool {
    use verum_ast::expr::ExprKind;

    match &expr.kind {
        // cfg.identifier — config flags
        ExprKind::Field {
            expr: object,
            field,
        } => {
            if let ExprKind::Path(path) = &object.kind {
                if let Some(ident) = path.as_ident() {
                    let prefix = ident.name.as_str();
                    let flag = field.as_str();
                    match prefix {
                        "cfg" => evaluate_cfg_flag(flag),
                        "platform" => evaluate_platform_flag(flag),
                        _ => {
                            tracing::debug!("Unknown condition prefix: {}.{}", prefix, flag);
                            false
                        }
                    }
                } else {
                    false
                }
            } else {
                false
            }
        }

        // Literal true/false
        ExprKind::Literal(lit) => {
            matches!(lit.kind, verum_ast::literal::LiteralKind::Bool(true))
        }

        // Path — const identifier or named flag
        ExprKind::Path(path) => {
            if let Some(ident) = path.as_ident() {
                match ident.name.as_str() {
                    "true" => true,
                    "false" => false,
                    "debug" => cfg!(debug_assertions),
                    "release" => !cfg!(debug_assertions),
                    _ => {
                        tracing::debug!("Unknown compile-time condition: {}", ident.name);
                        false
                    }
                }
            } else {
                false
            }
        }

        // Unary negation: !condition
        ExprKind::Unary { op, expr: operand } => {
            if matches!(op, verum_ast::expr::UnOp::Not) {
                !evaluate_compile_time_condition(operand)
            } else {
                false
            }
        }

        // Binary: a && b, a || b
        ExprKind::Binary { op, left, right } => match op {
            verum_ast::expr::BinOp::And => {
                evaluate_compile_time_condition(left) && evaluate_compile_time_condition(right)
            }
            verum_ast::expr::BinOp::Or => {
                evaluate_compile_time_condition(left) || evaluate_compile_time_condition(right)
            }
            _ => false,
        },

        _ => {
            tracing::debug!(
                "Unsupported compile-time condition expression: {:?}",
                expr.kind
            );
            false
        }
    }
}

/// Evaluate a cfg flag (cfg.debug, cfg.unix, cfg.feature_name).
fn evaluate_cfg_flag(flag: &str) -> bool {
    match flag {
        "debug" | "debug_assertions" => cfg!(debug_assertions),
        "release" => !cfg!(debug_assertions),
        "unix" => cfg!(unix),
        "windows" => cfg!(windows),
        "test" => cfg!(test),
        // Feature flags — default to false (user must enable)
        _ => {
            tracing::debug!("Unknown cfg flag '{}' — evaluating to false", flag);
            false
        }
    }
}

/// Evaluate a platform flag (platform.macos, platform.linux).
fn evaluate_platform_flag(flag: &str) -> bool {
    match flag {
        "macos" | "darwin" => cfg!(target_os = "macos"),
        "linux" => cfg!(target_os = "linux"),
        "windows" => cfg!(target_os = "windows"),
        "freebsd" => cfg!(target_os = "freebsd"),
        "ios" => cfg!(target_os = "ios"),
        "android" => cfg!(target_os = "android"),
        "x86_64" => cfg!(target_arch = "x86_64"),
        "aarch64" | "arm64" => cfg!(target_arch = "aarch64"),
        _ => {
            tracing::debug!("Unknown platform flag '{}' — evaluating to false", flag);
            false
        }
    }
}

// ============================================================================
// Computational Property Inference
// ============================================================================

use verum_types::computational_properties::{ComputationalProperty, PropertySet};

/// Inferred computational properties for all functions in a module.
///
/// Bottom-up inference: leaf functions get properties from their body,
/// callers inherit the union of all callees' properties.
///
/// Properties: Pure, IO, Async, Fallible, Mutates, Spawns, FFI, etc.
pub struct InferredProperties {
    /// function_name → inferred PropertySet
    pub functions: HashMap<String, PropertySet>,
}

impl InferredProperties {
    /// Infer computational properties for all functions in a module.
    pub fn infer(module: &Module) -> Self {
        let mut props = HashMap::new();

        // Pass 1: Collect direct properties from function bodies
        for item in &module.items {
            if let ItemKind::Function(func) = &item.kind {
                let name = func.name.to_string();
                let direct = infer_direct_properties(func);
                props.insert(name, direct);
            }
            if let ItemKind::Impl(impl_decl) = &item.kind {
                let type_name = match &impl_decl.kind {
                    verum_ast::decl::ImplKind::Inherent(ty) => {
                        if let verum_ast::ty::TypeKind::Path(p) = &ty.kind {
                            p.as_ident()
                                .map(|i| i.as_str().to_string())
                                .unwrap_or_default()
                        } else {
                            String::new()
                        }
                    }
                    verum_ast::decl::ImplKind::Protocol { for_type, .. } => {
                        if let verum_ast::ty::TypeKind::Path(p) = &for_type.kind {
                            p.as_ident()
                                .map(|i| i.as_str().to_string())
                                .unwrap_or_default()
                        } else {
                            String::new()
                        }
                    }
                };
                for ii in &impl_decl.items {
                    if let verum_ast::decl::ImplItemKind::Function(func) = &ii.kind {
                        let name = if type_name.is_empty() {
                            func.name.to_string()
                        } else {
                            format!("{}.{}", type_name, func.name)
                        };
                        let direct = infer_direct_properties(func);
                        props.insert(name, direct);
                    }
                }
            }
        }

        // Pass 2: Propagate through call graph (fixed-point iteration)
        // For each function, union its properties with all callees' properties.
        // Repeat until no changes (handles mutual recursion).
        let func_names: Vec<String> = props.keys().cloned().collect();
        let mut changed = true;
        let mut iterations = 0;
        while changed && iterations < 20 {
            changed = false;
            iterations += 1;
            for name in &func_names {
                if let Some(current) = props.get(name).cloned() {
                    // Find all callees in this function's body
                    let callees = find_callees_in_module(module, name);
                    let mut combined = current.clone();
                    for callee in &callees {
                        if let Some(callee_props) = props.get(callee) {
                            let new_combined = combined.union(callee_props);
                            if new_combined != combined {
                                combined = new_combined;
                                changed = true;
                            }
                        }
                    }
                    // FALLIBILITY STOPS WHERE THE ERROR CANNOT ESCAPE (T1493).
                    // The union above hands every callee's property to the
                    // caller, which is right for IO, Mutates and Spawns — they
                    // describe what the call DID. `Fallible` is different: it
                    // means "this may hand an error to ITS caller", and a
                    // function whose own return type is not `Result`/`Maybe`
                    // has no channel to do that. An exhaustive `match` that
                    // answers `Bool` is exactly where the property stops.
                    //
                    // Measured (T1493), twenty lines, no stdlib:
                    //
                    //     fn maker(x) -> Result<Int, Text> { inner(x)?; … }
                    //     pure fn handled(x) -> Bool {
                    //         match maker(x) { Err(_) => false, Ok(v) => v > 0 }
                    //     }
                    //   -> "declared `pure` but has impure properties: Fallible"
                    //
                    // `handled` cannot fail: it returns a Bool, and no caller
                    // of it can observe an error. Four sibling probes stayed
                    // clean only because `Fallible` is raised by the `?`
                    // operator alone — a callee that builds `Result.Err`
                    // directly never carried the property to begin with, so
                    // those probes proved nothing about extinguishing.
                    if !returns_fallible_shape(module, name) {
                        combined = combined.without_fallible();
                    }
                    props.insert(name.clone(), combined);
                }
            }
        }

        InferredProperties { functions: props }
    }

    /// Get inferred properties for a function.
    pub fn get(&self, name: &str) -> Option<&PropertySet> {
        self.functions.get(name)
    }

    /// Check if a function is inferred as pure.
    pub fn is_pure(&self, name: &str) -> bool {
        self.functions
            .get(name)
            .map(|p| p.is_pure())
            .unwrap_or(false)
    }
}

/// Infer direct computational properties from a function's signature and body.
/// Does `name`'s DECLARED return type give an error a way out?
///
/// `Result<_, _>` and `Maybe<_>` do; every other shape does not. Written
/// against the declaration rather than the body because that is what a
/// caller can see: the property is about what this function may hand back,
/// not about how it computed it.
///
/// A name this cannot resolve (an impl method reached by a bare name, a
/// callee from another module) answers `true` — the conservative direction,
/// which keeps the property rather than dropping one that was real.
fn returns_fallible_shape(module: &Module, name: &str) -> bool {
    use verum_ast::ty::TypeKind;

    fn is_fallible_ty(ty: &verum_ast::ty::Type) -> bool {
        match &ty.kind {
            TypeKind::Path(path) => path_head_is_fallible(path),
            TypeKind::Generic { base, .. } => is_fallible_ty(base),
            _ => false,
        }
    }

    fn path_head_is_fallible(path: &verum_ast::ty::Path) -> bool {
        use verum_ast::ty::PathSegment;
        matches!(
            path.segments.last(),
            Some(PathSegment::Name(n))
                if matches!(n.as_str(), "Result" | "Maybe" | "Option")
        )
    }

    for item in module.items.iter() {
        if let ItemKind::Function(func) = &item.kind
            && func.name.to_string() == name
        {
            return match &func.return_type {
                verum_common::Maybe::Some(ty) => is_fallible_ty(ty),
                _ => false,
            };
        }
    }
    true
}

fn infer_direct_properties(func: &FunctionDecl) -> PropertySet {
    let mut props = Vec::new();

    // Signature-level properties
    if func.is_async {
        props.push(ComputationalProperty::Async);
    }
    if func.is_pure { /* Pure is the default when no other properties */ }

    // Body-level inference
    if let Some(ref body) = func.body {
        let mut collector = PropertyCollector::new();
        match body {
            verum_ast::FunctionBody::Block(block) => {
                for stmt in &block.stmts {
                    collector.visit_stmt(stmt);
                }
                if let Some(ref expr) = block.expr {
                    collector.visit_expr(expr);
                }
            }
            verum_ast::FunctionBody::Expr(expr) => {
                collector.visit_expr(expr);
            }
        }
        props.extend(collector.properties);
    }

    if props.is_empty() {
        PropertySet::pure()
    } else {
        PropertySet::from_properties(props)
    }
}

/// Find all function names called by a given function.
fn find_callees_in_module(module: &Module, func_name: &str) -> Vec<String> {
    for item in &module.items {
        if let ItemKind::Function(func) = &item.kind {
            if func.name.as_str() == func_name {
                let mut finder = CalleeFinder::new();
                if let Some(ref body) = func.body {
                    match body {
                        verum_ast::FunctionBody::Block(block) => {
                            for stmt in &block.stmts {
                                finder.visit_stmt(stmt);
                            }
                            if let Some(ref expr) = block.expr {
                                finder.visit_expr(expr);
                            }
                        }
                        verum_ast::FunctionBody::Expr(expr) => {
                            finder.visit_expr(expr);
                        }
                    }
                }
                return finder.callees;
            }
        }
    }
    Vec::new()
}

/// AST visitor that collects computational properties from expressions.
struct PropertyCollector {
    properties: Vec<ComputationalProperty>,
    /// Names bound by a `let` in the function under analysis (T1117).
    ///
    /// `Mutates` is supposed to mean "this call mutates state the CALLER
    /// can observe". A value the function created itself and returns by
    /// value is observable only as the result, so building it cannot be
    /// what makes the function impure — otherwise `pure` is unusable for
    /// every function that assembles a collection, which is the ordinary
    /// functional shape.
    ///
    /// Measured 2026-09-03 on `internal/registry-next`: five functions in
    /// its protocol layer were rejected, every one of them for exactly
    /// this, including one named `order_does_not_change_the_answer` —
    /// an assertion about determinism that could not be declared pure.
    locals: std::collections::HashSet<String>,
}

impl PropertyCollector {
    fn new() -> Self {
        Self {
            properties: Vec::new(),
            locals: std::collections::HashSet::new(),
        }
    }

    /// Does this initialiser CREATE a value, rather than name one the
    /// function was handed?
    ///
    /// The distinction is load-bearing and I got it wrong first: with
    /// every `let` counted as local,
    ///
    /// ```text
    ///     pure fn sneaky(out: &mut List<Int>) -> Int {
    ///         let alias = out;
    ///         alias.push(1);
    ///         0
    ///     }
    /// ```
    ///
    /// checked CLEAN — a function that mutates the caller's list,
    /// declared pure and accepted. Binding a parameter to a new name is
    /// not creating a value, and the exemption must not follow the name.
    ///
    /// So the test is on the INITIALISER, not on the binding: a call, a
    /// literal, a struct/array literal produce something new; a path, a
    /// reference, a field or index projection all reach a value that
    /// already existed. Anything unrecognised counts as NOT constructing
    /// — a missed exemption costs a false `Mutates`, a missed report is
    /// a lie about purity, and only one of those is a soundness hole.
    fn initialiser_constructs(init: &Expr) -> bool {
        matches!(
            init.kind,
            ExprKind::Call { .. }
                | ExprKind::MethodCall { .. }
                | ExprKind::Literal(_)
                | ExprKind::Array(_)
                | ExprKind::Tuple(_)
                | ExprKind::Record { .. }
        )
    }

    /// Is this receiver a value the function itself created?
    fn receiver_is_local(&self, recv: &Expr) -> bool {
        match &recv.kind {
            ExprKind::Path(path) => path
                .as_ident()
                .map(|i| self.locals.contains(i.as_str()))
                .unwrap_or(false),
            // `out[i].push(..)`, `out.field.push(..)` — still the local's
            // own storage. Walk down to the base of the projection.
            ExprKind::Index { expr, .. } => self.receiver_is_local(expr),
            ExprKind::Field { expr, .. } => self.receiver_is_local(expr),
            ExprKind::TupleIndex { expr, .. } => self.receiver_is_local(expr),
            _ => false,
        }
    }
}

impl Visitor for PropertyCollector {
    /// Record `let` bindings so `receiver_is_local` can tell a value the
    /// function CREATED from one it was HANDED (T1117). Only the simple
    /// identifier pattern is recorded: a destructured binding gives the
    /// caller's value new names, and treating those as locally owned
    /// would exempt real mutation. Erring toward reporting keeps the
    /// property meaningful — a missed exemption is a false `Mutates`, a
    /// missed report is a lie about purity.
    fn visit_stmt(&mut self, stmt: &Stmt) {
        if let StmtKind::Let {
            pattern,
            value: verum_common::Maybe::Some(init),
            ..
        } = &stmt.kind
            && let verum_ast::PatternKind::Ident { name, .. } = &pattern.kind
            && Self::initialiser_constructs(init)
        {
            self.locals.insert(name.to_string());
        }
        walk_stmt(self, stmt);
    }

    fn visit_expr(&mut self, expr: &Expr) {
        match &expr.kind {
            // IO detection: print, read, write, File operations
            ExprKind::Call { func, .. } => {
                if let ExprKind::Path(path) = &func.kind {
                    if let Some(ident) = path.as_ident() {
                        match ident.as_str() {
                            "print" | "println" | "eprint" | "eprintln" | "read_line"
                            | "read_to_string" => {
                                self.properties.push(ComputationalProperty::IO);
                            }
                            "panic" | "unreachable" | "abort" => {
                                self.properties.push(ComputationalProperty::Divergent);
                            }
                            "spawn" => {
                                self.properties.push(ComputationalProperty::Spawns);
                            }
                            _ => {}
                        }
                    }
                }
                walk_expr(self, expr);
            }
            // Mutation detection: &mut self method calls
            ExprKind::MethodCall {
                method, receiver, ..
            } => {
                // Methods ending with ! or known mutating patterns
                let name = method.as_str();
                if name == "push"
                    || name == "pop"
                    || name == "insert"
                    || name == "remove"
                    || name == "set"
                    || name == "clear"
                    || name == "sort"
                {
                    // …but only when the receiver is NOT the function's own
                    // local (T1117). Mutating a value you created is not
                    // observable to the caller; mutating a parameter or a
                    // global is.
                    if !self.receiver_is_local(receiver) {
                        self.properties.push(ComputationalProperty::Mutates);
                    }
                }
                walk_expr(self, expr);
            }
            // Await → Async
            ExprKind::Await { .. } => {
                self.properties.push(ComputationalProperty::Async);
                walk_expr(self, expr);
            }
            // Spawn → Spawns
            ExprKind::Spawn { .. } => {
                self.properties.push(ComputationalProperty::Spawns);
                walk_expr(self, expr);
            }
            // Try operator (?) → Fallible
            ExprKind::Try { .. } => {
                self.properties.push(ComputationalProperty::Fallible);
                walk_expr(self, expr);
            }
            // Assignment → Mutates
            ExprKind::DestructuringAssign { .. } => {
                self.properties.push(ComputationalProperty::Mutates);
                walk_expr(self, expr);
            }
            _ => walk_expr(self, expr),
        }
    }
}

/// AST visitor that finds all function call targets.
struct CalleeFinder {
    callees: Vec<String>,
}

impl CalleeFinder {
    fn new() -> Self {
        Self {
            callees: Vec::new(),
        }
    }
}

impl Visitor for CalleeFinder {
    fn visit_expr(&mut self, expr: &Expr) {
        match &expr.kind {
            ExprKind::Call { func, .. } => {
                if let ExprKind::Path(path) = &func.kind {
                    if let Some(ident) = path.as_ident() {
                        self.callees.push(ident.as_str().to_string());
                    }
                }
                walk_expr(self, expr);
            }
            _ => walk_expr(self, expr),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_phase_creation() {
        let phase = ContextValidationPhase::new();
        assert_eq!(phase.name(), "Phase 4b: Context System Validation");
        assert!(!phase.allow_undefined);
    }

    #[test]
    fn test_phase_with_undefined_allowed() {
        let phase = ContextValidationPhase::with_undefined_allowed();
        assert!(phase.allow_undefined);
    }

    #[test]
    fn test_context_usage_validator_creation() {
        let mut declared = HashSet::new();
        declared.insert("Logger".to_string());
        declared.insert("Database".to_string());

        let validator = ContextUsageValidator::new(
            Text::from("test_func"),
            declared.clone(),
            HashSet::new(), // No excluded contexts
            false,
        );

        assert_eq!(validator.function_name, "test_func");
        assert_eq!(validator.declared_contexts.len(), 2);
        assert!(validator.declared_contexts.contains("Logger"));
        assert!(validator.declared_contexts.contains("Database"));
        assert_eq!(validator.provided_contexts.len(), 1); // One initial scope
        assert!(validator.errors.is_empty());
    }

    #[test]
    fn t0239_context_forwarding_suppresses_false_unused_warning() {
        // A `using [Logger]` function that only FORWARDS Logger to a helper
        // (never spelling `Logger.` itself) must not draw the false
        // "declared in 'using' clause but never used" warning (T0239).
        use verum_ast::FileId;
        use verum_fast_parser::VerumParser;

        let source = r#"
type Logger is { prefix: Text };
implement Logger {
    fn info(&self, msg: Text) { }
}
fn log_message(msg: Text) using [Logger] {
    Logger.info(msg);
}
fn do_work() using [Logger] {
    log_message("hi");
}
fn main() {
    let logger = Logger { prefix: "APP" };
    provide Logger = logger in {
        do_work();
    }
}
"#;
        let parser = VerumParser::new();
        let module = parser
            .parse_module_str(source, FileId::new(0))
            .expect("test source should parse");

        let warnings = ContextValidationPhase::new()
            .validate_module_public(&module)
            .expect("context validation should not error on this module");

        // `do_work` uses Logger only by forwarding to `log_message`; before the
        // fix the syntactic finder missed that and warned it was unused.
        let do_work_unused = warnings.iter().any(|w| {
            let m = w.message();
            m.contains("never used") && m.contains("do_work")
        });
        assert!(
            !do_work_unused,
            "T0239: forwarding Logger via log_message() must count as using it; warnings = {:?}",
            warnings
                .iter()
                .map(|w| w.message().to_string())
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn test_context_validation_error_kinds() {
        // Test different error kinds
        let error1 = ContextValidationError {
            message: "Test error".to_string(),
            span: verum_ast::Span::default(),
            kind: ContextErrorKind::UndeclaredContext,
            context_name: "Logger".to_string(),
        };

        let error2 = ContextValidationError {
            message: "Test error 2".to_string(),
            span: verum_ast::Span::default(),
            kind: ContextErrorKind::UnprovidedContext,
            context_name: "Database".to_string(),
        };

        assert_eq!(error1.kind, ContextErrorKind::UndeclaredContext);
        assert_eq!(error2.kind, ContextErrorKind::UnprovidedContext);
        assert_ne!(error1.kind, error2.kind);
    }

    #[test]
    fn test_scope_management() {
        let mut declared = HashSet::new();
        declared.insert("Logger".to_string());

        let mut validator =
            ContextUsageValidator::new(Text::from("test_func"), declared, HashSet::new(), false);

        // Initially one scope
        assert_eq!(validator.provided_contexts.len(), 1);

        // Enter new scope
        validator.enter_scope();
        assert_eq!(validator.provided_contexts.len(), 2);

        // Add context to current scope
        validator.add_provided_context("Logger".to_string());
        assert!(validator.is_context_provided("Logger"));

        // Exit scope
        validator.exit_scope();
        assert_eq!(validator.provided_contexts.len(), 1);

        // Context should no longer be provided after exiting scope
        assert!(!validator.is_context_provided("Logger"));
    }

    #[test]
    fn test_context_provision_tracking() {
        let mut declared = HashSet::new();
        declared.insert("Logger".to_string());
        declared.insert("Database".to_string());

        let mut validator =
            ContextUsageValidator::new(Text::from("test_func"), declared, HashSet::new(), false);

        // Initially no contexts provided
        assert!(!validator.is_context_provided("Logger"));
        assert!(!validator.is_context_provided("Database"));

        // Provide Logger
        validator.add_provided_context("Logger".to_string());
        assert!(validator.is_context_provided("Logger"));
        assert!(!validator.is_context_provided("Database"));

        // Provide Database in nested scope
        validator.enter_scope();
        validator.add_provided_context("Database".to_string());
        assert!(validator.is_context_provided("Logger")); // Still available from parent
        assert!(validator.is_context_provided("Database"));

        // Exit scope
        validator.exit_scope();
        assert!(validator.is_context_provided("Logger")); // Still available
        assert!(!validator.is_context_provided("Database")); // Gone after scope exit
    }

    #[test]
    fn test_undeclared_context_detection() {
        let mut declared = HashSet::new();
        declared.insert("Logger".to_string());

        let mut validator = ContextUsageValidator::new(
            Text::from("test_func"),
            declared,
            HashSet::new(),
            false, // Don't allow undefined
        );

        // Check accessing undeclared context
        validator.check_context_access("Database", verum_ast::Span::default());

        // Should have one error
        assert_eq!(validator.errors.len(), 1);
        assert_eq!(
            validator.errors[0].kind,
            ContextErrorKind::UndeclaredContext
        );
        assert_eq!(validator.errors[0].context_name, "Database");
    }

    #[test]
    fn test_declared_context_provided_by_contract() {
        let mut declared = HashSet::new();
        declared.insert("Logger".to_string());

        let mut validator =
            ContextUsageValidator::new(Text::from("test_func"), declared, HashSet::new(), false);

        // Accessing a context declared in the `using` clause is valid
        // WITHOUT a textual `provide` in the same body: `using` is the
        // requirement contract and the caller provides (DI semantics).
        validator.check_context_access("Logger", verum_ast::Span::default());
        assert!(
            validator.errors.is_empty(),
            "declared context access must not require an intra-body provide"
        );
    }

    #[test]
    fn test_allow_undefined_flag() {
        let mut declared = HashSet::new();
        declared.insert("Logger".to_string());

        let mut validator = ContextUsageValidator::new(
            Text::from("test_func"),
            declared,
            HashSet::new(),
            true, // Allow undefined
        );

        // Check accessing undeclared context with allow_undefined=true
        validator.check_context_access("Database", verum_ast::Span::default());

        // Should still check if it's provided (since it's not declared, skip that check)
        // But with allow_undefined, it should only check provision
        assert_eq!(validator.errors.len(), 1);
        assert_eq!(
            validator.errors[0].kind,
            ContextErrorKind::UnprovidedContext
        );
    }

    #[test]
    fn test_excluded_context_violation() {
        let mut declared = HashSet::new();
        declared.insert("Logger".to_string());

        let mut excluded = HashSet::new();
        excluded.insert("Database".to_string());

        let mut validator =
            ContextUsageValidator::new(Text::from("test_func"), declared, excluded, false);

        // Check accessing excluded context
        validator.check_context_access("Database", verum_ast::Span::default());

        // Should have one error for excluded context violation
        assert_eq!(validator.errors.len(), 1);
        assert_eq!(
            validator.errors[0].kind,
            ContextErrorKind::ExcludedContextViolation
        );
        assert_eq!(validator.errors[0].context_name, "Database");
    }

    #[test]
    fn test_excluded_context_takes_priority() {
        // Negative context check takes priority over positive context requirements.
        let mut declared = HashSet::new();
        declared.insert("Database".to_string()); // Also declared

        let mut excluded = HashSet::new();
        excluded.insert("Database".to_string()); // But excluded

        let mut validator =
            ContextUsageValidator::new(Text::from("test_func"), declared, excluded, false);

        // Check accessing context that is both declared and excluded
        validator.check_context_access("Database", verum_ast::Span::default());

        // Should have ExcludedContextViolation error (not UnprovidedContext)
        assert_eq!(validator.errors.len(), 1);
        assert_eq!(
            validator.errors[0].kind,
            ContextErrorKind::ExcludedContextViolation
        );
    }
}
