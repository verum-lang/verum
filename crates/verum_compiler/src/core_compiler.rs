// ARCHITECTURE NOTE: Dependency graph and topological sort logic is shared with core_source.rs.
// When core/ migrates to a proper cog, both will delegate to a unified CoreDependencyResolver.
// The known_deps map should be derived from parsing `mount` statements in .vr files.
//! Stdlib Compilation Support Types
//!
//! This module provides types and utilities for stdlib compilation:
//! - `CoreConfig` - Configuration for stdlib compilation
//! - `StdlibCompilationResult` - Result of stdlib compilation
//! - `StdlibModule` - Module definition for stdlib
//! - `StdlibModuleResolver` - Module discovery and dependency resolution
//! - `build_export_index` - Build export index for import validation
//! - `validate_imports` - Validate imports against export index
//!
//! # Architecture
//!
//! Stdlib compilation is handled by `CompilationPipeline::compile_core()` in
//! `BuildMode::StdlibBootstrap` mode. See `pipeline.rs` for the unified compilation
//! implementation.
//!
//! # Usage
//!
//! ```ignore
//! use verum_compiler::{CompilationPipeline, CompilerOptions, Session, CoreConfig};
//!
//! let config = CoreConfig::new("stdlib")
//!  .with_output("target/stdlib.vbca");
//!
//! let mut session = Session::new(CompilerOptions::default());
//! let mut pipeline = CompilationPipeline::new_core(&mut session, config);
//!
//! let result = pipeline.compile_core()?;
//! println!("Compiled {} modules", result.modules_compiled);
//! ```

use std::collections::{HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::time::Duration;

use verum_ast::cfg::TargetConfig;
use verum_common::{List, Map, Text};
use verum_diagnostics::Diagnostic;

use crate::api::{CompilationError, CompilationErrorKind};
use crate::module_utils;

/// Module exports index for import validation.
/// Maps module path (e.g., "core.memory") to a set of exported item names.
pub type ModuleExportsIndex = HashMap<String, HashSet<String>>;

/// Configuration for stdlib compilation
#[derive(Debug, Clone)]
pub struct CoreConfig {
    /// Path to stdlib directory
    pub stdlib_path: PathBuf,
    /// Output path for the archive
    pub output_path: PathBuf,
    /// Include debug information
    pub debug_info: bool,
    /// Include source maps
    pub source_maps: bool,
    /// Optimization level (0-3)
    pub optimization_level: u8,
    /// Parallel compilation
    pub parallel: bool,
    /// Verbose output
    pub verbose: bool,
    /// Optional persistent directory for per-module `.vbcm` compilation cache
    /// entries keyed by compiler producer digest, target, validation mode,
    /// frozen declaration snapshot digest, and normalized module AST/source.
    pub module_cache_dir: Option<PathBuf>,
}

impl Default for CoreConfig {
    fn default() -> Self {
        Self {
            stdlib_path: PathBuf::from("stdlib"),
            output_path: PathBuf::from("target/stdlib.vbca"),
            debug_info: false,
            source_maps: false,
            optimization_level: 2,
            parallel: true,
            verbose: false,
            module_cache_dir: None,
        }
    }
}

impl CoreConfig {
    /// Creates a new config with the given stdlib path
    pub fn new(stdlib_path: impl Into<PathBuf>) -> Self {
        Self {
            stdlib_path: stdlib_path.into(),
            ..Default::default()
        }
    }

    /// Sets the output path
    pub fn with_output(mut self, path: impl Into<PathBuf>) -> Self {
        self.output_path = path.into();
        self
    }

    /// Enables debug info
    pub fn with_debug_info(mut self) -> Self {
        self.debug_info = true;
        self
    }

    /// Enables source maps
    pub fn with_source_maps(mut self) -> Self {
        self.source_maps = true;
        self
    }

    /// Configures a persistent per-module `.vbcm` cache directory.
    pub fn with_module_cache_dir(mut self, dir: impl Into<PathBuf>) -> Self {
        self.module_cache_dir = Some(dir.into());
        self
    }
}

/// Result of stdlib compilation
#[derive(Debug, Clone)]
pub struct StdlibCompilationResult {
    /// Number of modules compiled
    pub modules_compiled: usize,
    /// Number of functions compiled
    pub functions_compiled: usize,
    /// Wall time of the producing entry point. `precompile_stdlib` includes
    /// source snapshot, sidecars, publication and receipt verification.
    pub total_time: Duration,
    /// Shared compiler profile for the same producing entry point.
    pub profile: crate::compilation_metrics::CompilationProfileReport,
    /// Time per module (module name -> duration)
    pub module_times: HashMap<String, Duration>,
    /// Output archive path
    pub output_path: PathBuf,
    /// Output archive size in bytes
    pub output_size: u64,
    /// Unsupported operations reported by VBC generation, sorted by source
    /// module and location. A successful archive publication may contain them.
    pub unavailable_operations: List<verum_vbc::codegen::context::UnavailableOperation>,
    /// Any warnings generated
    pub warnings: List<Diagnostic>,
    /// Any errors generated (in strict mode)
    pub errors: List<Diagnostic>,
}

impl StdlibCompilationResult {
    /// Count lexical owners, not archive groups or callers of the same operation.
    pub fn unavailable_module_count(&self) -> usize {
        self.unavailable_operations
            .as_slice()
            .chunk_by(|a, b| a.module == b.module)
            .count()
    }

    /// The bootstrap tool and the verbose CLI publish the same report. A
    /// missing line must be distinguishable from a verified empty roster.
    pub fn unavailable_report_line(&self) -> verum_common::Text {
        let report = serde_json::json!({
            "affected_modules": self.unavailable_module_count(),
            "operations": self.unavailable_operations,
        });
        format!("[stdlib-unavailable] {report}").into()
    }
}

/// Module definition for stdlib
#[derive(Debug, Clone)]
pub struct StdlibModule {
    /// Module name (e.g., "core", "collections.list")
    pub name: String,
    /// Source files in this module
    pub source_files: Vec<PathBuf>,
    /// Dependencies (other module names)
    pub dependencies: Vec<String>,
}

/// Build an index of all publicly exported items (functions, types) per module path.
///
/// This index is used for import validation to check that imported items actually exist.
/// The key is the module path (e.g., "core.memory") and the value is a set of exported names.
///
/// The submodule path is derived from the file name:
/// - "core/memory.vr" -> "core.memory"
/// - "core/mod.vr" -> "core" (mod.vr exports to parent module)
pub fn build_export_index(
    all_modules: &[(String, Vec<(PathBuf, verum_ast::Module)>)],
) -> ModuleExportsIndex {
    let owned: Vec<_> = all_modules
        .iter()
        .flat_map(|(group, files)| {
            files.iter().map(move |(path, ast)| {
                (
                    module_utils::source_file_module_path(group, path, ast),
                    path,
                    ast,
                )
            })
        })
        .collect();
    let sources: Vec<_> = owned
        .iter()
        .map(|(owner, path, ast)| (owner.as_str(), path.as_path(), *ast))
        .collect();
    build_owned_export_index(&sources)
}

/// Index exports using the exact source owners shared by declaration and body lowering.
pub fn build_owned_export_index(
    sources: &[(&str, &Path, &verum_ast::Module)],
) -> ModuleExportsIndex {
    let mut index: ModuleExportsIndex = HashMap::new();

    for (owner, file_path, ast_module) in sources {
        let submodule_path = (*owner).to_owned();

            // Collect exports from this AST module
            let exports = index
                .entry(submodule_path.clone())
                .or_insert_with(HashSet::new);

            for item in &ast_module.items {
                match &item.kind {
                    verum_ast::ItemKind::Function(func) => {
                        // Only public functions are importable
                        if matches!(func.visibility, verum_ast::Visibility::Public) {
                            exports.insert(func.name.name.to_string());
                        }
                    }
                    verum_ast::ItemKind::Type(type_decl) => {
                        // Only public types are importable
                        if matches!(type_decl.visibility, verum_ast::Visibility::Public) {
                            exports.insert(type_decl.name.name.to_string());
                        }
                    }
                    verum_ast::ItemKind::Const(const_decl) => {
                        // Only public constants are importable
                        if matches!(const_decl.visibility, verum_ast::Visibility::Public) {
                            exports.insert(const_decl.name.name.to_string());
                        }
                    }
                    verum_ast::ItemKind::Static(static_decl) => {
                        // Only public statics are importable
                        if matches!(static_decl.visibility, verum_ast::Visibility::Public) {
                            exports.insert(static_decl.name.name.to_string());
                        }
                    }
                    verum_ast::ItemKind::Protocol(protocol_decl) => {
                        // Only public protocols are importable
                        if matches!(protocol_decl.visibility, verum_ast::Visibility::Public) {
                            exports.insert(protocol_decl.name.name.to_string());
                        }
                    }
                    verum_ast::ItemKind::Mount(import_decl) => {
                        // Public imports are re-exports - add the imported items as exports
                        if matches!(import_decl.visibility, verum_ast::Visibility::Public) {
                            collect_import_exports(&import_decl.tree, exports);
                        }
                    }
                    verum_ast::ItemKind::ExternBlock(extern_block) => {
                        // Only export FFI functions that are explicitly marked public
                        // This maintains semantic honesty - extern functions are private by default
                        for func in extern_block.functions.iter() {
                            if matches!(func.visibility, verum_ast::Visibility::Public) {
                                exports.insert(func.name.name.to_string());
                            }
                        }
                    }
                    verum_ast::ItemKind::Axiom(axiom_decl) => {
                        // Axioms with a signature (generics/params/return) behave
                        // like callable declarations (e.g. `ua<A, B>(e: Equiv<A, B>)
                        // -> Path<Type>(A, B)` in `core.math.hott`). They must be
                        // importable across modules to support `mount core.math.hott.{ua}`.
                        if matches!(axiom_decl.visibility, verum_ast::Visibility::Public) {
                            exports.insert(axiom_decl.name.name.to_string());
                        }
                    }
                    // Proof declarations are callable the same way axioms
                    // are — `public theorem msfs_lemma_3_4_outputs_in_s_s_global`
                    // was mounted by two corpus files and reported E401
                    // ("phantom") while sitting in plain sight at its
                    // declaration, because these arms were missing and the
                    // silent `_ => {}` swallowed the form.
                    verum_ast::ItemKind::Theorem(proof_decl)
                    | verum_ast::ItemKind::Lemma(proof_decl)
                    | verum_ast::ItemKind::Corollary(proof_decl) => {
                        if matches!(proof_decl.visibility, verum_ast::Visibility::Public) {
                            exports.insert(proof_decl.name.name.to_string());
                        }
                    }
                    _ => {}
                }
            }

            // EXPORT-INDEX ORACLE.  `VERUM_TRACE_EXPORTS=<substring>`
            // prints what this file actually contributed, keyed by the
            // path a `mount` will look up.  The question it answers is
            // "why is a public declaration not importable" — and the
            // answer is nearly always that the file contributing the
            // name is keyed under a DIFFERENT path than the one the
            // mount spells, or that its declaration form is not in the
            // match above (which ends in a silent `_ => {}`).
            if let Ok(want) = std::env::var("VERUM_TRACE_EXPORTS")
                && submodule_path.contains(want.as_str())
            {
                let mut names: Vec<&str> = exports.iter().map(String::as_str).collect();
                names.sort_unstable();
                eprintln!(
                    "[exports] {} <- {} : {} name(s) {:?}",
                    submodule_path,
                    file_path.display(),
                    names.len(),
                    names
                );
                let forms: Vec<&str> = ast_module
                    .items
                    .iter()
                    .map(|i| match &i.kind {
                        verum_ast::ItemKind::Function(_) => "fn",
                        verum_ast::ItemKind::Type(_) => "type",
                        verum_ast::ItemKind::Protocol(_) => "protocol",
                        verum_ast::ItemKind::Axiom(_) => "axiom",
                        verum_ast::ItemKind::Theorem(_) => "theorem",
                        verum_ast::ItemKind::Lemma(_) => "lemma",
                        verum_ast::ItemKind::Impl(_) => "impl",
                        verum_ast::ItemKind::Mount(_) => "mount",
                        verum_ast::ItemKind::Const(_) => "const",
                        verum_ast::ItemKind::Static(_) => "static",
                        _ => "other",
                    })
                    .collect();
                eprintln!("[exports]   items in AST: {:?}", forms);
            }
    }


    index
}

/// Recursively collect exported item names from an import tree.
///
/// For `public import foo.{Bar, Baz as B}`:
/// - Bar is exported as "Bar"
/// - Baz is exported as "B" (using alias)
fn collect_import_exports(tree: &verum_ast::MountTree, exports: &mut HashSet<String>) {
    use verum_ast::MountTreeKind;
    use verum_ast::ty::PathSegment;

    match &tree.kind {
        MountTreeKind::Path(path) => {
            // Single item import: `import foo.Bar` or `import foo.Bar as Baz`
            // The last segment is the item name, unless aliased
            if let Some(alias) = &tree.alias.as_ref() {
                exports.insert(alias.name.to_string());
            } else if let Some(last_segment) = path.segments.last() {
                if let PathSegment::Name(ident) = last_segment {
                    exports.insert(ident.name.to_string());
                }
            }
        }
        MountTreeKind::Glob(_) => {
            // Glob imports re-export everything from the source module
            // We can't statically know what items are exported without
            // resolving the source module first. For now, skip these.
            // The validation will handle them separately.
        }
        MountTreeKind::Nested { prefix: _, trees } => {
            // Nested imports: `import foo.{Bar, Baz, inner.Qux}`
            // Recursively collect from each sub-tree
            for sub_tree in trees.iter() {
                collect_import_exports(sub_tree, exports);
            }
        }
        // #5 / P1.5 — file-relative mount: only the alias (if
        // any) becomes a name in the importing scope; the
        // file's own exports are visible through the alias's
        // module-namespace, not through this collector.
        MountTreeKind::File { .. } => {
            if let Some(alias) = &tree.alias.as_ref() {
                exports.insert(alias.name.to_string());
            }
        }
    }
}

/// Resolve a relative import path to an absolute module path.
///
/// When `is_prefix` is true, all segments are treated as module path (no item extraction).
/// When `is_prefix` is false, the last segment is treated as the item name.
///
/// Examples:
/// - `.memory` in module `core` with is_prefix=true -> `core.memory`, None
/// - `.memory.size_of` in module `core` with is_prefix=false -> `core.memory`, Some("size_of")
/// - `super.super.mem.allocator` in module `core` -> `mem.allocator`
fn resolve_import_path(
    import_path: &verum_ast::ty::Path,
    current_module: &str,
    is_prefix: bool,
) -> Option<(String, Option<String>)> {
    use verum_ast::ty::PathSegment;

    if import_path.segments.is_empty() {
        return None;
    }

    let mut module_parts: Vec<String> = Vec::new();
    let mut item_name: Option<String> = None;
    let mut is_relative = false;
    let mut super_count = 0;

    // Process path segments
    for (i, segment) in import_path.segments.iter().enumerate() {
        match segment {
            PathSegment::Relative => {
                is_relative = true;
            }
            PathSegment::Super => {
                super_count += 1;
            }
            PathSegment::Name(ident) => {
                // Last segment is the item name (unless this is a prefix path)
                if !is_prefix && i == import_path.segments.len() - 1 {
                    item_name = Some(ident.name.to_string());
                } else {
                    module_parts.push(ident.name.to_string());
                }
            }
            PathSegment::Cog => {
                // Crate root - start fresh
                module_parts.clear();
            }
            PathSegment::SelfValue => {
                // Self refers to current module
            }
        }
    }

    // Resolve relative paths
    let resolved_module = if is_relative || super_count > 0 {
        let current_parts: Vec<&str> = current_module.split('.').collect();

        // Apply super navigation
        let remaining = if super_count > 0 {
            current_parts
                .get(..current_parts.len().saturating_sub(super_count))
                .unwrap_or(&[])
                .to_vec()
        } else {
            current_parts.clone()
        };

        // Combine with relative path
        let mut result: Vec<String> = remaining.iter().map(|s| s.to_string()).collect();
        result.extend(module_parts);
        result.join(".")
    } else {
        module_parts.join(".")
    };

    Some((resolved_module, item_name))
}

/// Validate imports and collect errors for missing items.
///
/// Returns a list of (module_path, item_name, similar_names, span) tuples for items that don't exist.
pub fn validate_imports(
    all_modules: &[(String, Vec<(PathBuf, verum_ast::Module)>)],
    export_index: &ModuleExportsIndex,
    target: &TargetConfig,
) -> Vec<(String, String, String, verum_ast::Span)> {
    let owned: Vec<_> = all_modules
        .iter()
        .flat_map(|(group, files)| {
            files.iter().map(move |(path, ast)| {
                (module_utils::source_file_module_path(group, path, ast), ast)
            })
        })
        .collect();
    let sources: Vec<_> = owned
        .iter()
        .map(|(owner, ast)| (owner.as_str(), *ast))
        .collect();
    validate_owned_imports(&sources, export_index, target)
}

/// Validate mounts in their declaration-owned source scopes.
pub fn validate_owned_imports(
    sources: &[(&str, &verum_ast::Module)],
    export_index: &ModuleExportsIndex,
    target: &TargetConfig,
) -> Vec<(String, String, String, verum_ast::Span)> {
    let mut errors = Vec::new();

    for (current_module, ast_module) in sources {
            for item in &ast_module.items {
                if let verum_ast::ItemKind::Mount(import_decl) = &item.kind {
                    validate_import_tree(
                        &import_decl.tree,
                        &current_module,
                        export_index,
                        target,
                        &mut errors,
                    );
                }
            }
    }


    errors
}

/// Recursively validate an import tree.
fn validate_import_tree(
    tree: &verum_ast::MountTree,
    current_module: &str,
    export_index: &ModuleExportsIndex,
    target: &TargetConfig,
    errors: &mut Vec<(String, String, String, verum_ast::Span)>,
) {
    use verum_ast::decl::MountTreeKind;

    match &tree.kind {
        MountTreeKind::Path(path) => {
            // Single import like `.memory.size_of`
            // is_prefix=false because the last segment is the item name
            if let Some((module_path, Some(item_name))) =
                resolve_import_path(path, current_module, false)
            {
                // Check if module exists
                if let Some(exports) = export_index.get(&module_path) {
                    // Check if item exists in module
                    if !exports.contains(&item_name) {
                        // Find similar names for suggestion
                        let similar: Vec<String> = exports
                            .iter()
                            .filter(|name| {
                                // Simple similarity check - same prefix or edit distance
                                name.starts_with(&item_name[..item_name.len().clamp(1, 3)])
                                    || item_name.starts_with(&name[..name.len().clamp(1, 3)])
                            })
                            .take(3)
                            .cloned()
                            .collect();

                        errors.push((module_path, item_name, similar.join(", "), tree.span));
                    }
                } else {
                    // Module doesn't exist in export index - check if it's a platform-specific
                    // module that wasn't compiled for the current target
                    if module_utils::should_compile_module_for_target(&module_path, target) {
                        // Module should exist but doesn't - report error
                        errors.push((module_path.clone(), item_name, String::new(), tree.span));
                    }
                    // If module is platform-specific and not for current target, skip error
                }
            }
        }
        MountTreeKind::Glob(_path) => {
            // Glob imports are harder to validate - skip for now
        }
        MountTreeKind::Nested { prefix, trees } => {
            // Resolve the module path from prefix (is_prefix=true to treat entire path as module)
            if let Some((module_path, _)) = resolve_import_path(prefix, current_module, true) {
                // Check if module is platform-specific and not for current target
                // If so, skip all nested imports
                if !module_utils::should_compile_module_for_target(&module_path, target) {
                    return;
                }

                // Validate each nested import
                for nested_tree in trees.iter() {
                    // For nested imports, the item name is directly in the tree
                    if let MountTreeKind::Path(item_path) = &nested_tree.kind {
                        if let Some(ident) = item_path.as_ident() {
                            let item_name = ident.name.to_string();

                            // Check if module exists
                            if let Some(exports) = export_index.get(&module_path) {
                                // Check if item exists in module
                                if !exports.contains(&item_name) {
                                    let similar: Vec<String> = exports
                                        .iter()
                                        .filter(|name| {
                                            name.starts_with(
                                                &item_name[..item_name.len().clamp(1, 3)],
                                            ) || item_name
                                                .starts_with(&name[..name.len().clamp(1, 3)])
                                        })
                                        .take(3)
                                        .cloned()
                                        .collect();

                                    errors.push((
                                        module_path.clone(),
                                        item_name,
                                        similar.join(", "),
                                        nested_tree.span,
                                    ));
                                }
                            } else {
                                // Module doesn't exist in export index - check if platform-specific
                                if module_utils::should_compile_module_for_target(
                                    &module_path,
                                    target,
                                ) {
                                    errors.push((
                                        module_path.clone(),
                                        item_name,
                                        String::new(),
                                        nested_tree.span,
                                    ));
                                }
                            }
                        }
                    } else {
                        // Recursively validate nested trees
                        validate_import_tree(
                            nested_tree,
                            current_module,
                            export_index,
                            target,
                            errors,
                        );
                    }
                }
            }
        }
        // #5 / P1.5 — file-relative mounts are validated by
        // the session loader (which reads the .vr file before
        // the import-validation pass runs). No module-export
        // table to consult here.
        MountTreeKind::File { .. } => {}
    }
}

/// Reachability check on the current stdlib dep graph: does `from`
/// already transitively reach `to` via existing `dependencies` edges?
/// Used by `augment_dependencies_from_mounts` to drop derived edges
/// that would introduce a new cycle.  BFS with visited-set;
/// terminates in O(V + E) which is tiny for the stdlib graph (~100
/// modules, ~500 edges).
fn reaches(
    modules: &HashMap<String, StdlibModule>,
    from: &str,
    to: &str,
) -> bool {
    if from == to {
        return true;
    }
    let mut queue: std::collections::VecDeque<String> =
        std::collections::VecDeque::new();
    let mut visited: HashSet<String> = HashSet::new();
    queue.push_back(from.to_string());
    visited.insert(from.to_string());
    while let Some(cur) = queue.pop_front() {
        if let Some(m) = modules.get(&cur) {
            for dep in &m.dependencies {
                if dep == to {
                    return true;
                }
                if visited.insert(dep.clone()) {
                    queue.push_back(dep.clone());
                }
            }
        }
    }
    false
}

/// One source check owns its inputs until the parser consumes them. Keep
/// physical paths here, even when diagnostics report a different source root.
/// Archive construction and standalone discovery retain their live reads.
#[derive(Debug)]
pub(crate) struct StdlibInputs {
    selected: Option<Map<PathBuf, Text>>,
    #[cfg(test)]
    pub(crate) reads: Map<PathBuf, usize>,
}

impl StdlibInputs {
    fn read(&mut self, path: &Path) -> std::io::Result<Text> {
        #[cfg(test)]
        {
            let count = self.reads.get_borrowed(path).copied().unwrap_or(0);
            self.reads.insert(path.to_path_buf(), count + 1);
        }
        std::fs::read_to_string(path).map(Text::from)
    }

    pub(crate) fn consume(&mut self, path: &PathBuf, entry: bool) -> anyhow::Result<Text> {
        let Some(selected) = &mut self.selected else {
            return Ok(self.read(path)?);
        };
        // A missing observation (including a second consume) is an error.
        // Reloading here could mix the graph of one revision with another AST.
        let source = selected.remove(path).ok_or_else(|| {
            anyhow::anyhow!("missing selected stdlib source: {}", path.display())
        })?;
        if entry {
            // Reobserve the checked file at handoff. Session also compares it
            // against the earlier physical snapshot which owns the FileId.
            anyhow::ensure!(self.read(path)? == source, "source changed during compilation: {}", path.display());
        }
        Ok(source)
    }
}

/// Resolves stdlib modules and their dependencies
#[derive(Debug)]
pub struct StdlibModuleResolver {
    /// Root stdlib path
    stdlib_path: PathBuf,
    /// Editable source tree corresponding to an immutable build snapshot.
    source_origin: Option<PathBuf>,
    /// Discovered modules
    modules: HashMap<String, StdlibModule>,
    /// Compilation order (topologically sorted)
    compilation_order: Vec<String>,
    /// The same target configuration used to compile the selected sources.
    target: TargetConfig,
}

impl StdlibModuleResolver {
    /// Creates a new resolver for the given stdlib path
    pub fn new(stdlib_path: impl Into<PathBuf>) -> Self {
        Self::with_target(stdlib_path, TargetConfig::host())
    }

    pub fn with_target(stdlib_path: impl Into<PathBuf>, target: TargetConfig) -> Self {
        Self {
            stdlib_path: stdlib_path.into(),
            source_origin: None,
            modules: HashMap::new(),
            compilation_order: Vec::new(),
            target,
        }
    }

    /// Discovers all modules in the stdlib directory
    pub fn discover(&mut self) -> Result<(), CompilationError> {
        self.discover_with_origin(None, false).map(drop)
    }

    pub(crate) fn discover_with_origin(
        &mut self,
        origin: Option<&Path>,
        checking_entry: bool,
    ) -> Result<StdlibInputs, CompilationError> {
        self.source_origin = origin.map(Path::to_path_buf);
        let stdlib_path = self.stdlib_path.clone();
        self.modules.clear();
        self.compilation_order.clear();
        let mut staged = Self::with_target(stdlib_path.clone(), self.target.clone());
        staged.source_origin.clone_from(&self.source_origin);
        let mut inputs = StdlibInputs {
            selected: checking_entry.then(Map::new),
            #[cfg(test)]
            reads: Map::new(),
        };
        staged.discover_modules(&stdlib_path, "", module_utils::SourceModuleSelection::unrestricted(), &mut inputs)?;
        staged.resolve_dependencies(&mut inputs)?;
        staged.compute_compilation_order()?;
        self.modules = staged.modules;
        self.compilation_order = staged.compilation_order;
        Ok(inputs)
    }

    /// Translate only paths inside this snapshot. File I/O always uses the physical path.
    pub(crate) fn source_path<'a>(&self, path: &'a Path) -> std::borrow::Cow<'a, Path> {
        if let Some(origin) = &self.source_origin
            && let Ok(relative) = path.strip_prefix(&self.stdlib_path)
        {
            return origin.join(relative).into();
        }
        path.into()
    }

    /// Recursively discovers modules
    fn discover_modules(
        &mut self,
        dir: &Path,
        prefix: &str,
        inherited: module_utils::SourceModuleSelection,
        inputs: &mut StdlibInputs,
    ) -> Result<(), CompilationError> {
        if !dir.is_dir() {
            return Err(CompilationError::new(
                CompilationErrorKind::IoError,
                format!("Not a directory: {}", self.source_path(dir).display()),
            ));
        }

        let owner = if prefix.is_empty() { "core" } else { prefix };
        let header = dir.join("mod.vr");
        let mut selection = if header.is_file() {
            self.source_selection(&header, owner, inputs)?
        } else { module_utils::SourceModuleSelection::unrestricted() };
        selection.intersect(inherited);
        if !selection.include { return Ok(()); }

        let entries = std::fs::read_dir(dir).map_err(|e| {
            CompilationError::new(
                CompilationErrorKind::IoError,
                format!("Failed to read directory {}: {}", self.source_path(dir).display(), e),
            )
        })?;

        let mut vr_files = Vec::new();
        let mut subdirs = Vec::new();

        for entry in entries {
            let entry = entry.map_err(|e| {
                CompilationError::new(
                    CompilationErrorKind::IoError,
                    format!("Failed to read entry: {}", e),
                )
            })?;

            let path = entry.path();
            let name = entry.file_name().to_string_lossy().to_string();

            if path.is_dir() {
                // Skip hidden directories and __pycache__ etc., and skip
                // `target/` trees — codegen/test-harness OUTPUT, not
                // stdlib source.  This walker is the one that feeds
                // module COMPILATION: sweeping `core/target/test/`
                // compiled `test_*_merged.vr` harness residue as if it
                // were stdlib (garbage type context — 355 of the 580
                // global-intern field fallbacks traced 2026-07-05) and
                // perturbed the precompile content hash on every test
                // run.  Twin guards live in `precompile.rs`'s walkers.
                if !name.starts_with('.') && !name.starts_with('_') && name != "target"
                    && selection.includes_child(&name) {
                    subdirs.push((path, name));
                }
            } else if path.extension().map_or(false, |e| e == "vr") {
                let stem = path.file_stem().and_then(|name| name.to_str()).unwrap_or_default();
                if stem != "mod" {
                    if !selection.includes_child(stem) {
                        continue;
                    }
                    let file_owner = format!("{owner}.{stem}");
                    if !self.source_selection(&path, &file_owner, inputs)?.include { continue; }
                }
                vr_files.push(path);
            }
        }

        // If there are .vr files, this is a module
        if !vr_files.is_empty() {
            let module_name = if prefix.is_empty() {
                // Root module (stdlib itself) - use "core" as canonical prefix
                "core".to_string()
            } else {
                prefix.to_string()
            };

            // Sort files for deterministic compilation order:
            // 1. mod.vr first (module definition)
            // 2. alphabetically (e.g., intrinsics.vr before thread.vr)
            // This ensures constants/functions are defined before they're imported
            vr_files.sort_by(|a, b| {
                let a_name = a.file_name().and_then(|n| n.to_str()).unwrap_or("");
                let b_name = b.file_name().and_then(|n| n.to_str()).unwrap_or("");
                if a_name == "mod.vr" {
                    std::cmp::Ordering::Less
                } else if b_name == "mod.vr" {
                    std::cmp::Ordering::Greater
                } else {
                    a.cmp(b)
                }
            });

            self.modules.insert(
                module_name.clone(),
                StdlibModule {
                    name: module_name,
                    source_files: vr_files,
                    dependencies: Vec::new(), // Will be resolved later
                },
            );
        }

        // Process subdirectories
        for (subdir, name) in subdirs {
            let new_prefix = if prefix.is_empty() {
                // Root level subdirs get "core." prefix (e.g., simd -> core.simd)
                format!("core.{}", name)
            } else {
                format!("{}.{}", prefix, name)
            };

            self.discover_modules(&subdir, &new_prefix, selection.for_child(&name), inputs)?;
        }

        Ok(())
    }

    fn source_selection(
        &self,
        path: &Path,
        owner: &str,
        inputs: &mut StdlibInputs,
    ) -> Result<module_utils::SourceModuleSelection, CompilationError> {
        let source = inputs.read(path).map_err(|error| CompilationError::new(
            CompilationErrorKind::IoError, format!("cannot read {}: {error}", self.source_path(path).display()),
        ))?;
        let selection = module_utils::source_module_selection(source.as_str(), owner, &self.target).map_err(|error|
            CompilationError::new(CompilationErrorKind::ParseError, format!("{}: {error}", self.source_path(path).display())))?;
        if selection.include && let Some(selected) = &mut inputs.selected {
            selected.insert(path.to_path_buf(), source);
        }
        Ok(selection)
    }

    /// Resolves dependencies between modules by analyzing imports.
    /// Dependencies may only name modules retained by source selection.
    fn resolve_dependencies(&mut self, inputs: &mut StdlibInputs) -> Result<(), CompilationError> {

        // Known dependency structure for stdlib
        // This is based on the module analysis done earlier
        // IMPORTANT: All modules must be listed here with correct dependencies
        // to ensure proper compilation order for cross-module constant/function references
        // IMPORTANT: Dependency order is based on actual imports analysis.
        // The order is designed to avoid circular dependencies.
        //

        // Compilation order: sys.* -> mem -> core -> sync -> text -> collections -> ...
        //

        // Key insight: `mem` does NOT import from `core` or `sync` - it only uses
        // builtins (Maybe, Result) and sys.* for platform-specific memory operations.
        // Meanwhile, `core/memory.vr` imports cbgr_alloc from `mem/allocator.vr`.
        // All module names now use "core." prefix to match import paths
        let known_deps: HashMap<&str, Vec<&str>> = [
            // core is the root module (core/mod.vr)
            ("core", vec![]),
            // sys module is the lowest level - defines shared constants (ORDERING_* etc.)
            // and intrinsics that platform-specific submodules need
            ("core.sys", vec!["core"]),
            // sys submodules depend on sys for constants like ORDERING_ACQUIRE
            ("core.sys.linux", vec!["core.sys"]),
            ("core.sys.darwin", vec!["core.sys"]),
            ("core.sys.windows", vec!["core.sys"]),
            // mem module depends only on sys.* for mmap/VirtualAlloc (NOT core/sync)
            (
                "core.mem",
                vec![
                    "core.sys",
                    "core.sys.linux",
                    "core.sys.darwin",
                    "core.sys.windows",
                ],
            ),
            // base depends on core AND core.mem because core/base/memory.vr
            // imports cbgr_alloc / cbgr_alloc_zeroed / cbgr_dealloc / cbgr_realloc
            // from core.mem.allocator (line 21 of memory.vr). Without this
            // dependency edge, core.base can compile BEFORE core.mem in topological
            // order, leaving cbgr_alloc unresolved when try_alloc's body compiles.
            // The stubbed try_alloc is then never exported, which cascades into
            // every module that depends on core.base — List.try_with_capacity,
            // List.try_resize_buffer, Map.try_resize, Text.try_with_capacity all
            // get stubbed at codegen, panic at runtime with FunctionNotFound (AOT)
            // or null-deref at FatRef.is_null pc=0 (interpreter). Documented in
            // task #200; runtime regression anchor in
            // vcs/differential/cross-impl/diff_list_try_with_capacity_runtime.vr.
            ("core.base", vec!["core", "core.mem"]),
            // sync depends on base
            ("core.sync", vec!["core.base"]),
            // text imports sys_write from sys.*
            (
                "core.text",
                vec![
                    "core.base",
                    "core.sys.linux",
                    "core.sys.darwin",
                    "core.sys.windows",
                ],
            ),
            // collections uses base and text
            ("core.collections", vec!["core.base", "core.text"]),
            // io uses sys.* for file operations
            (
                "core.io",
                vec![
                    "core.base",
                    "core.text",
                    "core.collections",
                    "core.sys.linux",
                    "core.sys.darwin",
                    "core.sys.windows",
                ],
            ),
            // time depends on sys submodules for monotonic_nanos, realtime_nanos, etc.
            (
                "core.time",
                vec![
                    "core.base",
                    "core.sys.linux",
                    "core.sys.darwin",
                    "core.sys.windows",
                ],
            ),
            // intrinsics is low-level
            ("core.intrinsics", vec!["core"]),
            // simd depends on base types and intrinsics
            ("core.simd", vec!["core.base", "core.intrinsics"]),
            // math depends on base, simd for optimized operations
            ("core.math", vec!["core.base", "core.simd"]),
            // async depends on sys for io_engine
            (
                "core.async",
                vec![
                    "core.base",
                    "core.collections",
                    "core.io",
                    "core.sync",
                    "core.time",
                    "core.sys",
                ],
            ),
            // runtime depends on base, mem, sync for thread/task management
            (
                "core.runtime",
                vec![
                    "core.base",
                    "core.mem",
                    "core.sync",
                    "core.time",
                    "core.sys",
                    "core.async",
                ],
            ),
            // term depends on sys, io, text, collections, sync, time (Layer 3.5)
            (
                "core.term",
                vec![
                    "core.base",
                    "core.text",
                    "core.collections",
                    "core.io",
                    "core.sync",
                    "core.time",
                    "core.sys",
                    "core.sys.linux",
                    "core.sys.darwin",
                    "core.sys.windows",
                ],
            ),
            (
                "core.net",
                vec!["core.base", "core.io", "core.async", "core.sys"],
            ),
            ("core.meta", vec!["core.base"]),
            ("core.cognitive", vec!["core.base", "core.collections"]),
        ]
        .into_iter()
        .collect();

        // Source discovery is the authority for which target modules exist.
        let available: HashSet<_> = self.modules.keys().cloned().collect();
        for (name, deps) in known_deps {
            if let Some(module) = self.modules.get_mut(name) {
                module.dependencies = deps
                    .iter()
                    .filter(|dep| available.contains(**dep))
                    .map(|s| s.to_string())
                    .collect();
            }
        }

        // ====================================================================
        // FUNDAMENTAL ARCHITECTURAL FIX — augment hardcoded deps with
        // auto-derived dependencies from `mount` declarations.
        //
        // The hardcoded `known_deps` table above lists each top-level
        // stdlib module's deps. It's authored by hand and drifts every
        // time a module adds a new mount target. Pre-fix the table did
        // not list `core.intrinsics` as a dep of `core.sys` / `core.mem` /
        // `core.base` / `core.async` / `core.io` / `core.text` / `core.runtime`
        // — yet every one of these mounts `core.intrinsics.runtime.os.*` or
        // `core.intrinsics.*` for raw syscalls, allocator hooks, atomic
        // ops, etc. The missing dep let the topological sort place
        // (e.g.) `core.sys` BEFORE `core.intrinsics`, leaving the
        // `@intrinsic`-decorated raw symbols un-registered in the shared
        // function-id table at the time the consumer's mount-resolution
        // ran. Consumer wrappers (e.g. `SysTimeOpsInstant.now` →
        // `__time_monotonic_nanos_raw`) then compiled to lenient
        // panic-stubs firing at runtime with
        // `[lenient] X compiled to panic-stub: undefined function: __Y_raw`.
        //
        // The scan below mechanically derives the dependency edges from
        // each module's source. It uses a lightweight regex (no full
        // parse) so it runs in <10 ms per module on the full stdlib
        // (~2540 files). Self-deps and unknown targets are filtered.
        // Detected cycles surface in `compute_compilation_order`'s
        // existing diagnostic — the architectural intent is that
        // `core.intrinsics` consumers all add the edge automatically;
        // if the scan derives a cycle, it's a genuine bug in the source
        // (a mount that should be inverted), not a defect of this gate.
        // ====================================================================
        self.augment_dependencies_from_mounts(inputs)?;

        Ok(())
    }

    /// Scan every module's `.vr` source files for `mount <path>`
    /// declarations and add the implied top-level module dependency.
    /// Augments (never overwrites) the entries in `known_deps`. See the
    /// comment at the call site for the architectural rationale.
    fn augment_dependencies_from_mounts(&mut self, inputs: &mut StdlibInputs) -> Result<(), CompilationError> {
        // Foundation modules whose registered `@intrinsic`-decorated
        // declarations user-side codegen's mount-resolution looks up by
        // exact qualified name. When these compile BEFORE their
        // consumers, the lookup succeeds; when AFTER, consumer
        // wrappers compile to lenient panic-stubs (`undefined function:
        // __X_raw`). Forcing this dep edge is the architectural fix
        // for that class. See the in-loop comment for why we don't
        // force-edge every mount target.
        const FOUNDATION_DEPS_TO_FORCE: &[&str] = &[
            "core.intrinsics",
            // Sub-module of core.intrinsics: hosts the
            // `@intrinsic`-decorated raw-syscall declarations
            // (`__time_*_raw`, `__file_*_raw`, `__tcp_*_raw`, etc.)
            // that user-side mounts at `core.intrinsics.runtime.os.X`
            // resolve to. The discoverer registers it as its own
            // top-level module (separate from `core.intrinsics`), so
            // the cross-module dep edge has to name it explicitly.
            "core.intrinsics.runtime",
        ];
        // Cheap line-level regex: matches `mount core.X.Y.Z...` and
        // `public mount core.X.Y.Z...`, with optional leading whitespace.
        // The full grammar admits more forms (super., self., relative,
        // braces, aliases, file-mounts) — all of which we ignore: only
        // absolute-rooted `core.*` mounts produce stdlib-module edges,
        // and missing a relative-mount edge cannot mis-order topo-sort
        // because the relative target sits inside the same crate
        // already.
        // The first capture group is the dotted path up to (but not
        // including) any opening brace, `as`-alias, or semicolon.
        // Multi-line nested mounts (`mount core.X.{\n ...,\n};`) are
        // still captured for the prefix `core.X` on the opening line
        // — that's all we need for the dep edge.
        let mount_re = match regex::Regex::new(
            r"(?m)^\s*(?:public\s+)?mount\s+([a-zA-Z_][a-zA-Z0-9_.]*)",
        ) {
            Ok(re) => re,
            Err(e) => {
                return Err(CompilationError::new(
                    CompilationErrorKind::InternalError,
                    format!("augment_dependencies_from_mounts: regex build failed: {}", e),
                ));
            }
        };

        // Collect derived edges first (can't mutate self.modules while
        // borrowing source_files immutably).
        let mut derived_edges: Vec<(String, String)> = Vec::new();

        for (module_name, module) in self.modules.iter() {
            // Foundation modules `core` and `core.intrinsics` are the
            // umbrella re-exporters / raw-machine-op declarations.
            // Their mount statements legitimately forward-reference any
            // higher layer (e.g. `core/intrinsics/runtime/os.vr` mounts
            // `core.base.{Maybe, Result}` for return-type info), but
            // those reverse edges would create cycles in the topological
            // sort: core.sys → core.intrinsics → core.base → core.mem →
            // core.sys. The intrinsics module's `@intrinsic` declarations
            // are bodyless and don't actually depend on the mounted
            // types at codegen time — the type names are resolved lazily
            // at user-side typecheck. Skipping the mount scan for these
            // two foundation modules preserves the layered ordering
            // (intrinsics → sys → mem → base → …) intended by the
            // hardcoded baseline while still adding all the dep edges
            // for the higher-layer consumers.
            if module_name == "core"
                || module_name == "core.intrinsics"
                || module_name == "core.intrinsics.runtime"
            {
                continue;
            }
            for file in module.source_files.iter() {
                let live;
                let source = if let Some(selected) = &inputs.selected {
                    selected.get(file).ok_or_else(|| CompilationError::new(
                        CompilationErrorKind::IoError,
                        format!("missing selected stdlib source: {}", self.source_path(file).display()),
                    ))?
                } else {
                    let Ok(text) = inputs.read(file) else { continue }; // live scan is best-effort
                    live = text;
                    &live
                };
                for cap in mount_re.captures_iter(source.as_str()) {
                    let path = match cap.get(1) {
                        Some(m) => m.as_str(),
                        None => continue,
                    };
                    // Absolute `core.*` paths and `core`-relative stdlib paths
                    // (e.g. `mount net.tcp.{TcpStream};`, `mount base.{...};`)
                    // produce stdlib-module edges. Truly relative paths
                    // (`super.`, `self.`, `cog.`, `.`) remain intra-module.
                    let normalized: std::borrow::Cow<'_, str> = if path.starts_with("core.") {
                        std::borrow::Cow::Borrowed(path)
                    } else if let Some(first) = path.split('.').next()
                        && !first.is_empty()
                        && !matches!(first, "super" | "self" | "cog")
                        && self.modules.contains_key(&format!("core.{first}"))
                    {
                        std::borrow::Cow::Owned(format!("core.{path}"))
                    } else {
                        continue;
                    };
                    let path = normalized.as_ref();
                    // Extract the top-level module prefix
                    // (`core.X` — possibly `core.X.Y` for sub-modules
                    // that the discoverer registered separately, e.g.
                    // `core.sys.linux`). Walk from longest prefix to
                    // shortest until we hit a registered module name —
                    // that's the canonical dep target. Falls back to
                    // `core.<first-segment>` if nothing longer matches.
                    let segments: Vec<&str> = path.split('.').collect();
                    if segments.len() < 2 {
                        continue;
                    }
                    let mut target_module: Option<String> = None;
                    // Try longest prefix first (depth up to 3 — handles
                    // `core.sys.linux` and `core.database.sqlite`).
                    for depth in (2..=segments.len().min(4)).rev() {
                        let candidate: String = segments[..depth].join(".");
                        if self.modules.contains_key(&candidate) {
                            target_module = Some(candidate);
                            break;
                        }
                    }
                    let dep = match target_module {
                        Some(d) => d,
                        None => format!("core.{}", segments[1]),
                    };
                    if dep == *module_name {
                        continue; // self-dep
                    }
                    // Only keep deps to known modules — unknown targets
                    // (e.g. mount paths that don't match any
                    // discovered module) are skipped silently. They
                    // typically indicate an in-progress refactor or a
                    // path that resolves via re-export elsewhere.
                    if !self.modules.contains_key(&dep) {
                        continue;
                    }
                    // **FUNDAMENTAL augmentation rule** (replaces the
                    // earlier hardcoded FOUNDATION_DEPS_TO_FORCE gate):
                    //
                    // Always propose the edge.  Cycle detection is
                    // performed once after the full edge list is
                    // collected (see the apply-loop below); back-edges
                    // that would form a cycle get dropped DETERMINISTI-
                    // CALLY (consumer-side, so the cycle's "earliest"
                    // member ends up compiling first per the existing
                    // hardcoded baseline).
                    //
                    // This closes the panic-stub class universally —
                    // every `mount X.Y.{Z};` in stdlib code surfaces
                    // its dependency on X.Y to the topo sort, so X.Y's
                    // public functions are guaranteed registered when
                    // the consumer compiles.  Pre-fix, only consumers
                    // of `core.intrinsics` benefited from forced
                    // ordering; every other foundation utility
                    // (`core.random.secure`, `core.sys.common`,
                    // `core.base.protocols`, etc.) compiled in the
                    // arbitrary order dictated by the hardcoded
                    // baseline, surfacing as
                    //   `[lenient] X compiled to panic-stub: undefined
                    //    function: Y` whenever the consumer happened
                    // to come first.
                    derived_edges.push((module_name.clone(), dep));
                    let _ = FOUNDATION_DEPS_TO_FORCE; // (preserved for grep-discoverability of historical gate)
                }
            }
        }

        // Dedupe + cycle-tolerant apply.  Keep the hardcoded baseline
        // deps as-is; add a derived edge ONLY if it doesn't introduce a
        // new cycle (the stdlib has real mutual layer references —
        // `core.sys ↔ core.base ↔ core.mem ↔ core.sys` — that the
        // hardcoded baseline breaks arbitrarily; we mustn't re-introduce
        // those).
        //
        // Order matters: process edges in (consumer, dep) sorted order
        // so the dropped back-edges are deterministic across runs.
        let mut sorted_edges: Vec<(String, String)> = derived_edges
            .into_iter()
            .collect::<std::collections::HashSet<_>>()
            .into_iter()
            .collect();
        sorted_edges.sort();

        for (consumer, dep) in sorted_edges {
            if !self.modules.contains_key(&dep) {
                continue;
            }
            // Skip if the consumer module doesn't exist (already
            // filtered upstream but defense-in-depth).
            if !self.modules.contains_key(&consumer) {
                continue;
            }
            // Skip if the edge already exists (hardcoded or earlier-
            // derived).
            if self
                .modules
                .get(&consumer)
                .map(|m| m.dependencies.contains(&dep))
                .unwrap_or(false)
            {
                continue;
            }
            // Cycle check: would adding `consumer → dep` make `dep`
            // reach `consumer`?  If yes, the edge is a back-edge in
            // the existing partial order — dropping it preserves the
            // hardcoded baseline's cycle-break choice.  Cheap BFS
            // from `dep` over current dep edges; cap at modest depth
            // (the dep graph has ~100 modules in stdlib).
            if reaches(&self.modules, &dep, &consumer) {
                tracing::debug!(
                    "[stdlib] dropping derived dep edge {} → {} (would form cycle)",
                    consumer,
                    dep
                );
                continue;
            }
            if let Some(module) = self.modules.get_mut(&consumer) {
                module.dependencies.push(dep);
            }
        }

        Ok(())
    }

    /// Computes topological sort of modules for compilation order
    fn compute_compilation_order(&mut self) -> Result<(), CompilationError> {
        let mut visited = HashSet::new();
        let mut temp_mark = HashSet::new();
        let mut order = Vec::new();

        fn visit(
            name: &str,
            modules: &HashMap<String, StdlibModule>,
            visited: &mut HashSet<String>,
            temp_mark: &mut HashSet<String>,
            order: &mut Vec<String>,
        ) -> Result<(), CompilationError> {
            if visited.contains(name) {
                return Ok(());
            }
            if temp_mark.contains(name) {
                return Err(CompilationError::new(
                    CompilationErrorKind::InternalError,
                    format!("Circular dependency detected involving module: {}", name),
                ));
            }

            temp_mark.insert(name.to_string());

            if let Some(module) = modules.get(name) {
                for dep in &module.dependencies {
                    visit(dep, modules, visited, temp_mark, order)?;
                }
            }

            temp_mark.remove(name);
            visited.insert(name.to_string());
            order.push(name.to_string());

            Ok(())
        }

        let mut module_names: Vec<String> = self.modules.keys().cloned().collect();
        // ARCHIVE-SERIALIZE-DETERMINISM-1: the DFS start order was raw
        // HashMap iteration — per-process dice that reordered the WHOLE
        // archive (byte-diff: two bakes diverged from byte 16, 12.1M of
        // 14.4M bytes differing — wholesale module reordering). Sorted
        // starts make the topo order (and thus the archive layout, the
        // metadata walk, and every downstream order-sensitive consumer)
        // bake-stable. Dependencies are declaration-ordered Vecs and
        // need no sort.
        module_names.sort();
        for name in &module_names {
            visit(
                name,
                &self.modules,
                &mut visited,
                &mut temp_mark,
                &mut order,
            )?;
        }

        self.compilation_order = order;
        // Diagnostic: surface the resolved order under `RUST_LOG=info` so
        // dependency-edge edits (#200 audit) are visible without grepping
        // a huge trace. Logged once per discover() call, at info level.
        tracing::info!(
            "[stdlib] compilation order ({} modules): {}",
            self.compilation_order.len(),
            self.compilation_order.join(" -> ")
        );
        Ok(())
    }

    /// Returns modules already selected by their source declarations and target.
    pub fn modules_in_order(&self) -> Vec<&StdlibModule> {
        self.compilation_order
            .iter()
            .filter_map(|name| self.modules.get(name))
            .collect()
    }

    /// Returns the total number of modules
    pub fn module_count(&self) -> usize {
        self.modules.len()
    }

    /// Returns a reference to the compilation order (topologically sorted module names).
    pub fn compilation_order(&self) -> &[String] {
        &self.compilation_order
    }

    /// Returns a module by name, if it exists.
    pub fn get_module(&self, name: &str) -> Option<&StdlibModule> {
        self.modules.get(name)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_stdlib_config_default() {
        let config = CoreConfig::default();
        assert_eq!(config.stdlib_path, PathBuf::from("stdlib"));
        assert_eq!(config.optimization_level, 2);
    }

    #[test]
    fn test_stdlib_config_builder() {
        let config = CoreConfig::new("custom/stdlib")
            .with_output("target/custom.vbca")
            .with_debug_info()
            .with_source_maps();

        assert_eq!(config.stdlib_path, PathBuf::from("custom/stdlib"));
        assert_eq!(config.output_path, PathBuf::from("target/custom.vbca"));
        assert!(config.debug_info);
        assert!(config.source_maps);
    }
}
