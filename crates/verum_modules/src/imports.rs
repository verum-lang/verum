//! Import resolution for modules.
//!
//! Resolves import statements (mount/import) to actual items in modules.
//! Supports single imports, glob imports (path.*), nested imports (path.{A, B}),
//! and renamed imports (path.X as Y). Visibility is checked during resolution
//! to ensure only accessible items are imported.

use crate::error::{ModuleError, ModuleResult};
use crate::exports::{ExportKind, ExportTable};
use crate::path::{ModuleId, ModulePath};
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use verum_ast::{MountDecl, MountTree, MountTreeKind, Path, PathSegment, Span};
use verum_common::{List, Map, Maybe, Text};

/// Convert an AST Path to a ModulePath.
///
/// This function extracts the path segments from an AST Path and converts
/// them to a ModulePath suitable for module resolution. It properly handles:
/// - Named segments (identifiers)
/// - Generic arguments (ignored for module paths)
/// - Self/super/crate keywords
///
/// Converts an AST Path to a ModulePath. Module paths follow hierarchical
/// structure: absolute paths start from crate root (crate.*), relative paths
/// use self/super/direct names. Path segments are dot-separated identifiers.
pub fn path_to_module_path(path: &Path) -> ModulePath {
    let mut segments = List::new();

    for segment in &path.segments {
        match segment {
            PathSegment::Name(ident) => {
                segments.push(ident.name.clone());
            }
            PathSegment::SelfValue => {
                segments.push(Text::from("self"));
            }
            PathSegment::Super => {
                segments.push(Text::from("super"));
            }
            PathSegment::Cog => {
                segments.push(Text::from("cog"));
            }
            PathSegment::Relative => {
                // Relative path marker - skip
            }
        }
    }

    ModulePath::new(segments)
}

/// Convert an AST `Path` to a `ModulePath`, resolving explicit relative
/// markers against the importing module's actual location.
/// This is the canonical entry point for relative-path resolution
/// during import processing — internally it delegates to
/// [`ModulePath::resolve_import`] which does the depth-aware peeling.
///
/// **Why this exists**: pre-this-helper, `path_to_module_path` was
/// the only conversion site, but it kept `super` as a literal
/// segment in the returned `ModulePath`, leaking the unresolved
/// keyword into the symbol-table lookup pipeline.  The lookup then
/// failed silently (the leaf-symbol clauses dropped with no
/// diagnostic), surfacing as the #187 symptom: kernel_v0/soundness.vr
/// imports `mount super.rules.k_var.{k_var_sound}` and the loader
/// reported "module exports: introduce_var" with k_var_sound dropped.
///
/// Bare names and explicit `cog` paths retain their absolute identity.
/// If resolution fails (e.g., super from root), retain the unresolved
/// form so the existing ModuleNotFound / ItemNotFound diagnostic fires.
pub fn path_to_module_path_resolved(
    path: &Path,
    importing_module_path: &ModulePath,
) -> ModulePath {
    if matches!(path.segments.first(), Some(PathSegment::Relative)) {
        let mut resolved = importing_module_path.clone();
        for segment in path_to_module_path(path).into_segments() {
            resolved.push(segment);
        }
        return resolved;
    }
    // Build the dotted-string form of the AST path so we can route
    // it through `ModulePath::resolve_import` (which is string-based).
    let mut parts: Vec<String> = Vec::with_capacity(path.segments.len());
    for segment in &path.segments {
        match segment {
            PathSegment::Name(ident) => parts.push(ident.name.as_str().to_string()),
            PathSegment::SelfValue => parts.push("self".to_string()),
            PathSegment::Super => parts.push("super".to_string()),
            PathSegment::Cog => parts.push("cog".to_string()),
            PathSegment::Relative => {}
        }
    }
    let dotted = parts.join(".");

    // Only the relative-path forms need resolver invocation; absolute
    // paths pass through `resolve_import`'s else-arm unchanged but
    // it's cheaper to skip the call.
    if dotted.starts_with("self.")
        || dotted == "self"
        || dotted.starts_with("super.")
        || dotted == "super"
    {
        match ModulePath::resolve_import(&dotted, importing_module_path) {
            Ok(resolved) => resolved,
            Err(_) => path_to_module_path(path),
        }
    } else {
        path_to_module_path(path)
    }
}

/// Extract the last segment name from a Path.
///
/// Returns the name of the last segment if it's an identifier,
/// or an error if the path is empty or ends with a keyword.
pub fn path_last_segment_name(path: &Path) -> Option<Text> {
    path.segments.last().and_then(|segment| match segment {
        PathSegment::Name(ident) => Some(ident.name.clone()),
        _ => None,
    })
}

/// Get the parent path (all segments except the last).
///
/// Returns None if the path has 0 or 1 segments.
pub fn path_parent(path: &Path) -> Option<ModulePath> {
    if path.segments.len() <= 1 {
        return None;
    }

    let mut segments = List::new();
    for (i, segment) in path.segments.iter().enumerate() {
        if i < path.segments.len() - 1 {
            match segment {
                PathSegment::Name(ident) => {
                    segments.push(ident.name.clone());
                }
                PathSegment::SelfValue => {
                    segments.push(Text::from("self"));
                }
                PathSegment::Super => {
                    segments.push(Text::from("super"));
                }
                PathSegment::Cog => {
                    segments.push(Text::from("cog"));
                }
                PathSegment::Relative => {
                    // Relative path marker - skip
                }
            }
        }
    }

    Some(ModulePath::new(segments))
}

/// A resolved import statement.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ResolvedImport {
    /// The original import declaration
    pub original_path: ModulePath,
    /// The items imported
    pub items: List<ImportedItem>,
    /// Whether this is a glob import
    pub is_glob: bool,
    /// The importing module
    pub importing_module: ModuleId,
    /// Span of the import statement
    pub span: Span,
}

impl ResolvedImport {
    pub fn new(
        original_path: ModulePath,
        items: List<ImportedItem>,
        is_glob: bool,
        importing_module: ModuleId,
        span: Span,
    ) -> Self {
        Self {
            original_path,
            items,
            is_glob,
            importing_module,
            span,
        }
    }

    /// Create a single-item import
    pub fn single(
        path: ModulePath,
        item: ImportedItem,
        importing_module: ModuleId,
        span: Span,
    ) -> Self {
        Self::new(path, vec![item].into(), false, importing_module, span)
    }

    /// Create a glob import
    pub fn glob(
        path: ModulePath,
        items: List<ImportedItem>,
        importing_module: ModuleId,
        span: Span,
    ) -> Self {
        Self::new(path, items, true, importing_module, span)
    }
}

/// An imported item.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ImportedItem {
    /// Name as it appears in the importing module
    pub name: Text,
    /// Original name in the source module
    pub original_name: Text,
    /// The module containing the item
    pub source_module: ModuleId,
    /// Kind of item
    pub kind: ExportKind,
    /// Span of the import
    pub span: Span,
}

impl ImportedItem {
    pub fn new(
        name: impl Into<Text>,
        original_name: impl Into<Text>,
        source_module: ModuleId,
        kind: ExportKind,
        span: Span,
    ) -> Self {
        Self {
            name: name.into(),
            original_name: original_name.into(),
            source_module,
            kind,
            span,
        }
    }

    /// Create an imported item without renaming
    pub fn direct(
        name: impl Into<Text>,
        source_module: ModuleId,
        kind: ExportKind,
        span: Span,
    ) -> Self {
        let name_text = name.into();
        Self {
            name: name_text.clone(),
            original_name: name_text,
            source_module,
            kind,
            span,
        }
    }

    /// Check if this import has renaming
    pub fn is_renamed(&self) -> bool {
        self.name != self.original_name
    }
}

/// Filter for glob imports.
///
/// Glob filters allow fine-grained control over which items are imported
/// from a glob import. Supports two modes:
/// 1. Hiding mode: `import std.io.* hiding Read` - imports everything except Read
/// 2. Selection mode: `import std.io.* only [Read, Write]` - imports only Read and Write
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct GlobFilter {
    /// Items to exclude from glob import (hiding mode)
    hidden: HashSet<Text>,
    /// Items to include in glob import (selection mode)
    selected: Option<HashSet<Text>>,
}

impl GlobFilter {
    /// Create a new filter with no restrictions.
    pub fn new() -> Self {
        Self {
            hidden: HashSet::new(),
            selected: None,
        }
    }

    /// Create a filter that hides specific items.
    pub fn hiding<I, S>(items: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<Text>,
    {
        Self {
            hidden: items.into_iter().map(|s| s.into()).collect(),
            selected: None,
        }
    }

    /// Create a filter that only allows specific items.
    pub fn only<I, S>(items: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<Text>,
    {
        Self {
            hidden: HashSet::new(),
            selected: Some(items.into_iter().map(|s| s.into()).collect()),
        }
    }

    /// Add an item to the hidden list.
    pub fn hide(&mut self, item: impl Into<Text>) {
        self.hidden.insert(item.into());
    }

    /// Add an item to the selection list.
    pub fn select(&mut self, item: impl Into<Text>) {
        let selected = self.selected.get_or_insert_with(HashSet::new);
        selected.insert(item.into());
    }

    /// Check if an item is allowed by this filter.
    pub fn allows(&self, name: &str) -> bool {
        let name_text = Text::from(name);
        if let Some(ref selected) = self.selected {
            return selected.contains(&name_text) && !self.hidden.contains(&name_text);
        }
        !self.hidden.contains(&name_text)
    }

    /// Check if an item is allowed by this filter (Text version).
    pub fn allows_text(&self, name: &Text) -> bool {
        if let Some(ref selected) = self.selected {
            return selected.contains(name) && !self.hidden.contains(name);
        }
        !self.hidden.contains(name)
    }

    /// Check if this filter is empty (no restrictions).
    pub fn is_empty(&self) -> bool {
        self.hidden.is_empty() && self.selected.is_none()
    }

    /// Get the hidden items.
    pub fn hidden_items(&self) -> impl Iterator<Item = &Text> {
        self.hidden.iter()
    }

    /// Get the selected items (if in selection mode).
    pub fn selected_items(&self) -> Option<impl Iterator<Item = &Text>> {
        self.selected.as_ref().map(|s| s.iter())
    }
}

impl Default for GlobFilter {
    fn default() -> Self {
        Self::new()
    }
}

/// Import resolver - resolves import statements to actual items.
#[derive(Debug)]
pub struct ImportResolver {
    /// Cache of resolved imports
    cache: Map<(ModuleId, Text), ResolvedImport>,
}

/// Read-only view over module paths and export tables so `ImportResolver` can
/// resolve against either caller-supplied maps or a `ModuleRegistry` directly
/// without cloning every `ExportTable` (T5591).
trait ImportSource {
    fn module_path(&self, id: ModuleId) -> Option<ModulePath>;
    fn find_module_by_path(&self, path: &ModulePath) -> ModuleResult<ModuleId>;
    fn with_exports<R>(&self, id: ModuleId, f: impl FnOnce(&ExportTable) -> R) -> Option<R>;
}

struct MapImportSource<'a> {
    exports: &'a Map<ModuleId, ExportTable>,
    paths: &'a Map<ModuleId, ModulePath>,
}

impl ImportSource for MapImportSource<'_> {
    fn module_path(&self, id: ModuleId) -> Option<ModulePath> {
        self.paths.get(&id).cloned()
    }

    fn find_module_by_path(&self, path: &ModulePath) -> ModuleResult<ModuleId> {
        for (id, mod_path) in self.paths.iter() {
            if mod_path == path {
                return Ok(*id);
            }
        }
        Err(ModuleError::module_not_found(path.clone(), List::new()))
    }

    fn with_exports<R>(&self, id: ModuleId, f: impl FnOnce(&ExportTable) -> R) -> Option<R> {
        self.exports.get(&id).map(f)
    }
}

impl ImportSource for &crate::ModuleRegistry {
    fn module_path(&self, id: ModuleId) -> Option<ModulePath> {
        self.get(id).map(|m| m.path.clone())
    }

    fn find_module_by_path(&self, path: &ModulePath) -> ModuleResult<ModuleId> {
        let key = path.to_string();
        if let Maybe::Some(info) = self.get_by_path(key.as_str()) {
            if &info.path == path {
                return Ok(info.id);
            }
        }
        Err(ModuleError::module_not_found(path.clone(), List::new()))
    }

    fn with_exports<R>(&self, id: ModuleId, f: impl FnOnce(&ExportTable) -> R) -> Option<R> {
        self.get(id).map(|m| f(&m.exports))
    }
}

impl ImportResolver {
    pub fn new() -> Self {
        Self { cache: Map::new() }
    }

    /// Resolve an import declaration directly against a `ModuleRegistry`
    /// without cloning `ExportTable` maps (T5591).
    pub fn resolve_import_in_registry(
        &mut self,
        import: &MountDecl,
        importing_module: ModuleId,
        registry: &crate::ModuleRegistry,
    ) -> ModuleResult<ResolvedImport> {
        let cache_key = (importing_module, Text::from(format!("{:?}", import)));
        if let Some(cached) = self.cache.get(&cache_key) {
            return Ok(cached.clone());
        }
        let resolved =
            self.resolve_import_tree_from(&import.tree, importing_module, &registry, import.span)?;
        self.cache.insert(cache_key, resolved.clone());
        Ok(resolved)
    }

    /// Resolve an import declaration.
    ///
    /// This performs the following steps:
    /// 1. Parse the import path
    /// 2. Find the target module
    /// 3. Check visibility
    /// 4. Resolve items
    /// 5. Handle renaming
    ///
    /// Resolves an import declaration by: (1) parsing the import path,
    /// (2) finding the target module, (3) checking visibility, (4) resolving
    /// items, and (5) handling renaming.
    pub fn resolve_import(
        &mut self,
        import: &MountDecl,
        importing_module: ModuleId,
        module_exports: &Map<ModuleId, ExportTable>,
        module_paths: &Map<ModuleId, ModulePath>,
    ) -> ModuleResult<ResolvedImport> {
        let cache_key = (importing_module, Text::from(format!("{:?}", import)));

        // Check cache
        if let Some(cached) = self.cache.get(&cache_key) {
            return Ok(cached.clone());
        }

        let source = MapImportSource {
            exports: module_exports,
            paths: module_paths,
        };
        let resolved = self.resolve_import_tree_from(
            &import.tree,
            importing_module,
            &source,
            import.span,
        )?;

        // Cache the result
        self.cache.insert(cache_key, resolved.clone());
        Ok(resolved)
    }

    /// Resolve an import tree against any [`ImportSource`].
    fn resolve_import_tree_from<S: ImportSource>(
        &self,
        tree: &MountTree,
        importing_module: ModuleId,
        source: &S,
        span: Span,
    ) -> ModuleResult<ResolvedImport> {
        match &tree.kind {
            MountTreeKind::Path(path) => self.resolve_simple_import_aliased_from(
                path,
                match &tree.alias {
                    Maybe::Some(a) => Some(a),
                    Maybe::None => None,
                },
                importing_module,
                source,
                span,
            ),
            MountTreeKind::Glob(path) => {
                self.resolve_glob_import_from(path, importing_module, source, span)
            }
            MountTreeKind::Nested { prefix, .. } => {
                self.resolve_nested_import_from(prefix, tree, importing_module, source, span)
            }
            MountTreeKind::File { .. } => Ok(ResolvedImport::new(
                ModulePath::root(),
                List::new(),
                /* is_glob = */ false,
                importing_module,
                span,
            )),
        }
    }

    /// Resolve a simple aliased import against any [`ImportSource`].
    fn resolve_simple_import_aliased_from<S: ImportSource>(
        &self,
        path: &Path,
        alias: Option<&verum_ast::Ident>,
        importing_module: ModuleId,
        source: &S,
        span: Span,
    ) -> ModuleResult<ResolvedImport> {
        let importing_path_opt = source.module_path(importing_module);
        let module_path = path_parent(path)
            .map(|p| {
                if let Some(ref importing_path) = importing_path_opt {
                    let resolved = path_to_module_path_resolved(path, importing_path);
                    let mut segs = resolved.into_segments();
                    if !segs.is_empty() {
                        segs.pop();
                    }
                    ModulePath::new(segs.into_iter().collect())
                } else {
                    p
                }
            })
            .unwrap_or_else(|| {
                if let Some(ref importing_path) = importing_path_opt {
                    path_to_module_path_resolved(path, importing_path)
                } else {
                    path_to_module_path(path)
                }
            });

        let target_module = source.find_module_by_path(&module_path)?;

        let item_name_segment = path
            .segments
            .last()
            .ok_or_else(|| ModuleError::InvalidPath {
                path: Text::from(format!("{:?}", path)),
                reason: Text::from("empty path"),
                span: Some(span),
            })?;

        let item_name_text = match item_name_segment {
            verum_ast::PathSegment::Name(ident) => &ident.name,
            _ => {
                return Err(ModuleError::InvalidPath {
                    path: Text::from(format!("{:?}", path)),
                    reason: Text::from("expected identifier, got keyword"),
                    span: Some(span),
                });
            }
        };

        let importing_path = importing_path_opt.unwrap_or_else(|| ModulePath::from_str("unknown"));

        source
            .with_exports(target_module, |exports| {
                let exported_item = match exports.get(item_name_text) {
                    Maybe::Some(item) => item,
                    Maybe::None => {
                        let available_items: List<Text> = exports
                            .all_exports()
                            .map(|(name, _)| name.clone())
                            .collect::<List<_>>();
                        let suggestions = crate::suggestions::find_similar_items(
                            item_name_text.as_str(),
                            &available_items,
                        );
                        return Err(ModuleError::ItemNotFound {
                            item_name: item_name_text.clone(),
                            module_path: module_path.clone(),
                            available_items,
                            suggestions,
                            span: Some(span),
                        });
                    }
                };
                if !exports.is_visible_from_path(item_name_text, &importing_path) {
                    return Err(ModuleError::PrivateAccess {
                        item_name: item_name_text.clone(),
                        item_module: module_path.clone(),
                        accessing_module: importing_path.clone(),
                        span: Some(span),
                    });
                }
                let final_name = match alias {
                    Some(alias_ident) => alias_ident.name.clone(),
                    None => item_name_text.clone(),
                };
                let imported = if final_name == *item_name_text {
                    ImportedItem::direct(
                        final_name,
                        target_module,
                        exported_item.kind,
                        span,
                    )
                } else {
                    ImportedItem::new(
                        final_name,
                        item_name_text.clone(),
                        target_module,
                        exported_item.kind,
                        span,
                    )
                };
                Ok(ResolvedImport::single(
                    module_path.clone(),
                    imported,
                    importing_module,
                    span,
                ))
            })
            .unwrap_or_else(|| {
                Err(ModuleError::ModuleNotFound {
                    path: module_path.clone(),
                    searched_paths: List::new(),
                    suggestions: List::new(),
                    span: Some(span),
                })
            })
    }

    /// Resolve a glob import against any [`ImportSource`].
    fn resolve_glob_import_from<S: ImportSource>(
        &self,
        path: &Path,
        importing_module: ModuleId,
        source: &S,
        span: Span,
    ) -> ModuleResult<ResolvedImport> {
        let importing_path_opt = source.module_path(importing_module);
        let module_path = if let Some(ref importing_path) = importing_path_opt {
            path_to_module_path_resolved(path, importing_path)
        } else {
            path_to_module_path(path)
        };
        let target_module = source.find_module_by_path(&module_path)?;
        let importing_path = importing_path_opt.unwrap_or_else(|| ModulePath::from_str("unknown"));
        source
            .with_exports(target_module, |exports| {
                let mut items = List::new();
                for (name, exported_item) in exports.public_exports().map(|e| (e.name.clone(), e)) {
                    if exports.is_visible_from_path(&name, &importing_path) {
                        items.push(ImportedItem::direct(
                            name,
                            target_module,
                            exported_item.kind,
                            span,
                        ));
                    }
                }
                Ok(ResolvedImport::glob(
                    module_path.clone(),
                    items,
                    importing_module,
                    span,
                ))
            })
            .unwrap_or_else(|| {
                Err(ModuleError::ModuleNotFound {
                    path: module_path.clone(),
                    searched_paths: List::new(),
                    suggestions: List::new(),
                    span: Some(span),
                })
            })
    }

    /// Resolve grouped imports against any [`ImportSource`].
    fn resolve_nested_import_from<S: ImportSource>(
        &self,
        prefix: &Path,
        tree: &MountTree,
        importing_module: ModuleId,
        source: &S,
        span: Span,
    ) -> ModuleResult<ResolvedImport> {
        use crate::mount_paths::{MountPathKind, mount_paths};
        let prefix_path = if let Some(importing_path) = source.module_path(importing_module) {
            path_to_module_path_resolved(prefix, &importing_path)
        } else {
            path_to_module_path(prefix)
        };
        let mut all_items = List::new();
        for leaf in mount_paths(tree) {
            let resolved = match leaf.kind {
                MountPathKind::Named => self.resolve_simple_import_aliased_from(
                    &leaf.path,
                    leaf.alias,
                    importing_module,
                    source,
                    leaf.span,
                )?,
                MountPathKind::Glob => self.resolve_glob_import_from(
                    &leaf.path,
                    importing_module,
                    source,
                    leaf.span,
                )?,
            };
            all_items.extend(resolved.items);
        }
        Ok(ResolvedImport::new(
            prefix_path,
            all_items,
            false,
            importing_module,
            span,
        ))
    }

    /// Resolve an import tree (handles nested imports).
    #[allow(dead_code)]
    fn resolve_import_tree(
        &self,
        tree: &MountTree,
        importing_module: ModuleId,
        module_exports: &Map<ModuleId, ExportTable>,
        module_paths: &Map<ModuleId, ModulePath>,
        span: Span,
    ) -> ModuleResult<ResolvedImport> {
        match &tree.kind {
            MountTreeKind::Path(path) => self.resolve_simple_import_aliased(
                path,
                match &tree.alias {
                    Maybe::Some(a) => Some(a),
                    Maybe::None => None,
                },
                importing_module,
                module_exports,
                module_paths,
                span,
            ),
            MountTreeKind::Glob(path) => {
                self.resolve_glob_import(path, importing_module, module_exports, module_paths, span)
            }
            MountTreeKind::Nested { prefix, .. } => self.resolve_nested_import(
                prefix,
                tree,
                importing_module,
                module_exports,
                module_paths,
                span,
            ),
            MountTreeKind::File { .. } => {
                // Relative-file-path mounts (`mount ./foo.vr`) are
                // resolved by the session loader BEFORE the
                // module-path import-resolution pipeline runs. By the
                // time we reach `resolve_import_tree`, file mounts
                // should already have been materialised as
                // session-loaded modules and re-issued as path mounts.
                // If we encounter a raw `File` here, the session
                // loader's pre-pass missed it — return an empty
                // resolved-import with the importing module as the
                // origin (no error; the AST still parsed and the
                // loader will surface a session-level diagnostic if
                // resolution truly failed).
                Ok(ResolvedImport::new(
                    ModulePath::root(),
                    List::new(),
                    /* is_glob = */ false,
                    importing_module,
                    span,
                ))
            }
        }
    }

    /// Resolve a simple import: `import std.io.File`
    fn resolve_simple_import(
        &self,
        path: &Path,
        importing_module: ModuleId,
        module_exports: &Map<ModuleId, ExportTable>,
        module_paths: &Map<ModuleId, ModulePath>,
        span: Span,
    ) -> ModuleResult<ResolvedImport> {
        self.resolve_simple_import_aliased(
            path,
            None,
            importing_module,
            module_exports,
            module_paths,
            span,
        )
    }

    /// Aliased variant: takes the optional `mount X.Y as Z` alias and
    /// registers the imported item under `Z` in the importing module's
    /// symbol table. Without the alias hop, `mount X.Y as Z`
    /// silently fell through to registering `Y` (not `Z`), so
    /// downstream codegen-time call resolution failed with
    /// `undefined function: Z`. Closes #120 — discovered during the
    /// strict-codegen audit (commit 1f537e3f) which fixed the
    /// security-critical `sys_random_bytes` alias-mount sites by
    /// hand; this commit unblocks reverting those workarounds.
    fn resolve_simple_import_aliased(
        &self,
        path: &Path,
        alias: Option<&verum_ast::Ident>,
        importing_module: ModuleId,
        module_exports: &Map<ModuleId, ExportTable>,
        module_paths: &Map<ModuleId, ModulePath>,
        span: Span,
    ) -> ModuleResult<ResolvedImport> {
        // Convert Path to ModulePath using proper segment extraction.
        // The module path is the parent of the full path (without the
        // item name).  Resolve `super.`/`self.` against the importing
        // module's actual location — the unresolved-form kept `super`
        // as a literal segment which broke the symbol-table lookup
        // (the symptom that surfaced as kernel_v0/soundness.vr's
        // 10-symbol-drop bug — see #187).
        let module_path = path_parent(path)
            .map(|p| {
                // Re-resolve the parent through the relative-path
                // resolver when the source AST path starts with
                // `super` / `self`.
                if let Some(importing_path) = module_paths.get(&importing_module) {
                    let resolved =
                        path_to_module_path_resolved(path, importing_path);
                    // The resolved form is the FULL path (including
                    // the leaf symbol name); strip the last segment
                    // to get the parent module.
                    let mut segs = resolved.into_segments();
                    if !segs.is_empty() {
                        segs.pop();
                    }
                    ModulePath::new(segs.into_iter().collect())
                } else {
                    p
                }
            })
            .unwrap_or_else(|| {
                if let Some(importing_path) = module_paths.get(&importing_module) {
                    path_to_module_path_resolved(path, importing_path)
                } else {
                    path_to_module_path(path)
                }
            });

        // Find the target module
        let target_module = self.find_module_by_path(&module_path, module_paths)?;

        // Get the last segment as the item name
        let item_name_segment = path
            .segments
            .last()
            .ok_or_else(|| ModuleError::InvalidPath {
                path: Text::from(format!("{:?}", path)),
                reason: Text::from("empty path"),
                span: Some(span),
            })?;

        // Extract the name from the PathSegment
        let item_name_text = match item_name_segment {
            verum_ast::PathSegment::Name(ident) => &ident.name,
            _ => {
                return Err(ModuleError::InvalidPath {
                    path: Text::from(format!("{:?}", path)),
                    reason: Text::from("expected identifier, got keyword"),
                    span: Some(span),
                });
            }
        };

        // Look up the item in exports
        let exports = match module_exports.get(&target_module) {
            Some(e) => e,
            None => {
                return Err(ModuleError::ModuleNotFound {
                    path: module_path.clone(),
                    searched_paths: List::new(),
                    suggestions: List::new(),
                    span: Some(span),
                });
            }
        };

        let exported_item = match exports.get(item_name_text) {
            Maybe::Some(item) => item,
            Maybe::None => {
                let available_items: List<Text> = exports
                    .all_exports()
                    .map(|(name, _)| name.clone())
                    .collect::<List<_>>();
                let suggestions = crate::suggestions::find_similar_items(
                    item_name_text.as_str(),
                    &available_items,
                );
                return Err(ModuleError::ItemNotFound {
                    item_name: item_name_text.clone(),
                    module_path: module_path.clone(),
                    available_items,
                    suggestions,
                    span: Some(span),
                });
            }
        };

        // Check visibility using path-based API for proper PublicCrate/PublicSuper/PublicIn checks
        let importing_path = module_paths
            .get(&importing_module)
            .cloned()
            .unwrap_or_else(|| ModulePath::from_str("unknown"));
        if !exports.is_visible_from_path(item_name_text, &importing_path) {
            return Err(ModuleError::PrivateAccess {
                item_name: item_name_text.clone(),
                item_module: module_path,
                accessing_module: importing_path,
                span: Some(span),
            });
        }

        // #120 — honour `mount X.Y as Z` alias by registering under
        // the alias name (Z) in the importing module's symbol table.
        // Pre-fix `simple_import` registered under the original name
        // (Y), so downstream codegen looked up `Z` and failed with
        // `undefined function: Z`.
        let final_name = match alias {
            Some(a) => a.name.clone(),
            None => item_name_text.clone(),
        };
        let imported_item = if final_name == *item_name_text {
            ImportedItem::direct(
                final_name,
                target_module,
                exported_item.kind,
                span,
            )
        } else {
            ImportedItem::new(
                final_name,
                item_name_text.clone(),
                target_module,
                exported_item.kind,
                span,
            )
        };

        Ok(ResolvedImport::single(
            module_path,
            imported_item,
            importing_module,
            span,
        ))
    }

    /// Resolve a glob import: `import std.io.*`
    fn resolve_glob_import(
        &self,
        path: &Path,
        importing_module: ModuleId,
        module_exports: &Map<ModuleId, ExportTable>,
        module_paths: &Map<ModuleId, ModulePath>,
        span: Span,
    ) -> ModuleResult<ResolvedImport> {
        // Resolve `super.`/`self.` against the importing module's
        // actual location (#187 follow-up).
        let module_path = if let Some(importing_path) =
            module_paths.get(&importing_module)
        {
            path_to_module_path_resolved(path, importing_path)
        } else {
            path_to_module_path(path)
        };
        let target_module = self.find_module_by_path(&module_path, module_paths)?;

        let exports = match module_exports.get(&target_module) {
            Some(e) => e,
            None => {
                return Err(ModuleError::ModuleNotFound {
                    path: module_path.clone(),
                    searched_paths: List::new(),
                    suggestions: List::new(),
                    span: Some(span),
                });
            }
        };

        // Import all visible items using path-based visibility checks
        let importing_path = module_paths
            .get(&importing_module)
            .cloned()
            .unwrap_or_else(|| ModulePath::from_str("unknown"));
        let mut items = List::new();
        for (name, exported_item) in exports.public_exports().map(|e| (e.name.clone(), e)) {
            if exports.is_visible_from_path(&name, &importing_path) {
                items.push(ImportedItem::direct(
                    name,
                    target_module,
                    exported_item.kind,
                    span,
                ));
            }
        }

        Ok(ResolvedImport::glob(
            module_path,
            items,
            importing_module,
            span,
        ))
    }

    /// Resolve a glob import with filtering: `import std.io.* hiding Read`
    ///
    /// This method supports filtering glob imports in two modes:
    /// 1. Hiding mode: Import all items except those in the filter
    /// 2. Selection mode: Import only items in the filter
    pub fn resolve_glob_import_filtered(
        &self,
        path: &Path,
        importing_module: ModuleId,
        module_exports: &Map<ModuleId, ExportTable>,
        module_paths: &Map<ModuleId, ModulePath>,
        span: Span,
        filter: &GlobFilter,
    ) -> ModuleResult<ResolvedImport> {
        // Resolve `super.`/`self.` against the importing module's
        // actual location (#187 follow-up).
        let module_path = if let Some(importing_path) =
            module_paths.get(&importing_module)
        {
            path_to_module_path_resolved(path, importing_path)
        } else {
            path_to_module_path(path)
        };
        let target_module = self.find_module_by_path(&module_path, module_paths)?;

        let exports = match module_exports.get(&target_module) {
            Some(e) => e,
            None => {
                return Err(ModuleError::ModuleNotFound {
                    path: module_path.clone(),
                    searched_paths: List::new(),
                    suggestions: List::new(),
                    span: Some(span),
                });
            }
        };

        // Import all visible items that pass the filter using path-based visibility checks
        let importing_path = module_paths
            .get(&importing_module)
            .cloned()
            .unwrap_or_else(|| ModulePath::from_str("unknown"));
        let mut items = List::new();
        for (name, exported_item) in exports.public_exports().map(|e| (e.name.clone(), e)) {
            if filter.allows_text(&name) && exports.is_visible_from_path(&name, &importing_path) {
                items.push(ImportedItem::direct(
                    name,
                    target_module,
                    exported_item.kind,
                    span,
                ));
            }
        }

        // If in selection mode, verify that all selected items were found
        if let Some(selected) = filter.selected_items() {
            for selected_name in selected {
                if !exports.contains(selected_name.as_str()) {
                    let available_items: List<Text> = exports
                        .all_exports()
                        .map(|(name, _)| name.clone())
                        .collect::<List<_>>();
                    let suggestions = crate::suggestions::find_similar_items(
                        selected_name.as_str(),
                        &available_items,
                    );
                    return Err(ModuleError::ItemNotFound {
                        item_name: selected_name.clone(),
                        module_path: module_path.clone(),
                        available_items,
                        suggestions,
                        span: Some(span),
                    });
                }
            }
        }

        Ok(ResolvedImport::glob(
            module_path,
            items,
            importing_module,
            span,
        ))
    }

    /// Resolve grouped imports through the same complete leaf paths used by
    /// exports and source declaration lookup. The root prefix remains the
    /// diagnostic surface; each leaf chooses its own actual declaring module.
    fn resolve_nested_import(
        &self,
        prefix: &Path,
        tree: &MountTree,
        importing_module: ModuleId,
        module_exports: &Map<ModuleId, ExportTable>,
        module_paths: &Map<ModuleId, ModulePath>,
        span: Span,
    ) -> ModuleResult<ResolvedImport> {
        use crate::mount_paths::{mount_paths, MountPathKind};
        let prefix_path = if let Some(importing_path) = module_paths.get(&importing_module) {
            path_to_module_path_resolved(prefix, importing_path)
        } else {
            path_to_module_path(prefix)
        };
        let mut all_items = List::new();
        for leaf in mount_paths(tree) {
            let resolved = match leaf.kind {
                MountPathKind::Named => self.resolve_simple_import_aliased(
                    &leaf.path, leaf.alias, importing_module,
                    module_exports, module_paths, leaf.span,
                )?,
                MountPathKind::Glob => self.resolve_glob_import(
                    &leaf.path, importing_module, module_exports, module_paths, leaf.span,
                )?,
            };
            all_items.extend(resolved.items);
        }
        Ok(ResolvedImport::new(prefix_path, all_items, false, importing_module, span))
    }

    /// Find a module by its path
    fn find_module_by_path(
        &self,
        path: &ModulePath,
        module_paths: &Map<ModuleId, ModulePath>,
    ) -> ModuleResult<ModuleId> {
        for (id, mod_path) in module_paths.iter() {
            if mod_path == path {
                return Ok(*id);
            }
        }

        Err(ModuleError::module_not_found(path.clone(), List::new()))
    }

    /// Clear the cache
    pub fn clear_cache(&mut self) {
        self.cache.clear();
    }
}

impl Default for ImportResolver {
    fn default() -> Self {
        Self::new()
    }
}
