//! Workspace-wide symbol index for cross-file navigation
//!
//! Maintains a mapping of symbols to their locations across all .vr files
//! in the workspace. Supports cross-file goto definition, find references,
//! and rename operations.

use dashmap::DashMap;
use std::path::{Path, PathBuf};
use tower_lsp::lsp_types::*;
use verum_ast::{ItemKind, Module};
use verum_common::{List, Map, Set, Text};

use crate::document::{DocumentState, DocumentStore};
use crate::position_utils::ast_span_to_range;
use crate::references;

/// A symbol's location in the workspace
#[derive(Debug, Clone)]
pub struct SymbolLocation {
    /// The URI of the file containing the symbol
    pub uri: Url,
    /// The range of the symbol definition
    pub range: Range,
    /// The kind of symbol
    pub kind: SymbolExportKind,
    /// The symbol name
    pub name: String,
}

/// What kind of exported symbol this is
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymbolExportKind {
    Function,
    Type,
    Protocol,
    Constant,
    Module,
}

/// A mount (import) statement parsed from a file
#[derive(Debug, Clone)]
pub struct MountInfo {
    /// The module path being imported (e.g., "collections.list")
    pub module_path: String,
    /// Specific symbols imported (empty = import all)
    pub symbols: Vec<String>,
    /// The span range of the mount statement
    pub range: Range,
}

struct IndexedModule {
    name: Text,
    discovered: bool,
    open: bool,
}

/// Both directions change under one lock. Disk discovery and buffer lifetime
/// are independent, including when a file is open across a rescan.
#[derive(Default)]
struct ModulePaths {
    root: Option<PathBuf>,
    by_uri: Map<Url, IndexedModule>,
    by_name: Map<Text, List<Url>>,
}

impl ModulePaths {
    fn register(&mut self, uri: Url, entry: IndexedModule) {
        self.by_name
            .entry(entry.name.clone())
            .or_default()
            .push(uri.clone());
        self.by_uri.insert(uri, entry);
    }

    fn open(&mut self, uri: &Url) {
        if let Some(entry) = self.by_uri.get_mut(uri) {
            entry.open = true;
            return;
        }
        // Virtual buffers and files outside the project still contribute
        // symbols, but have no workspace-relative mount identity.
        let Some(root) = self.root.as_deref() else {
            return;
        };
        let Some(name) = uri
            .to_file_path()
            .ok()
            .and_then(|path| WorkspaceIndex::path_to_module_name(root, &path))
        else {
            return;
        };
        self.register(
            uri.clone(),
            IndexedModule {
                name,
                discovered: false,
                open: true,
            },
        );
    }

    fn close(&mut self, uri: &Url) {
        let Some(entry) = self.by_uri.get_mut(uri) else {
            return;
        };
        if entry.discovered {
            entry.open = false;
            return;
        }
        let name = self.by_uri.remove(uri).unwrap().name;
        if let Some(candidates) = self.by_name.get_mut(&name) {
            candidates.retain(|candidate| candidate != uri);
            if candidates.is_empty() {
                self.by_name.remove(&name);
            }
        }
    }
}

/// Workspace-wide index for cross-file navigation
pub struct WorkspaceIndex {
    paths: parking_lot::RwLock<ModulePaths>,
    /// Exported symbols: symbol name -> locations across workspace
    exports: DashMap<String, Vec<SymbolLocation>>,
    /// Mount graph: file URI -> list of mount statements
    mount_graph: DashMap<Url, Vec<MountInfo>>,
}

impl WorkspaceIndex {
    /// Create a new empty workspace index
    pub fn new() -> Self {
        Self {
            paths: Default::default(),
            exports: DashMap::new(),
            mount_graph: DashMap::new(),
        }
    }

    pub fn is_initialized(&self) -> bool {
        self.paths.read().root.is_some()
    }

    /// Remove facts derived from an old open-document revision. The file's
    /// module path may remain discoverable, but its declarations are unknown.
    pub fn clear_document(&self, uri: &Url) {
        self.remove_exports_for_uri(uri);
        self.mount_graph.remove(uri);
        self.paths.write().close(uri);
    }

    /// Initialize the workspace index by scanning for .vr files
    pub fn initialize(&self, workspace_root: &Path) {
        tracing::info!("Initializing workspace index at: {:?}", workspace_root);
        let mut next = ModulePaths {
            root: Some(workspace_root.to_path_buf()),
            ..Default::default()
        };
        if let Ok(entries) = Self::find_vr_files(workspace_root) {
            for path in entries {
                if let Some(name) = Self::path_to_module_name(workspace_root, &path)
                    && let Ok(uri) = Url::from_file_path(&path)
                {
                    next.register(
                        uri,
                        IndexedModule {
                            name,
                            discovered: true,
                            open: false,
                        },
                    );
                }
            }
        }
        let mut paths = self.paths.write();
        for (uri, entry) in &paths.by_uri {
            if entry.open {
                next.open(uri);
            }
        }
        *paths = next;
        tracing::info!(
            "Workspace index initialized: {} modules",
            paths.by_uri.len()
        );
    }

    /// Index a document's exports and mount statements
    pub fn index_document(&self, uri: &Url, module: &Module, text: &str) {
        self.paths.write().open(uri);

        // Clear old exports for this URI
        self.remove_exports_for_uri(uri);

        // Extract exports (top-level items and methods inside `implement` blocks)
        for item in module.items.iter() {
            match &item.kind {
                ItemKind::Impl(impl_decl) => {
                    use verum_ast::decl::ImplItemKind;
                    let owner = crate::document::extract_impl_target_name(&impl_decl.kind)
                        .map(|(owner, _)| owner);
                    for impl_item in &impl_decl.items {
                        let (member_name, kind, span) = match &impl_item.kind {
                            ImplItemKind::Function(func) => (
                                func.name.as_str().to_string(),
                                SymbolExportKind::Function,
                                func.name.span,
                            ),
                            ImplItemKind::Const { name, .. } => (
                                name.as_str().to_string(),
                                SymbolExportKind::Constant,
                                name.span,
                            ),
                            ImplItemKind::Type { name, .. } => (
                                name.as_str().to_string(),
                                SymbolExportKind::Type,
                                name.span,
                            ),
                            _ => continue,
                        };
                        let range = ast_span_to_range(&span, text);
                        if let Some(ref owner_name) = owner {
                            let qualified = format!("{}.{}", owner_name, member_name);
                            self.exports
                                .entry(qualified.clone())
                                .or_insert_with(Vec::new)
                                .push(SymbolLocation {
                                    uri: uri.clone(),
                                    range,
                                    kind,
                                    name: qualified,
                                });
                        }
                        self.exports
                            .entry(member_name.clone())
                            .or_insert_with(Vec::new)
                            .push(SymbolLocation {
                                uri: uri.clone(),
                                range,
                                kind,
                                name: member_name,
                            });
                    }
                    continue;
                }
                _ => {}
            }

            let (name, kind) = match &item.kind {
                ItemKind::Function(func) => {
                    (func.name.as_str().to_string(), SymbolExportKind::Function)
                }
                ItemKind::Type(type_decl) => {
                    let kind = if type_decl.body.is_protocol() {
                        SymbolExportKind::Protocol
                    } else {
                        SymbolExportKind::Type
                    };
                    (type_decl.name.as_str().to_string(), kind)
                }
                ItemKind::Protocol(protocol) => (
                    protocol.name.as_str().to_string(),
                    SymbolExportKind::Protocol,
                ),
                ItemKind::Context(ctx) => (
                    ctx.name.as_str().to_string(),
                    SymbolExportKind::Protocol,
                ),
                ItemKind::Const(const_decl) => (
                    const_decl.name.as_str().to_string(),
                    SymbolExportKind::Constant,
                ),
                ItemKind::Static(static_decl) => (
                    static_decl.name.as_str().to_string(),
                    SymbolExportKind::Constant,
                ),
                ItemKind::Theorem(decl) => (
                    decl.name.as_str().to_string(),
                    SymbolExportKind::Function,
                ),
                ItemKind::Lemma(decl) => (
                    decl.name.as_str().to_string(),
                    SymbolExportKind::Function,
                ),
                ItemKind::Corollary(decl) => (
                    decl.name.as_str().to_string(),
                    SymbolExportKind::Function,
                ),
                ItemKind::Axiom(decl) => (
                    decl.name.as_str().to_string(),
                    SymbolExportKind::Function,
                ),
                ItemKind::Module(mod_decl) => {
                    (mod_decl.name.as_str().to_string(), SymbolExportKind::Module)
                }
                _ => continue,
            };

            let range = ast_span_to_range(&item.span, text);
            let location = SymbolLocation {
                uri: uri.clone(),
                range,
                kind,
                name: name.clone(),
            };

            self.exports
                .entry(name)
                .or_insert_with(Vec::new)
                .push(location);
        }

        // Extract mount statements
        let mut mounts = Vec::new();
        for item in module.items.iter() {
            if let ItemKind::Mount(_mount_tree) = &item.kind {
                let range = ast_span_to_range(&item.span, text);
                // Extract the mount path from the source text
                let span_start = item.span.start as usize;
                let span_end = (item.span.end as usize).min(text.len());
                let mount_text = &text[span_start..span_end];

                if let Some(info) = parse_mount_text(mount_text, range) {
                    mounts.push(info);
                }
            }
        }
        self.mount_graph.insert(uri.clone(), mounts);
    }

    /// Remove all exported symbols from a specific URI
    fn remove_exports_for_uri(&self, uri: &Url) {
        // Retain and remove under the same shard lock; a concurrent indexer
        // must not lose a same-named export between these two operations.
        self.exports.retain(|_, locations| {
            locations.retain(|location| &location.uri != uri);
            !locations.is_empty()
        });
    }

    /// Resolve a mount path to a file URI
    pub fn resolve_mount(&self, _from_uri: &Url, mount_path: &str) -> Option<Url> {
        let name = mount_path.replace('/', ".");
        if name
            .split('.')
            .any(|part| part.is_empty() || part.contains(['\\', ':']))
        {
            return None;
        }
        let paths = self.paths.read();
        let root = paths.root.clone()?;
        let indexed: List<_> = paths
            .by_name
            .get_borrowed(name.as_str())
            .into_iter()
            .flatten()
            .map(|uri| {
                let open = paths.by_uri.get(uri).is_some_and(|entry| entry.open);
                (uri.clone(), open)
            })
            .collect();
        drop(paths);

        // Keep file probes out of the lock. A file can appear or disappear
        // after discovery, including a second candidate for an active buffer.
        let relative = name.replace('.', "/");
        let mut candidates = Set::new();
        for (uri, open) in indexed {
            if open || uri.to_file_path().is_ok_and(|path| path.is_file()) {
                candidates.insert(uri);
            }
        }
        for path in [
            root.join(format!("{relative}.vr")),
            root.join(relative).join("mod.vr"),
        ] {
            if let Ok(uri) = Url::from_file_path(&path)
                && !candidates.contains(&uri)
                && path.is_file()
            {
                candidates.insert(uri);
            }
        }
        // Match ModuleLoader's collision rule for foo.vr and foo/mod.vr.
        if candidates.len() == 1 {
            candidates.into_iter().next()
        } else {
            None
        }
    }

    /// Find a symbol across the entire workspace
    pub fn find_symbol_across_workspace(&self, name: &str) -> Vec<SymbolLocation> {
        self.exports
            .get(name)
            .map(|v| v.clone())
            .unwrap_or_default()
    }

    /// Find all files that import a given module
    pub fn find_files_importing_module(&self, module_name: &str) -> Vec<Url> {
        let mut result = Vec::new();
        for entry in self.mount_graph.iter() {
            for mount in entry.value().iter() {
                if mount.module_path == module_name
                    || mount.module_path.starts_with(&format!("{}.", module_name))
                {
                    result.push(entry.key().clone());
                    break;
                }
            }
        }
        result
    }

    /// Find all files that import a given symbol
    pub fn find_files_importing_symbol(&self, symbol_name: &str) -> Vec<Url> {
        let mut result = Vec::new();
        for entry in self.mount_graph.iter() {
            for mount in entry.value().iter() {
                if mount.symbols.iter().any(|s| s == symbol_name) {
                    result.push(entry.key().clone());
                    break;
                }
            }
        }
        result
    }

    /// Get the module name for a URI
    pub fn get_module_name(&self, uri: &Url) -> Option<String> {
        self.paths
            .read()
            .by_uri
            .get(uri)
            .map(|entry| entry.name.to_string())
    }

    /// Number of indexed module paths, counting a disk file with an overlay once.
    pub fn module_count(&self) -> usize {
        self.paths.read().by_uri.len()
    }

    /// Convert a file path to a module name relative to the workspace root
    fn path_to_module_name(root: &Path, path: &Path) -> Option<Text> {
        if path.extension()? != "vr" {
            return None;
        }
        let relative = path.strip_prefix(root).ok()?;
        let stem = relative.with_extension("");
        let module_name = stem
            .components()
            .map(|c| c.as_os_str().to_str())
            .collect::<Option<List<_>>>()?
            .as_slice()
            .join(".");

        // Strip trailing ".mod" for directory modules
        let module_name = module_name.strip_suffix(".mod").unwrap_or(&module_name);
        (!module_name.is_empty()).then(|| Text::from(module_name))
    }

    /// Iteratively find `.vr` files in a directory using an explicit bounded
    /// worklist (max depth 64, max files 4096) so large monorepos cannot cause
    /// stack amplification or unbounded indexing latency (T0752).
    fn find_vr_files(dir: &Path) -> std::io::Result<Vec<PathBuf>> {
        const MAX_DEPTH: usize = 64;
        const MAX_FILES: usize = 4096;

        let mut files = Vec::new();
        if !dir.is_dir() {
            return Ok(files);
        }
        let mut worklist: verum_common::List<(PathBuf, usize)> = verum_common::List::new();
        worklist.push((dir.to_path_buf(), 0));

        while let Some((current, depth)) = worklist.pop() {
            if depth > MAX_DEPTH || files.len() >= MAX_FILES {
                continue;
            }
            for entry in std::fs::read_dir(&current)? {
                let entry = entry?;
                let file_type = entry.file_type()?;
                if file_type.is_symlink() {
                    continue;
                }
                let path = entry.path();
                if file_type.is_dir() {
                    let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
                    if !name.starts_with('.')
                        && !matches!(name, "target" | "node_modules" | "build" | "dist")
                    {
                        worklist.push((path, depth + 1));
                    }
                } else if path.extension().and_then(|e| e.to_str()) == Some("vr") {
                    files.push(path);
                    if files.len() >= MAX_FILES {
                        break;
                    }
                }
            }
        }
        Ok(files)
    }
}

impl Default for WorkspaceIndex {
    fn default() -> Self {
        Self::new()
    }
}

/// Parse mount statement text into MountInfo
fn parse_mount_text(text: &str, range: Range) -> Option<MountInfo> {
    let text = text.trim();

    // "mount foo.bar.{baz, qux}" or "mount foo.bar"
    let text = text.strip_prefix("mount")?.trim();
    let text = text.strip_suffix(';').unwrap_or(text).trim();

    // Check for selective imports: "foo.bar.{a, b, c}"
    if let Some(brace_start) = text.find('{') {
        let module_path = text[..brace_start].trim().trim_end_matches('.').to_string();
        let symbols_text = text[brace_start + 1..].trim_end_matches('}').trim();
        let symbols: Vec<String> = symbols_text
            .split(',')
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty())
            .collect();
        Some(MountInfo {
            module_path,
            symbols,
            range,
        })
    } else {
        // Simple mount: "mount foo.bar"
        let module_path = text.to_string();
        Some(MountInfo {
            module_path,
            symbols: Vec::new(),
            range,
        })
    }
}

// ==================== Cross-File Navigation ====================

/// Find definition across files, falling back to workspace index
pub fn goto_definition_cross_file(
    document_store: &DocumentStore,
    workspace_index: &WorkspaceIndex,
    uri: &Url,
    position: Position,
) -> Option<GotoDefinitionResponse> {
    // First try single-file lookup
    let single_file_result = document_store
        .with_document(uri, |doc| {
            crate::goto_definition::goto_definition(doc, position, uri)
        })
        .flatten();

    if single_file_result.is_some() {
        return single_file_result;
    }

    // Get the word at position
    let word = document_store
        .with_document(uri, |doc| doc.word_at_position(position))
        .flatten()?;

    // Check mount statements to find which module the symbol might come from
    if let Some(mounts) = workspace_index.mount_graph.get(uri) {
        for mount in mounts.value().iter() {
            // Check if this mount imports the symbol
            let imports_symbol = mount.symbols.is_empty() // wildcard import
                || mount.symbols.iter().any(|s| s == &word);

            if imports_symbol {
                // Try to resolve the mount to a file
                if let Some(target_uri) = workspace_index.resolve_mount(uri, &mount.module_path) {
                    // Look for the symbol in the target file
                    let found = document_store
                        .with_document(&target_uri, |doc| {
                            crate::goto_definition::goto_definition(
                                doc,
                                Position::default(),
                                &target_uri,
                            )
                            .or_else(|| {
                                // Direct symbol table lookup
                                let symbol = doc.get_symbol(&word)?;
                                let range = ast_span_to_range(&symbol.def_span, &doc.text);
                                Some(GotoDefinitionResponse::Scalar(Location {
                                    uri: target_uri.clone(),
                                    range,
                                }))
                            })
                        })
                        .flatten();

                    if found.is_some() {
                        return found;
                    }
                }
            }
        }
    }

    // Fall back to workspace-wide symbol search
    let locations = workspace_index.find_symbol_across_workspace(&word);
    if locations.is_empty() {
        return None;
    }

    // Filter out the current file's own definitions
    let external: Vec<_> = locations.iter().filter(|loc| &loc.uri != uri).collect();

    if external.len() == 1 {
        Some(GotoDefinitionResponse::Scalar(Location {
            uri: external[0].uri.clone(),
            range: external[0].range,
        }))
    } else if external.len() > 1 {
        Some(GotoDefinitionResponse::Array(
            external
                .iter()
                .map(|loc| Location {
                    uri: loc.uri.clone(),
                    range: loc.range,
                })
                .collect(),
        ))
    } else if locations.len() == 1 {
        Some(GotoDefinitionResponse::Scalar(Location {
            uri: locations[0].uri.clone(),
            range: locations[0].range,
        }))
    } else {
        Some(GotoDefinitionResponse::Array(
            locations
                .iter()
                .map(|loc| Location {
                    uri: loc.uri.clone(),
                    range: loc.range,
                })
                .collect(),
        ))
    }
}

/// A project symbol is identified by its declaration, including its source
/// range. Neither a matching spelling nor a mount prefix proves identity.
fn project_definition(doc: &DocumentState, uri: &Url, name: &str) -> Option<Location> {
    let module = doc.module.as_ref()?;
    let local = module.items.iter()
        .filter_map(crate::project_context::declaration_name)
        .filter(|ident| ident.as_str() == name)
        .map(|ident| Some(Location::new(uri.clone(), ast_span_to_range(&ident.span, &doc.text))));
    let imported = doc.project_bindings.iter()
        .filter(|binding| binding.name.as_str() == name)
        .map(|binding| binding.definition.clone());
    let mut candidates = local.chain(imported);
    let target = candidates.next()??;
    candidates.all(|other| other.as_ref() == Some(&target)).then_some(target)
}

/// Find references across all workspace files
pub fn find_references_cross_file(
    document_store: &DocumentStore,
    workspace_index: &WorkspaceIndex,
    uri: &Url,
    position: Position,
    include_declaration: bool,
) -> Vec<Location> {
    let mut all_locations = Vec::new();

    // Get the symbol name at position
    let word = match document_store
        .with_document(uri, |doc| doc.word_at_position(position))
        .flatten()
    {
        Some(w) => w,
        None => return all_locations,
    };

    let project = document_store
        .with_document(uri, |doc| {
            let revision = doc.analysis_revision.clone()?;
            let target = if doc.local_binding_at(&word, doc.position_to_offset(position)).is_none() {
                project_definition(doc, uri, &word)
            } else {
                None
            };
            Some((revision, target))
        })
        .flatten();
    if let Some((revision, Some(target))) = project.as_ref() {
        // An importer can have a different local spelling. Restrict AST
        // walks to names whose current binding selects this declaration.
        let mut uses = document_store.flat_collect_from_documents(|file, doc| {
            if doc.analysis_revision.as_ref() != Some(revision) {
                return Default::default();
            }
            let mut names = Set::new();
            if file == &target.uri && let Some(module) = &doc.module {
                for ident in module.items.iter().filter_map(crate::project_context::declaration_name) {
                    if ast_span_to_range(&ident.span, &doc.text) == target.range {
                        names.insert(ident.as_str());
                    }
                }
            }
            for binding in &doc.project_bindings {
                if binding.definition.as_ref() == Some(target) {
                    names.insert(binding.name.as_str());
                }
            }
            names.into_iter()
                .filter(|name| project_definition(doc, file, name).as_ref() == Some(target))
                .flat_map(|name| {
                    references::find_references_by_name(doc, name, file)
                        .into_iter()
                        .filter(|r| r.kind != references::ReferenceKind::Definition)
                        .filter(move |r| {
                            let offset = doc.position_to_offset(r.location.range.start);
                            doc.local_binding_at(name, offset).is_none()
                        })
                        .map(|r| r.location)
                })
                .collect()
        });
        if include_declaration {
            uses.push(target.clone());
        }
        return uses;
    }

    // Find references in the current file
    let local_refs = document_store
        .with_document(uri, |doc| {
            references::find_references(doc, position, uri, include_declaration)
        })
        .unwrap_or_default();
    all_locations.extend(local_refs);
    if project.is_some() || workspace_index.is_initialized() {
        // Unresolved or ambiguous bindings have no proved external uses.
        return all_locations;
    }

    // Find references in other files that import this symbol
    let module_name = workspace_index.get_module_name(uri);

    // Search files that mount the module containing this symbol
    if let Some(ref mod_name) = module_name {
        let importing_files = workspace_index.find_files_importing_module(mod_name);
        for file_uri in importing_files {
            if &file_uri == uri {
                continue; // Already searched
            }

            let refs = document_store
                .with_document(&file_uri, |doc| {
                    if let Some(module) = &doc.module {
                        let refs =
                            references::find_ast_references(module, &word, &file_uri, &doc.text);
                        let locations: Vec<Location> = refs
                            .into_iter()
                            .filter(|r| {
                                include_declaration
                                    || r.kind != references::ReferenceKind::Definition
                            })
                            .map(|r| r.location)
                            .collect();
                        locations
                    } else {
                        Vec::new()
                    }
                })
                .unwrap_or_default();

            all_locations.extend(refs);
        }
    }

    // Also search files that import the symbol by name
    let importing_by_name = workspace_index.find_files_importing_symbol(&word);
    for file_uri in importing_by_name {
        if &file_uri == uri {
            continue;
        }
        // Skip if already searched via module import
        if module_name.is_some()
            && workspace_index
                .find_files_importing_module(module_name.as_ref().unwrap())
                .contains(&file_uri)
        {
            continue;
        }

        let refs = document_store
            .with_document(&file_uri, |doc| {
                if let Some(module) = &doc.module {
                    let refs = references::find_ast_references(module, &word, &file_uri, &doc.text);
                    let locations: Vec<Location> = refs
                        .into_iter()
                        .filter(|r| {
                            include_declaration || r.kind != references::ReferenceKind::Definition
                        })
                        .map(|r| r.location)
                        .collect();
                    locations
                } else {
                    Vec::new()
                }
            })
            .unwrap_or_default();

        all_locations.extend(refs);
    }

    all_locations
}

/// Attach the import *name*, not the enclosing path, to a project rename.
/// A reference query can omit ambiguous or shadowed names. A workspace edit
/// must instead fail as a whole if a participating importer cannot be edited.
fn rename_imports(
    documents: &DocumentStore,
    target: &Location,
    revision: &str,
    old: &str,
    new: &str,
    sites: &mut impl Extend<Location>,
    mut project: Option<&mut crate::project_context::ProjectContext>,
) -> Option<()> {
    use crate::project_context::MountResolution;
    use verum_ast::mount_paths::{MountPathKind, mount_paths};
    for file in documents.document_uris() {
        documents.with_document(&file, |doc| {
            let mut matches = doc
                .project_bindings
                .iter()
                .enumerate()
                .filter(|(_, b)| b.definition.as_ref() == Some(target));
            let first = matches.next();
            if first.is_none() && file != target.uri {
                return Some(());
            }
            let module = doc.module.as_ref()?;
            if doc.analysis_revision.as_ref()?.as_str() != revision
                || matches.next().is_some()
                || project_definition(doc, &file, old).as_ref() != Some(target)
                || module
                    .items
                    .iter()
                    .filter_map(crate::project_context::declaration_name)
                    .any(|n| n.as_str() == new)
                || doc.project_bindings.iter().any(|b| b.name.as_str() == new)
            {
                return None;
            }
            // Check the declaration and each participating re-export.
            // A closed importer has no checked body from which to build edits.
            if let Some(context) = project.as_deref_mut()
                && context.has_closed_import(&file, old).ok()?
            {
                return None;
            }
            let Some((index, binding)) = first else {
                return Some(());
            };
            if binding.name.as_str() != old {
                return None;
            }
            let (&start, _) = doc.mount_resolutions.iter().find(|(_, state)| {
                matches!(state, MountResolution::Resolved { bindings } if bindings.contains(&index))
            })?;
            let item = module.items.iter().find(|item| item.span.start == start)?;
            let ItemKind::Mount(decl) = &item.kind else {
                return None;
            };
            // Only the unique local binding inside this resolved mount is
            // relevant. A glob has no written identifier to replace.
            let mut glob = false;
            for leaf in mount_paths(&decl.tree) {
                if leaf.kind == MountPathKind::Glob {
                    glob = true;
                    continue;
                }
                let verum_ast::PathSegment::Name(ident) = leaf.path.segments.last()? else {
                    return None;
                };
                if leaf.alias.unwrap_or(ident).as_str() != old {
                    continue;
                }
                if leaf.alias.is_some() {
                    return None;
                }
                sites.extend([Location::new(
                    file.clone(),
                    ast_span_to_range(&ident.span, &doc.text),
                )]);
                return Some(());
            }
            glob.then_some(())
        })??;
    }
    Some(())
}

/// Perform cross-file rename across the workspace
pub fn rename_cross_file(
    document_store: &DocumentStore,
    workspace_index: &WorkspaceIndex,
    uri: &Url,
    position: Position,
    new_name: String,
) -> Option<WorkspaceEdit> {
    rename_in_project(document_store, workspace_index, uri, position, new_name, None)
}

pub(crate) fn rename_in_project(
    document_store: &DocumentStore,
    workspace_index: &WorkspaceIndex,
    uri: &Url,
    position: Position,
    new_name: String,
    context: Option<&mut crate::project_context::ProjectContext>,
) -> Option<WorkspaceEdit> {
    use std::collections::HashMap;

    // Verify there's a symbol at position
    let word = document_store
        .with_document(uri, |doc| doc.word_at_position(position))
        .flatten()?;

    // Validate new name
    if !crate::rename::is_valid_identifier(&new_name) || crate::rename::is_keyword(&new_name) {
        return None;
    }

    let mut all_refs =
        find_references_cross_file(document_store, workspace_index, uri, position, true);
    let project = document_store.with_document(uri, |doc| {
        let revision = doc.analysis_revision.clone()?;
        let local = doc
            .local_binding_at(&word, doc.position_to_offset(position))
            .is_some();
        if local && !doc.project_bindings.iter().any(|b| b.name.as_str() == word) {
            return None;
        }
        // A local that shadows a mount cannot use the name-only fallback.
        let target = if local {
            None
        } else {
            project_definition(doc, uri, &word)
        };
        Some((revision, target))
    })?;
    if let Some((revision, target)) = project {
        rename_imports(
            document_store,
            &target?,
            revision.as_str(),
            &word,
            &new_name,
            &mut all_refs,
            context,
        )?;
        if !all_refs
            .iter()
            .any(|l| &l.uri == uri && l.range.start <= position && position <= l.range.end)
        {
            return None;
        }
    }

    // Validate every range, including those in the initiating document.
    // Never replace a wider expression, a local alias or an unavailable source.
    if all_refs.is_empty() {
        return None;
    }
    for location in &all_refs {
        document_store.with_document(&location.uri, |doc| {
            use verum_common::span_utils::lsp::lsp_position_to_offset;
            let start = lsp_position_to_offset(location.range.start, &doc.text)?;
            let end = lsp_position_to_offset(location.range.end, &doc.text)?;
            (doc.text.get(start..end)? == word
                && doc
                    .local_binding_at(&new_name, u32::try_from(start).ok()?)
                    .is_none())
            .then_some(())
        })??;
    }

    // Group edits by URI
    let mut changes: HashMap<Url, Vec<TextEdit>> = HashMap::new();
    for location in all_refs {
        changes.entry(location.uri).or_default().push(TextEdit {
            range: location.range,
            new_text: new_name.clone(),
        });
    }

    Some(WorkspaceEdit {
        changes: Some(changes),
        document_changes: None,
        change_annotations: None,
    })
}

// ==================== Tests ====================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_parse_mount_text_simple() {
        let range = Range::default();
        let info = parse_mount_text("mount foo.bar;", range).unwrap();
        assert_eq!(info.module_path, "foo.bar");
        assert!(info.symbols.is_empty());
    }

    #[test]
    fn test_parse_mount_text_selective() {
        let range = Range::default();
        let info = parse_mount_text("mount foo.bar.{baz, qux};", range).unwrap();
        assert_eq!(info.module_path, "foo.bar");
        assert_eq!(info.symbols, vec!["baz", "qux"]);
    }

    #[test]
    fn test_workspace_index_new() {
        let index = WorkspaceIndex::new();
        assert_eq!(index.module_count(), 0);
    }

    #[test]
    fn test_find_symbol_empty() {
        let index = WorkspaceIndex::new();
        assert!(index.find_symbol_across_workspace("foo").is_empty());
    }
}
