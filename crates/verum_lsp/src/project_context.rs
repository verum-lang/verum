//! Project source generations shared by all language-service clients.
use crate::{document::{DocumentStore, ProjectInput}, position_utils::ast_span_to_range};
use anyhow::{Context, Result, ensure};
use serde::Serialize;
use sha2::{Digest, Sha256};
use std::borrow::Cow;
use std::path::{Path, PathBuf};
use tower_lsp::lsp_types::{Location, Url};
use verum_ast::{FileId, ItemKind, Module};
use verum_common::{List, Map, Set, Shared, Text};
use verum_common::source_mode::SourceMode;
use verum_modules::{
    ImportResolver, ModuleId, ModuleInfo, ModuleLoader, ModulePath, ModuleRegistry,
    SharedModuleRegistry, extract_exports_from_module, resolve_glob_reexports,
    resolve_specific_reexport_kinds,
};
use verum_types::TypeChecker;

#[derive(Clone, Debug, Serialize)]
pub struct ProjectBinding {
    /// Original export before a local mount alias was applied.
    #[serde(skip)]
    pub(crate) original_name: Text,
    /// Final SDK owner and spelling, independent of local re-export aliases.
    #[serde(skip)]
    pub(crate) sdk_export: Option<(Text, Text)>,
    /// Compiler-resolved namespace, also retained for aliased workspace exports.
    #[serde(skip)]
    pub(crate) kind: verum_modules::ExportKind,
    #[serde(skip)]
    script_module: bool,
    pub name: Text,
    pub type_display: Text,
    pub source_module: Text,
    pub definition: Option<Location>,
}

pub(crate) fn script_module_path(doc: &crate::DocumentState, alias: &str) -> Option<Text> {
    if !doc.module.as_ref()?.is_script() { return None; }
    let mut hits = doc.project_bindings.iter().filter(|binding| binding.name == alias);
    let first = hits.next()?;
    (first.script_module && hits.next().is_none()).then(|| first.source_module.clone())
}
/// Outcome of resolving this specific mount in the document's project generation.
#[derive(Clone, Debug, Serialize)]
#[serde(tag = "state", rename_all = "snake_case")]
pub enum MountResolution {
    Resolved { bindings: std::ops::Range<usize> },
    Unresolved { reason: Text },
}

#[derive(Clone, Debug, Serialize)]
pub struct SourceIdentity {
    pub source_mode: SourceMode,
    pub module: Text,
    pub uri: Url,
    pub source_hash: Text,
    pub version: Option<i32>,
    pub parsed: bool,
}
#[derive(Clone, Debug, PartialEq, Eq)]
struct DiskFileStamp {
    modified: std::time::SystemTime,
    len: u64,
    #[cfg(unix)]
    ino: u64,
    #[cfg(unix)]
    ctime: i64,
    #[cfg(unix)]
    ctime_nsec: i64,
}

impl DiskFileStamp {
    fn from_metadata(meta: &std::fs::Metadata) -> Option<Self> {
        let modified = meta.modified().ok()?;
        let len = meta.len();
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            Some(Self {
                modified,
                len,
                ino: meta.ino(),
                ctime: meta.ctime(),
                ctime_nsec: meta.ctime_nsec(),
            })
        }
        #[cfg(not(unix))]
        {
            Some(Self { modified, len })
        }
    }
}

#[derive(Clone)]
struct CachedDiskFile {
    stamp: DiskFileStamp,
    text: Text,
    sha256: [u8; 32],
}

/// Capturing a revision must not copy the syntax of every open document.
/// Unchanged text can borrow the previous generation even across reopen.
struct EditorOverlay<'a> {
    uri: Url,
    text: Cow<'a, Text>,
    version: i32,
    file_id: FileId,
    mode: SourceMode,
}

impl EditorOverlay<'_> {
    /// A delayed read may only supply the exact revision captured earlier.
    fn read<R>(
        &self,
        documents: &DocumentStore,
        control: &crate::AnalysisControl,
        f: impl FnOnce(&crate::DocumentState) -> R,
    ) -> Result<R> {
        control.check()?;
        let result = documents.with_document(&self.uri, |doc| {
            (doc.file_id == self.file_id
                && doc.version == self.version
                && doc.source_mode == self.mode
                && doc.text.as_str() == self.text.as_ref().as_str())
                .then(|| f(doc))
        });
        control.check()?;
        Ok(result.flatten().ok_or(verum_types::TypeError::AnalysisCancelled)?)
    }

    fn syntax(
        &self,
        documents: &DocumentStore,
        control: &crate::AnalysisControl,
        copies: &mut u64,
    ) -> Result<Option<Shared<Module>>> {
        self.read(documents, control, |doc| {
            doc.module.as_ref().map(|module| {
                *copies += 1;
                Shared::new(module.clone())
            })
        })
    }
}

#[derive(Clone)]
struct Source {
    source_mode: SourceMode,
    path: PathBuf,
    text: Text,
    sha256: [u8; 32],
    file_id: FileId,
    ast: Option<Shared<Module>>,
    // An editor's explicit entry policy must not change how peers import it.
    module_ast: Option<Shared<Module>>,
    version: Option<i32>,
    owner: ModulePath,
    module_id: Option<ModuleId>,
    /// Cached span-insensitive interface + inferred-properties fingerprint for
    /// this module's dependency AST under the current `@cfg` configuration (T5636 / M4B).
    interface_hash: Option<[u8; 32]>,
}
impl Source {
    fn dependency_ast(&self) -> Option<&Shared<Module>> {
        if self.source_mode == SourceMode::Script { self.module_ast.as_ref() }
        else { self.ast.as_ref() }
    }
}

/// Build the private tree for registry/prelude edits in one pass. Filtering
/// already clones the retained items, including their complete subtrees.
fn configured_module(module: &Module, cfg: &verum_ast::cfg::CfgEvaluator) -> Module {
    Module::new_with_attrs(
        cfg.filter_items(&module.items),
        module.attributes.clone(),
        module.file_id,
        module.span,
    )
}

/// The checker visits the stable compiler tree. Local lookup compares complete
/// spans against the live editor tree, whose FileId changes on a reopen of the
/// same source. Keep diagnostic and cross-module evidence in compiler space.
fn project_editor_spans(doc: &mut crate::DocumentState, compiler_id: FileId) {
    let editor_id = doc.file_id;
    if compiler_id == editor_id {
        return;
    }
    let project = |span: &mut verum_ast::Span| {
        if span.file_id == compiler_id {
            span.file_id = editor_id;
        }
    };
    for (span, _) in &mut doc.expr_types {
        project(span);
    }
    for binding in &mut doc.local_bindings {
        project(&mut binding.def_span);
        project(&mut binding.scope_span);
    }
}

type InterfaceHashes = Map<ModuleId, [u8; 32]>;

struct AnalysisReceipt {
    file_id: FileId,
    self_sha256: [u8; 32],
    revision: Text,
    reads: verum_modules::ModuleObservations,
    /// Snapshot of every project module's interface+properties fingerprint at the
    /// generation this document was last verified (T5636 / M4B).
    dep_interfaces: Shared<InterfaceHashes>,
    /// Original `(source_module, original_name)` for each `ProjectBinding`, allowing
    /// O(imports) definition-location refresh when a dependency has a body-only edit.
    binding_targets: List<(ModuleId, Text)>,
}
#[derive(Default, Serialize)]
pub struct ImportTopology {
    /// This is a projection of resolved mounts in the captured sources, not
    /// a call graph, behavioral impact analysis or architecture proof.
    scope: &'static str,
    project_revision: Text,
    inspected_modules: usize,
    uninspected_sources: List<UninspectedSource>,
    unresolved_mounts: usize,
    failures: Vec<ImportFailure>,
    edges: Vec<ImportEdge>,
    // The public graph shows local spellings. Renaming an export must also
    // account for clients that mount it under another name.
    #[serde(skip)]
    closed_imports: Set<(ModuleId, Text)>,
}

#[derive(Clone, Serialize)]
struct ImportSite {
    /// Reuse the source receipt published in the project's identity table.
    /// Together with the enclosing project revision, range and provider, it
    /// identifies this relation without treating a module name as identity.
    origin: SourceIdentity,
    importer: Text,
    location: Location,
    source: Text,
}

#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
enum UninspectedReason {
    ParseUnavailable,
    ModuleUnavailable,
}

#[derive(Serialize)]
struct UninspectedSource {
    origin: SourceIdentity,
    reason: UninspectedReason,
}

#[derive(Serialize)]
struct ImportFailure {
    #[serde(flatten)]
    site: ImportSite,
    reason: Text,
}

#[derive(Serialize)]
struct ImportEdge {
    #[serde(flatten)]
    site: ImportSite,
    provider: Text,
    names: Vec<Text>,
}

const DEFAULT_MAX_PROJECT_SOURCES: usize = 4096;

#[derive(Default)]
pub struct ProjectContext {
    control: Option<crate::AnalysisControl>,
    library: Option<std::sync::Arc<crate::library_metadata::LibraryMetadata>>,
    root: Option<PathBuf>,
    library_roots: Map<Text, PathBuf>,
    revision: Text,
    configuration: Text,
    analyses: Map<PathBuf, AnalysisReceipt>,
    sources: Map<PathBuf, Source>,
    disk_cache: Map<PathBuf, CachedDiskFile>,
    disk_read_count: u64,
    refresh_count: u64,
    editor_ast_copies: u64,
    interface_reuse_count: u64,
    source_limit: usize,
    /// Sticky failure marker for structural workspace limits (e.g. >4096 `.vr`
    /// files in an unmanifested monorepo root). Prevents fail-and-wipe disk
    /// thrashing on every subsequent hover/completion/watched-file event (T0752).
    failed_layout: Option<(Option<DiskFileStamp>, Text)>,
    pub identities: List<SourceIdentity>,
    registry: Option<std::sync::Arc<ModuleRegistry>>,
    cfg: verum_ast::cfg::CfgEvaluator,
    topology: Option<ImportTopology>,
    pub issues: List<Text>,
}
impl ProjectContext {
    pub fn with_library(
        library: Option<std::sync::Arc<crate::library_metadata::LibraryMetadata>>,
    ) -> Self {
        Self {
            library,
            ..Self::default()
        }
    }
    pub fn disk_read_count(&self) -> u64 {
        self.disk_read_count
    }
    pub fn refresh_count(&self) -> u64 {
        self.refresh_count
    }
    #[cfg(test)]
    pub(crate) fn editor_ast_copies(&self) -> u64 {
        self.editor_ast_copies
    }
    pub fn interface_reuse_count(&self) -> u64 {
        self.interface_reuse_count
    }
    pub fn set_source_limit(&mut self, limit: usize) {
        self.source_limit = limit;
        self.failed_layout = None;
    }
    fn effective_source_limit(&self) -> usize {
        if self.source_limit == 0 {
            DEFAULT_MAX_PROJECT_SOURCES
        } else {
            self.source_limit
        }
    }
    pub fn clear_failed_layout(&mut self) {
        self.failed_layout = None;
    }
    pub fn invalidate_disk_path(&mut self, path: &Path) {
        self.disk_cache.remove(&path.to_path_buf());
    }
    pub fn invalidate_disk_cache(&mut self) {
        self.disk_cache.clear();
        self.failed_layout = None;
    }
    pub fn set_analysis_control(&mut self, control: Option<crate::AnalysisControl>) {
        self.control = control;
    }
    pub fn library_identity(&self) -> Option<&crate::library_metadata::LibraryIdentity> {
        self.library.as_ref().map(|library| &library.identity)
    }
    pub fn root(&self) -> Option<&Path> {
        self.root.as_deref()
    }
    pub fn configure(&mut self, root: PathBuf, options: Option<&serde_json::Value>) {
        self.root = Some(root);
        self.library_roots.clear();
        self.revision = Text::new();
        self.topology = None;
        self.registry = None;
        self.analyses.clear();
        self.sources.clear();
        self.disk_cache.clear();
        self.failed_layout = None;
        if let Some(roots) = options
            .and_then(|o| o.get("libraryRoots"))
            .and_then(|v| v.as_object())
        {
            self.library_roots = roots
                .iter()
                .filter_map(|(name, value)| {
                    Some((name.clone().into(), PathBuf::from(value.as_str()?)))
                })
                .collect();
        }
    }
    pub fn invalidate(&mut self, reason: &str) {
        self.revision = Text::new();
        self.topology = None;
        self.registry = None;
        self.analyses.clear();
        self.sources.clear();
        self.disk_cache.clear();
        self.identities.clear();
        self.issues = List::from_iter([Text::from(reason)]);
    }
    /// Resolve the indexed sources on the first graph request for this generation.
    /// Inspecting closed files does not open them or type-check their bodies.
    pub fn import_topology(&mut self) -> Result<&ImportTopology> {
        if self.topology.is_none() {
            let control = self.analysis_control();
            let mut graph = ImportTopology {
                scope: "indexed-source-mounts",
                project_revision: self.revision.clone(),
                ..ImportTopology::default()
            };
            for origin in &self.identities {
                control.check()?;
                let path = origin.uri.to_file_path().map_err(|_| anyhow::anyhow!("Source URI"))?;
                let source = self.sources.get(&path).context("Captured source identity is unavailable")?;
                let Some(ast) = &source.ast else {
                    graph.uninspected_sources.push(UninspectedSource {
                        origin: origin.clone(), reason: UninspectedReason::ParseUnavailable,
                    });
                    continue;
                };
                let Some(id) = source.module_id.filter(|id| {
                    self.registry.as_ref().is_some_and(|reg| reg.get(*id).is_some())
                }) else {
                    graph.uninspected_sources.push(UninspectedSource {
                        origin: origin.clone(), reason: UninspectedReason::ModuleUnavailable,
                    });
                    continue;
                };
                let base_registry = self.registry.as_ref().expect("registry checked above");
                graph.inspected_modules += 1;
                let mut resolver = ImportResolver::new();
                for item in &ast.items {
                    let ItemKind::Mount(decl) = &item.kind else { continue };
                    if !self.cfg.should_include_item(item) { continue; }
                    control.check()?;
                    let span = item.span.start as usize..item.span.end as usize;
                    let site = ImportSite {
                        origin: origin.clone(),
                        importer: origin.module.clone(),
                        location: Location::new(origin.uri.clone(), ast_span_to_range(&item.span, &source.text)),
                        source: source.text.get(span).context("Import span outside captured source")?.into(),
                    };
                    let import = match resolver.resolve_import_in_registry(decl, id, base_registry) {
                        Ok(import) => import,
                        Err(error) => {
                            graph.failures.push(ImportFailure { site, reason: error.to_string().into() });
                            continue;
                        }
                    };
                    let mut providers = std::collections::BTreeMap::<Text, Vec<Text>>::new();
                    for binding in import.items {
                        let provider_info = base_registry
                            .get(binding.source_module)
                            .context("Resolved binding has no registered module")?;
                        if origin.version.is_none() {
                            graph.closed_imports.insert((binding.source_module, binding.original_name));
                        }
                        providers.entry(provider_info.path.to_string().into()).or_default().push(binding.name);
                    }
                    for (provider, mut names) in providers {
                        names.sort();
                        graph.edges.push(ImportEdge { site: site.clone(), provider, names });
                    }
                }
            }
            let site_order = |a: &ImportSite, b: &ImportSite| a.importer.cmp(&b.importer)
                .then_with(|| a.location.range.start.cmp(&b.location.range.start));
            graph.edges.sort_by(|a, b| site_order(&a.site, &b.site).then_with(|| a.provider.cmp(&b.provider)));
            graph.failures.sort_by(|a, b| site_order(&a.site, &b.site));
            graph.unresolved_mounts = graph.failures.len();
            control.check()?;
            self.topology = Some(graph);
        }
        Ok(self.topology.as_ref().expect("topology set after complete traversal"))
    }
    /// Query the same resolved, cfg-filtered graph as navigation. Importer
    /// open/close changes invalidate this cache even at an unchanged revision.
    pub(crate) fn has_closed_import(&mut self, provider: &Url, name: &str) -> Result<bool> {
        let path = provider.to_file_path().map_err(|_| anyhow::anyhow!("Source URI"))?;
        let id = self.sources.get(&path).and_then(|s| s.module_id)
            .context("Rename provider is unavailable")?;
        Ok(self.import_topology()?.closed_imports.contains(&(id, name.into())))
    }
    pub fn revision(&self) -> &str {
        &self.revision
    }
    fn analysis_control(&self) -> crate::AnalysisControl {
        self.control.clone().unwrap_or_else(|| {
            crate::AnalysisControl::with_deadline(std::time::Instant::now() + crate::ANALYSIS_TIMEOUT)
        })
    }
    pub fn refresh(&mut self, documents: &DocumentStore) -> Result<bool> {
        self.refresh_with_control(documents, self.analysis_control())
    }

    /// Host-provided analysis budgets remain authoritative. A text notification
    /// may only cancel the server's own interactive job, never a host control.
    pub(crate) fn refresh_for_edit(
        &mut self,
        documents: &DocumentStore,
        interactive: crate::AnalysisControl,
    ) -> Result<bool> {
        self.refresh_with_control(documents, self.control.clone().unwrap_or(interactive))
    }

    fn build_registry(
        &self,
        sources: &mut Map<PathBuf, Source>,
        roots: &[(Text, PathBuf)],
        cog: &str,
        loader: &mut ModuleLoader,
        control: &crate::AnalysisControl,
    ) -> Result<(std::sync::Arc<ModuleRegistry>, List<Text>)> {
        let mut registry = self
            .library
            .as_ref()
            .map(|library| ModuleRegistry::with_immutable_parent(&library.registry))
            .unwrap_or_else(ModuleRegistry::new);
        registry.set_cog_name(cog);
        for (prefix, _) in roots {
            if !prefix.is_empty() {
                registry.register_external_cog(prefix.clone());
            }
        }
        // Retain source identities across generations so adding a module does
        // not renumber unrelated declarations and their export provenance.
        for source in sources.values() {
            if let Some(id) = source.module_id { registry.reserve_id(id); }
        }
        let mut source_paths: List<_> = sources.keys().cloned().collect();
        source_paths.sort();
        for path in &source_paths {
            let source = sources.get_mut(path).unwrap();
            source.module_id.get_or_insert_with(|| registry.allocate_id());
        }
        let mut issues = List::new();
        for path in source_paths {
            control.check()?;
            let source = sources.get_mut(&path).unwrap();
            let cached_interface = source.interface_hash.take();
            let Some(dep_ast) = source.dependency_ast() else {
                issues.push(format!("Cannot parse {}", source.path.display()).into());
                continue;
            };
            // All cogs use the compiler's candidate and collision rules.
            if let Err(error) = loader.load_module(&source.owner, source.module_id.unwrap()) {
                issues.push(error.to_string().into());
                continue;
            }
            let id = source.module_id.unwrap();
            ensure!(
                registry
                    .get_by_path(source.owner.to_string().as_str())
                    .is_none(),
                "Source module {} conflicts with an installed library module",
                source.owner
            );
            // Configuration and prelude injection mutate a private tree.
            let mut ast = configured_module(dep_ast, loader.cfg_evaluator());
            // Match the compiler pipeline's implicit prelude on every project
            // module so imported sibling function signatures using prelude types
            // (List, Result, Maybe, Map) resolve cleanly across modules (T5597).
            if self.library.is_some()
                && verum_ast::prelude::implicit_prelude_path(&ast)
                    .is_some_and(|path| registry.get_by_path(path).is_some())
            {
                verum_ast::prelude::inject_implicit_prelude_mount(&mut ast);
            }
            let iface_hash = cached_interface
                .unwrap_or_else(|| compute_source_interface_hash(&ast, source.source_mode));
            source.interface_hash = Some(iface_hash);
            let mut info = ModuleInfo::new(
                id,
                source.owner.clone(),
                ast,
                source.file_id,
                source.text.clone(),
            );
            match extract_exports_from_module(&info.ast, id, &source.owner) {
                Ok(exports) => info.exports = exports,
                Err(error) => issues.push(error.to_string().into()),
            }
            registry.register(info);
        }
        control.check()?;
        if let Err(error) = resolve_glob_reexports(&mut registry) {
            issues.push(error.to_string().into());
        }
        control.check()?;
        if let Err(error) = resolve_specific_reexport_kinds(&mut registry) {
            issues.push(error.to_string().into());
        }
        Ok((std::sync::Arc::new(registry), issues))
    }

    fn refresh_with_control(
        &mut self,
        documents: &DocumentStore,
        control: crate::AnalysisControl,
    ) -> Result<bool> {
        control.check()?;
        let Some(root) = self.root.clone() else {
            return Ok(false);
        };
        let root_stamp = std::fs::metadata(&root)
            .ok()
            .and_then(|meta| DiskFileStamp::from_metadata(&meta));
        if let Some((ref saved_stamp, _)) = self.failed_layout {
            if *saved_stamp == root_stamp {
                // Workspace already hit a structural limit at this directory
                // stamp; avoid repeating a full 4,096-file walk on every query.
                return Ok(false);
            }
            self.failed_layout = None;
        }
        self.refresh_count += 1;
        let max_sources = self.effective_source_limit();
        let mut roots: List<(Text, PathBuf)> = List::new();
        let mut cog = Text::new();
        let mut configuration = Text::new();
        let mut has_manifest = false;
        let mut seen_disk_paths: Set<PathBuf> = Set::new();
        for name in ["Verum.toml", "verum.toml"] {
            control.check()?;
            let manifest = root.join(name);
            if manifest.is_file() {
                has_manifest = true;
                seen_disk_paths.insert(manifest.clone());
                let meta = std::fs::metadata(&manifest)?;
                let stamp = DiskFileStamp::from_metadata(&meta);
                configuration = if let Some(ref stamp) = stamp
                    && let Some(cached) = self.disk_cache.get(&manifest)
                    && cached.stamp == *stamp
                {
                    cached.text.clone()
                } else {
                    let text: Text = std::fs::read_to_string(&manifest)?.into();
                    let sha256: [u8; 32] = Sha256::digest(text.as_bytes()).into();
                    self.disk_read_count += 1;
                    if let Some(stamp) = stamp {
                        self.disk_cache.insert(
                            manifest.clone(),
                            CachedDiskFile {
                                stamp,
                                text: text.clone(),
                                sha256,
                            },
                        );
                    }
                    text
                };
                let value: toml::Value =
                    toml::from_str(&configuration).context("Project manifest")?;
                cog = value
                    .get("cog")
                    .and_then(|c| c.get("name"))
                    .and_then(|n| n.as_str())
                    .unwrap_or("")
                    .replace('-', "_")
                    .into();
                if let Some(dependencies) = value.get("dependencies").and_then(|d| d.as_table()) {
                    for (name, dependency) in dependencies {
                        if let Some(path) = dependency.get("path").and_then(|p| p.as_str()) {
                            let location = verum_modules::cog_resolver::CogLocation {
                                name: name.clone().into(),
                                version: Text::new(),
                                root_path: root.join(path).canonicalize()?,
                                artifact_kind: verum_modules::cog_resolver::CogArtifactKind::Source,
                            };
                            roots.push((name.clone().into(), location.source_root()));
                        }
                    }
                }
                break;
            }
        }
        // A manifest selects the project layout. In a loose workspace, `src`
        // is an ordinary namespace and must not hide files beside it.
        let source_root = if has_manifest && root.join("src").is_dir() {
            root.join("src")
        } else {
            root.clone()
        };
        roots.push((Text::new(), source_root.clone()));
        for (name, path) in &self.library_roots {
            roots.push((name.clone(), path.canonicalize()?));
        }
        let previous_sources = &self.sources;
        let mut open = documents.flat_collect_workspace(|uri, doc| {
            // The partial list never reaches dependency resolution.
            if control.is_cancelled() { return Default::default(); }
            uri.to_file_path()
                .ok()
                .map(|path| {
                    let text = match previous_sources.get(&path) {
                        Some(old) if old.text.as_str() == doc.text.as_str() => Cow::Borrowed(&old.text),
                        _ => Cow::Owned(Text::from(doc.text.as_str())),
                    };
                    vec![(path, EditorOverlay {
                        uri: uri.clone(), text, version: doc.version,
                        file_id: doc.file_id, mode: doc.source_mode,
                    })]
                })
                .unwrap_or_default()
        });
        control.check()?;
        open.sort_by(|a, b| a.0.cmp(&b.0));
        // Resolve inline `// /// script` frontmatter path dependencies from open
        // standalone scripts so hover, go-to-definition, completion, and
        // diagnostics work across local path deps without a `verum.toml`.
        for (doc_path, editor) in &open {
            control.check()?;
            if let Some(script_dir) = doc_path.parent() {
                for (dep_name, dep_path) in extract_script_frontmatter_path_deps(editor.text.as_ref().as_str()) {
                    let resolved_root = script_dir.join(&dep_path);
                    if let Ok(canonical_root) = resolved_root.canonicalize() {
                        let location = verum_modules::cog_resolver::CogLocation {
                            name: dep_name.clone().into(),
                            version: Text::new(),
                            root_path: canonical_root,
                            artifact_kind: verum_modules::cog_resolver::CogArtifactKind::Source,
                        };
                        let pair = (Text::from(dep_name), location.source_root());
                        if !roots.contains(&pair) {
                            roots.push(pair);
                        }
                    }
                }
            }
        }
        let open_paths: Map<PathBuf, usize> = open.iter().enumerate()
            .map(|(index, (path, _))| (path.clone(), index)).collect();
        let mut captured: Map<PathBuf, (Cow<'_, Text>, [u8; 32])> = Map::new();
        let mut owners = Map::new();
        let mut bytes = 0;
        for (prefix, directory) in &roots {
            if let Err(err) = capture(
                directory,
                prefix,
                max_sources,
                &open_paths,
                &mut self.disk_cache,
                &mut self.disk_read_count,
                &mut seen_disk_paths,
                &mut captured,
                &mut owners,
                &mut bytes,
                &control,
            ) {
                let msg = err.to_string();
                if is_structural_limit_error(&msg) {
                    self.failed_layout = Some((root_stamp, msg.into()));
                }
                return Err(err);
            }
        }
        self.disk_cache.retain(|path, _| seen_disk_paths.contains(path));
        // Project compilation and editor analysis share the same source identity.
        for path in owners.keys().cloned().collect::<List<_>>() {
            if path.starts_with(&source_root) {
                owners.insert(
                    path.clone(),
                    ModulePath::for_source_file(&source_root, &cog, &path),
                );
            }
        }
        for (path, editor) in &open {
            control.check()?;
            if !owners.contains_key(path) {
                if path.starts_with(&source_root) {
                    owners.insert(
                        path.clone(),
                        ModulePath::for_source_file(&source_root, &cog, path),
                    );
                } else if path.starts_with(&root) {
                    owners.insert(path.clone(), ModulePath::for_source_file(&root, &cog, path));
                } else {
                    continue;
                }
            }
            let sha256 = match &editor.text {
                Cow::Borrowed(_) => self.sources.get(path).expect("borrowed source").sha256,
                Cow::Owned(text) => Sha256::digest(text.as_bytes()).into(),
            };
            captured.insert(path.clone(), (Cow::Borrowed(editor.text.as_ref()), sha256));
        }
        if captured.len() > max_sources {
            let msg = "Project source limit exceeded";
            self.failed_layout = Some((root_stamp, Text::from(msg)));
            anyhow::bail!("{msg}");
        }
        let mut total = 0usize;
        for (text, _) in captured.values() {
            ensure!(text.len() <= 512 * 1024, "Source exceeds analysis limit");
            total += text.len();
        }
        if total > 64 * 1024 * 1024 {
            let msg = "Project byte limit exceeded";
            self.failed_layout = Some((root_stamp, Text::from(msg)));
            anyhow::bail!("{msg}");
        }
        let mut paths: List<_> = captured.keys().cloned().collect();
        paths.sort();
        let mut hash = Sha256::new();
        if let Some(library) = &self.library {
            hash.update(library.identity.sha256.as_bytes());
        }
        hash.update([0]);
        hash.update(configuration.as_bytes());
        roots.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
        for (prefix, path) in &roots {
            hash.update(format!("{prefix}:{path:?}\0").as_bytes());
        }
        let configuration: Text = hex::encode(hash.clone().finalize()).into();
        if configuration != self.configuration {
            self.analyses.clear();
        }
        for path in &paths {
            control.check()?;
            hash.update(path.to_string_lossy().as_bytes());
            hash.update([0]);
            let mode = open_paths.get(path).map_or(SourceMode::Source, |i| open[*i].1.mode);
            hash.update(mode.as_str().as_bytes());
            hash.update([0]);
            hash.update(captured.get(path).unwrap().1);
            hash.update([0]);
        }
        // A semantic generation depends on effective sources, not which editor
        // tabs happen to be open. Document versions and incarnations remain
        // independently guarded by DocumentStore when publishing results.
        let revision: Text = hex::encode(hash.finalize()).into();
        let mut pending = false;
        for (path, editor) in &open {
            if captured.contains_key(path) {
                pending |= editor.read(documents, &control, |doc| {
                    doc.analysis_revision.as_deref() != Some(revision.as_str())
                })?;
            }
        }
        if revision == self.revision && !pending {
            control.check()?;
            // Closing an unchanged editor leaves the source hash intact. Release
            // its read set even when there is no new analysis to publish.
            self.analyses.retain(|path, _| open_paths.contains_key(path));
            // Open/close and version-only changes still update source receipts.
            for identity in &mut self.identities {
                let version = identity.uri.to_file_path().ok().and_then(|path| {
                    open_paths.get(&path).map(|i| open[*i].1.version)
                });
                if identity.version != version {
                    // Source receipts also carry editor incarnations. A cached
                    // topology must not retain a closed or older version even
                    // when the effective source and semantic revision agree.
                    self.topology = None;
                    identity.version = version;
                }
            }
            return Ok(false);
        }
        let mut sources = Map::new();
        for path in paths {
            control.check()?;
            let (text, sha256) = captured.remove(&path).unwrap();
            let text = text.into_owned();
            let opened = open_paths.get(&path).map(|i| &open[*i].1);
            let source_mode = opened.map_or(SourceMode::Source, |editor| editor.mode);
            // Compiler source identity is independent of an editor incarnation.
            // Reopening identical text must not rewrite every imported AST span.
            let (file_id, ast, version) = if let Some(old) = self
                .sources
                .get(&path)
                .filter(|old| old.text == text)
            {
                let ast = if old.source_mode == source_mode { old.ast.clone() }
                    else { crate::source_parsing::parse_with_mode(&text, old.file_id, source_mode).ok().map(Shared::new) };
                (old.file_id, ast, opened.map(|editor| editor.version))
            } else if let Some(editor) = opened {
                let ast = editor.syntax(documents, &control, &mut self.editor_ast_copies)?;
                (editor.file_id, ast, Some(editor.version))
            } else {
                let uri = Url::from_file_path(&path).map_err(|_| anyhow::anyhow!("Source URI"))?;
                let id = documents.get_file_id(&uri);
                let ast = crate::source_parsing::parse(&text, id).ok().map(Shared::new);
                (id, ast, None)
            };
            let module_ast = if source_mode == SourceMode::Script {
                self.sources.get(&path)
                    .filter(|old| old.text == text)
                    .map(|old| old.dependency_ast().cloned())
                    .unwrap_or_else(|| crate::source_parsing::parse(&text, file_id).ok().map(Shared::new))
            } else { None };
            let cached_interface = self
                .sources
                .get(&path)
                .filter(|old| {
                    old.text == text
                        && old.source_mode == source_mode
                        && configuration == self.configuration
                })
                .and_then(|old| old.interface_hash);
            sources.insert(
                path.clone(),
                Source {
                    source_mode,
                    path: path.clone(),
                    text,
                    sha256,
                    file_id,
                    ast,
                    module_ast,
                    version,
                    owner: owners.remove(&path).unwrap(),
                    module_id: self.sources.get(&path).and_then(|old| old.module_id),
                    interface_hash: cached_interface,
                },
            );
        }
        drop(captured);
        let mut loader = ModuleLoader::new(&source_root);
        if !cog.is_empty() {
            loader.set_cog_name(cog.as_str());
        }
        let snapshot: Map<_, _> = sources
            .iter()
            .map(|(path, source)| (path.clone(), (source.owner.clone(), source.text.clone())))
            .collect();
        loader.set_owned_source_snapshot(snapshot);
        let mut cogs = verum_modules::cog_resolver::CogResolver::new();
        for (prefix, directory) in &roots {
            if !prefix.is_empty() {
                cogs.register_cog(prefix.clone(), "", directory.clone());
            }
        }
        loader.set_cog_resolver(cogs);
        // A new editor incarnation of an already captured source can share
        // the committed registry. Retry failed loads so script-specific issues
        // are recomputed for the current set of editors.
        let cached = self.registry.as_ref()
            .filter(|_| revision == self.revision && self.issues.is_empty())
            .cloned();
        let reuse = cached.is_some();
        let (base, mut issues) = if let Some(base) = cached {
            (base, List::new())
        } else {
            self.build_registry(&mut sources, roots.as_slice(), cog.as_str(), &mut loader, &control)?
        };
        // Only registered modules have a fingerprint. Borrow their already
        // captured text and AST for the duration of definition lookup.
        let module_sources: Map<ModuleId, &Source> = sources.values()
            .filter(|source| source.interface_hash.is_some())
            .filter_map(|source| Some((source.module_id?, source)))
            .collect();

        // Use a checked, still open member of this generation as an anchor.
        // A partially published, interrupted edit can have a different revision
        // even when the project has returned to its last committed content.
        let retained = if reuse {
            self.analyses.iter().find_map(|(path, receipt)| {
                if receipt.revision != revision {
                    return None;
                }
                let uri = Url::from_file_path(path).ok()?;
                documents.with_document(&uri, |doc| {
                    (doc.file_id == receipt.file_id
                        && doc.analysis_revision.as_deref() == Some(revision.as_str()))
                        .then(|| (receipt.dep_interfaces.clone(), doc.diagnostic_sources.clone()))
                })?
            })
        } else {
            None
        };
        let (interface_hashes, diagnostic_sources) = if let Some(tables) = retained {
            tables
        } else {
            let interfaces: InterfaceHashes = module_sources.iter()
                .filter_map(|(id, source)| Some((*id, source.interface_hash?)))
                .collect();
            let diagnostics = sources.values().map(|source| {
                Ok((source.file_id, crate::diagnostics::DiagnosticSource {
                    module_path: source.owner.to_string().into(),
                    uri: Url::from_file_path(&source.path).map_err(|_| anyhow::anyhow!("Source URI"))?,
                    text: source.text.clone(),
                    source_hash: hex::encode(source.sha256).into(),
                    docs: Default::default(),
                }))
            }).collect::<Result<Map<_, _>>>()?;
            (Shared::new(interfaces), Shared::new(diagnostics))
        };
        for (path, editor) in open {
            control.check()?;
            let Some(source) = sources.get(&path) else {
                continue;
            };
            let (file_id, version, source_mode) = (editor.file_id, editor.version, editor.mode);
            let uri = editor.uri.clone();
            if let Some(receipt) = self.analyses.get_mut(&path) {
                let doc_matches = documents
                    .with_document(&uri, |doc| {
                        doc.file_id == receipt.file_id
                            && doc.analysis_revision.as_deref() == Some(receipt.revision.as_str())
                    })
                    .unwrap_or(false);
                if reuse && doc_matches && receipt.revision == revision {
                    // A sibling opened in this generation. The existing
                    // document already holds both of the retained tables.
                    continue;
                }
                if doc_matches && receipt.reads.rebase_if_unchanged(base.clone()) {
                    documents.publish_analysis(&uri, (file_id, version), &control, |doc| {
                        doc.diagnostic_sources = diagnostic_sources.clone();
                        doc.analysis_revision = Some(revision.clone());
                    })?;
                    receipt.revision = revision.clone();
                    receipt.dep_interfaces = interface_hashes.clone();
                    continue;
                }
                // T5636 / M4B: If this document's own source did not change and
                // every cross-module dependency it read kept an identical
                // interface + inferred-properties fingerprint (body-only edit in
                // a dependency), skip re-running TypeChecker and only refresh
                // binding definition locations against the updated source spans.
                let no_foreign_diags = documents
                    .with_document(&uri, |doc| {
                        doc.diagnostics.iter().all(|diag| {
                            diag.primary_span()
                                .is_none_or(|span| span.file.as_str() == uri.as_str() || span.file.is_empty())
                        })
                    })
                    .unwrap_or(false);
                if doc_matches
                    && receipt.self_sha256 == source.sha256
                    && no_foreign_diags
                    && receipt.reads.rebase_if_interface_unchanged(
                        base.clone(),
                        |mod_id, _, _| {
                            Some(mod_id) != source.module_id
                                && receipt.dep_interfaces.get(&mod_id).is_some()
                                && receipt.dep_interfaces.get(&mod_id)
                                    == interface_hashes.get(&mod_id)
                        },
                    )
                {
                    let refresh_registry = SharedModuleRegistry::from_registry((*base).clone());
                    let locations: List<_> = receipt.binding_targets.iter()
                        .map(|(dep_mod, orig_name)| definition_target(
                            &refresh_registry, &module_sources, &base, *dep_mod, orig_name.clone(),
                        ).unwrap_or_default())
                        .collect();
                    documents.publish_analysis(&uri, (file_id, version), &control, |doc| {
                        doc.diagnostic_sources = diagnostic_sources.clone();
                        doc.analysis_revision = Some(revision.clone());
                        for (binding, target) in doc.project_bindings.iter_mut()
                            .filter(|binding| !binding.script_module).zip(locations) {
                            binding.definition = target.location;
                            binding.sdk_export = target.sdk_export;
                        }
                    })?;
                    receipt.revision = revision.clone();
                    receipt.dep_interfaces = interface_hashes.clone();
                    self.interface_reuse_count += 1;
                    continue;
                }
            }
            let (observed, reads) = base.observe_reads();
            let registry = SharedModuleRegistry::from_registry(observed);
            if source.source_mode == SourceMode::Script && source.module_ast.is_none() {
                if let Some(ast) = source.ast.as_deref() {
                    let id = source.module_id.expect("source identity allocated");
                    match loader.load_module(&source.owner, id) {
                        Err(error) => issues.push(error.to_string().into()),
                        Ok(_) if registry.read().get_by_path(source.owner.to_string().as_str()).is_some() => {
                            issues.push(format!("Source module {} conflicts with an installed library module", source.owner).into());
                        }
                        Ok(_) => {
                            let ast = configured_module(ast, loader.cfg_evaluator());
                            let mut info = ModuleInfo::new(id, source.owner.clone(), ast, source.file_id, source.text.clone());
                            info.exports = extract_exports_from_module(&info.ast, id, &source.owner)?;
                            // Only this entry's checker sees the script AST. The shared
                            // dependency registry retains source-declared module rules.
                            // This local write conservatively disables read-set reuse.
                            registry.write().register(info);
                        }
                    }
                }
            }
            let info = registry.read().get_by_path(source.owner.to_string().as_str())
                .filter(|info| Some(info.id) == source.module_id);
            let Some(info) = info else {
                documents.publish_analysis(&uri, (file_id, version), &control, |doc| {
                    doc.diagnostic_sources = diagnostic_sources.clone();
                    doc.analysis_revision = Some(revision.clone());
                    doc.library_metadata = self.library_identity().cloned();
                    doc.project_module_path = None;
                    doc.project_bindings.clear();
                    doc.mount_resolutions.clear();
                    if doc.module.is_some() {
                        doc.diagnostics =
                            List::from_iter([verum_diagnostics::DiagnosticBuilder::error()
                                .message(format!(
                                    "Module {} is unavailable in this source generation",
                                    source.owner
                                ))
                                .build()]);
                    }
                })?;
                // A parse failure or unavailable module has no reusable reads.
                self.analyses.remove(&path);
                continue;
            };
            control.check()?;
            let mut checker = if let Some(library) = &self.library {
                let mut checker = TypeChecker::new_with_core_snapshot(library.snapshot.clone());
                checker.set_module_registry(registry.as_inner().clone());
                checker
            } else {
                TypeChecker::with_shared_registry(registry.clone())
            };
            checker.set_cfg_target(loader.cfg_evaluator().config().clone());
            checker.set_analysis_control(control.clone());
            checker.seed_module_properties(&info.ast.items);
            checker.register_builtins();
            if let Some(library) = &self.library {
                checker.register_stdlib_types_for_module(&info.ast);
                for (name, declaration) in library.index().context_decl_nodes() {
                    control.check()?;
                    checker.register_protocol_as_context(name.clone());
                    checker.register_stdlib_context_full(name.clone(), declaration.clone());
                }
            }
            // The compiler checks user declarations under the selected prelude.
            // Keep its synthetic mount out of source navigation (its span starts
            // at zero and could otherwise shadow the first written import).
            let mut checked_module = std::borrow::Cow::Borrowed(&info.ast);
            if self.library.is_some()
                && verum_ast::prelude::implicit_prelude_path(&info.ast)
                    .is_some_and(|path| registry.read().get_by_path(path).is_some())
            {
                verum_ast::prelude::inject_implicit_prelude_mount(checked_module.to_mut());
            }
            checker.set_user_code_phase();
            checker.set_current_cog(cog.clone());
            checker.set_current_module(info.id);
            checker.set_current_module_path(info.path.to_string());
            control.check()?;
            let mut binding_targets: List<(ModuleId, Text)> = List::new();
            // An unchanged file reopened in the editor keeps the compiler's
            // previous identity, but its editor symbols need the new FileId.
            let parsed = if source.file_id == file_id {
                source.ast.clone()
            } else {
                editor.syntax(documents, &control, &mut self.editor_ast_copies)?
            };
            let input = ProjectInput {
                text: editor.text.into_owned().into(), version, file_id, source_mode,
                parsed: parsed.as_deref(),
            };
            documents.analyse_project_document(&uri, input, &control, |doc| {
                doc.diagnostic_sources = diagnostic_sources.clone();
                doc.check_project(&mut checker, &checked_module, revision.clone())?;
                doc.project_module_path = Some(info.path.to_string().into());
                project_editor_spans(doc, checked_module.file_id);
                doc.library_metadata = self.library_identity().cloned();
                let mut imports = ImportResolver::new();
                {
                    // Keep written imports first. Compiler-selected script imports
                    // have no source range and cannot own a badge at byte zero.
                    let synthetic = |item: &verum_ast::Item| item.span.start == 0 && item.span.end == 0;
                    let written = checked_module.items.iter().filter(|item| !synthetic(item));
                    let script = checked_module.items.iter().filter(|item| {
                        synthetic(item) && checked_module.is_script()
                            && !verum_ast::prelude::is_injected_prelude_mount(item, checked_module.file_id)
                    });
                    for item in written.chain(script) {
                        if let ItemKind::Mount(decl) = &item.kind {
                            let implicit = synthetic(item);
                            if implicit && let verum_ast::MountTreeKind::Path(path) = &decl.tree.kind {
                                let full = path.to_string().replace("::", ".");
                                if let Some(owner) = self.library.as_ref()
                                    .and_then(|sdk| sdk.registry.get_by_path(&full)) {
                                    let name = Text::from(path.last_segment_name());
                                    doc.project_bindings.push(ProjectBinding {
                                        original_name: name.clone(), name, script_module: true,
                                        kind: verum_modules::ExportKind::Module,
                                        source_module: owner.path.to_string().into(), type_display: "module".into(),
                                        definition: None, sdk_export: None,
                                    });
                                    continue;
                                }
                            }
                            let import = match imports.resolve_import_in_registry(decl, info.id, &base) {
                                Ok(import) => import,
                                Err(_) if implicit => continue,
                                Err(error) => {
                                    doc.mount_resolutions.insert(item.span.start, MountResolution::Unresolved {
                                        reason: error.to_string().into(),
                                    });
                                    continue;
                                }
                            };
                            let start = doc.project_bindings.len();
                            for binding in import.items {
                                // Navigation and type displays share the same dependency receipt.
                                registry.read().get(binding.source_module);
                                let orig_name = binding.original_name.clone();
                                let target = definition_target(
                                    &registry,
                                    &module_sources,
                                    &base,
                                    binding.source_module,
                                    binding.original_name,
                                ).unwrap_or_default();
                                let ty = if binding.kind == verum_modules::ExportKind::Type {
                                    checker.resolved_type(binding.name.as_str()).cloned()
                                } else {
                                    None
                                }
                                .or_else(|| {
                                    checker
                                        .ctx_env_lookup(binding.name.as_str())
                                        .map(|scheme| scheme.ty.clone())
                                });
                                let type_display =
                                    ty.map(|ty| ty.to_string()).unwrap_or_default().into();
                                binding_targets.push((binding.source_module, orig_name.clone()));
                                doc.project_bindings.push(ProjectBinding {
                                    original_name: orig_name,
                                    kind: binding.kind,
                                    name: binding.name,
                                    type_display,
                                    source_module: base
                                        .get(binding.source_module)
                                        .map(|info| info.path.to_string().into())
                                        .unwrap_or_default(),
                                    definition: target.location,
                                    sdk_export: target.sdk_export,
                                    script_module: false,
                                });
                            }
                            if !implicit {
                                doc.mount_resolutions.insert(item.span.start, MountResolution::Resolved {
                                    bindings: start..doc.project_bindings.len(),
                                });
                            }
                        }
                    }
                }
                Ok(())
            })?;
            self.analyses.insert(path, AnalysisReceipt {
                file_id,
                self_sha256: source.sha256,
                revision: revision.clone(),
                reads,
                dep_interfaces: interface_hashes.clone(),
                binding_targets,
            });
        }
        control.check()?;
        self.identities = sources
            .values()
            .map(|source| SourceIdentity {
                source_mode: source.source_mode,
                module: source.owner.to_string().into(),
                uri: Url::from_file_path(&source.path).unwrap(),
                source_hash: hex::encode(source.sha256).into(),
                version: source.version,
                parsed: source.ast.is_some(),
            })
            .collect();
        self.identities.sort_by(|a, b| a.uri.cmp(&b.uri));
        self.analyses.retain(|path, _| open_paths.contains_key(path));
        self.configuration = configuration;
        self.sources = sources;
        self.cfg = loader.cfg_evaluator().clone();
        self.registry = Some(base);
        self.topology = None;
        self.issues = issues;
        self.revision = revision;
        Ok(true)
    }
}
fn compute_source_interface_hash(ast: &Module, source_mode: SourceMode) -> [u8; 32] {
    let mut hasher = Sha256::new();
    hasher.update(b"verum-lsp-iface-v2\0");
    hasher.update(source_mode.as_str().as_bytes());
    hasher.update([0]);
    hasher.update(verum_modules::module_interface_fingerprint(ast));

    // Soundness guards (T5636 / M4B):
    // 1. Fold inferred computational properties for every declared function/method so
    //    changing a body from pure to IO/Mutates invalidates downstream `pure fn` callers.
    // 2. Fold each body's scope-cleanup presence and called-symbol set so changes that
    //    flip `TypeChecker::source_callable_requirement` (e.g. adding a `let` local or a
    //    new call edge that changes `fn() -> T` vs `async fn() -> T` or intrinsic
    //    forwarding evidence) always invalidate downstream consumers.
    let mut inferrer = verum_types::computational_properties::PropertyInferrer::new();
    inferrer.seed_from_items(&ast.items);
    let mut props_table: std::collections::BTreeMap<String, BodyInterfaceSummary> =
        std::collections::BTreeMap::new();
    collect_inferred_properties(&ast.items, "", &mut inferrer, &mut props_table);
    hasher.update(b"\0props:");
    for (name, summary) in &props_table {
        hasher.update(name.as_bytes());
        hasher.update(b"=");
        for prop in &summary.properties {
            hasher.update(prop.as_bytes());
            hasher.update(b",");
        }
        hasher.update(if summary.has_scope_cleanup { b"|C1|" } else { b"|C0|" });
        for callee in &summary.callees {
            hasher.update(callee.as_bytes());
            hasher.update(b",");
        }
        hasher.update(b";");
    }
    hasher.finalize().into()
}

#[derive(Default)]
struct BodyInterfaceSummary {
    properties: std::collections::BTreeSet<String>,
    has_scope_cleanup: bool,
    callees: std::collections::BTreeSet<String>,
}

struct BodySummaryCollector {
    has_scope_cleanup: bool,
    callees: std::collections::BTreeSet<String>,
}

impl verum_ast::visitor::Visitor for BodySummaryCollector {
    fn visit_stmt(&mut self, stmt: &verum_ast::Stmt) {
        use verum_ast::StmtKind;
        match &stmt.kind {
            StmtKind::Let { value: Some(_), .. }
            | StmtKind::LetElse { .. }
            | StmtKind::Expr { .. } => {
                self.has_scope_cleanup = true;
            }
            _ => {}
        }
        verum_ast::visitor::walk_stmt(self, stmt);
    }

    fn visit_expr(&mut self, expr: &verum_ast::Expr) {
        use verum_ast::expr::{ExprKind, UnOp};
        match &expr.kind {
            ExprKind::Closure { .. } => {
                self.callees.insert("<closure>".to_string());
                return;
            }
            ExprKind::Call { func, .. } => {
                if let ExprKind::Path(path) = &func.kind {
                    self.callees.insert(format!("call:{path}"));
                } else {
                    self.callees.insert("call:<indirect>".to_string());
                }
            }
            ExprKind::MethodCall { method, .. } => {
                self.has_scope_cleanup = true;
                self.callees.insert(format!("method:{}", method.name));
            }
            ExprKind::Await(_) => {
                self.callees.insert("<await>".to_string());
            }
            ExprKind::Yield(_) => {
                self.callees.insert("<yield>".to_string());
            }
            ExprKind::Spawn { .. } => {
                self.callees.insert("<spawn>".to_string());
            }
            ExprKind::Select { .. } => {
                self.callees.insert("<select>".to_string());
            }
            ExprKind::For { .. } | ExprKind::Match { .. } => {
                self.has_scope_cleanup = true;
            }
            ExprKind::Field { .. }
            | ExprKind::TupleIndex { .. }
            | ExprKind::OptionalChain { .. }
            | ExprKind::Index { .. } => {
                self.has_scope_cleanup = true;
            }
            ExprKind::Unary {
                op: UnOp::Ref | UnOp::RefMut,
                ..
            } => {
                self.has_scope_cleanup = true;
            }
            ExprKind::Binary { op, .. } if op.is_assignment() => {
                self.has_scope_cleanup = true;
            }
            _ => {}
        }
        verum_ast::visitor::walk_expr(self, expr);
    }

    fn visit_item(&mut self, _: &verum_ast::Item) {
        // Nested item declarations disable lexical source_body_calls in verum_types.
        self.callees.insert("<nested-item>".to_string());
    }
}

fn summarize_function_body(func: &verum_ast::decl::FunctionDecl) -> (bool, std::collections::BTreeSet<String>) {
    use verum_ast::visitor::Visitor;
    let mut collector = BodySummaryCollector {
        has_scope_cleanup: false,
        callees: std::collections::BTreeSet::new(),
    };
    if let verum_common::Maybe::Some(body) = &func.body {
        match body {
            verum_ast::FunctionBody::Block(block) => collector.visit_block(block),
            verum_ast::FunctionBody::Expr(expr) => collector.visit_expr(expr),
        }
    }
    (collector.has_scope_cleanup, collector.callees)
}

fn collect_inferred_properties(
    items: &[verum_ast::Item],
    prefix: &str,
    inferrer: &mut verum_types::computational_properties::PropertyInferrer,
    out: &mut std::collections::BTreeMap<String, BodyInterfaceSummary>,
) {
    for item in items {
        match &item.kind {
            ItemKind::Function(func) => {
                let key = if prefix.is_empty() {
                    func.name.name.to_string()
                } else {
                    format!("{prefix}.{}", func.name.name)
                };
                let props = inferrer
                    .context()
                    .get_function_properties(&func.name.name)
                    .cloned()
                    .unwrap_or_else(|| inferrer.infer_function_decl(func));
                let (has_cleanup, callees) = summarize_function_body(func);
                let entry = out.entry(key).or_default();
                for p in props.iter() {
                    entry.properties.insert(format!("{p:?}"));
                }
                entry.has_scope_cleanup |= has_cleanup;
                entry.callees.extend(callees);
            }
            ItemKind::Impl(imp) => {
                for (idx, impl_item) in imp.items.iter().enumerate() {
                    if let verum_ast::decl::ImplItemKind::Function(func) = &impl_item.kind {
                        let key = format!("{prefix}#impl{idx}.{}", func.name.name);
                        let props = inferrer.infer_function_decl(func);
                        let (has_cleanup, callees) = summarize_function_body(func);
                        let entry = out.entry(key).or_default();
                        for p in props.iter() {
                            entry.properties.insert(format!("{p:?}"));
                        }
                        entry.has_scope_cleanup |= has_cleanup;
                        entry.callees.extend(callees);
                    }
                }
            }
            ItemKind::Module(m) => {
                if let verum_common::Maybe::Some(inner) = &m.items {
                    let sub_prefix = if prefix.is_empty() {
                        m.name.name.to_string()
                    } else {
                        format!("{prefix}.{}", m.name.name)
                    };
                    collect_inferred_properties(inner, &sub_prefix, inferrer, out);
                }
            }
            _ => {}
        }
    }
}

fn module_path(root: &Path, path: &Path, prefix: &str) -> Result<ModulePath> {
    let relative = path.strip_prefix(root)?;
    let mut parts: List<Text> = relative
        .with_extension("")
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned().into())
        .collect();
    if parts
        .last()
        .is_some_and(|p| p == "mod" || (parts.len() == 1 && (p == "main" || p == "lib")))
    {
        parts.pop();
    }
    let mut all = List::new();
    if !prefix.is_empty() {
        all.push(prefix.into());
    }
    all.extend(parts);
    Ok(ModulePath::new(all))
}
fn is_structural_limit_error(msg: &str) -> bool {
    msg.contains("Project source limit exceeded")
        || msg.contains("Project byte limit exceeded")
        || msg.contains("Project directory depth exceeded")
}

#[allow(clippy::too_many_arguments)]
fn capture(
    root: &Path,
    prefix: &str,
    max_sources: usize,
    open_paths: &Map<PathBuf, usize>,
    disk_cache: &mut Map<PathBuf, CachedDiskFile>,
    disk_read_count: &mut u64,
    seen_disk_paths: &mut Set<PathBuf>,
    sources: &mut Map<PathBuf, (Cow<'_, Text>, [u8; 32])>,
    owners: &mut Map<PathBuf, ModulePath>,
    bytes: &mut usize,
    control: &crate::AnalysisControl,
) -> Result<()> {
    // Explicit bounded worklist (no unbounded recursion on deep directory trees).
    let mut worklist: List<(PathBuf, usize)> = List::new();
    worklist.push((root.to_path_buf(), 0));
    while let Some((directory, depth)) = worklist.pop() {
        control.check()?;
        ensure!(depth <= 64, "Project directory depth exceeded");
        for entry in std::fs::read_dir(&directory)? {
            control.check()?;
            let entry = entry?;
            let path = entry.path();
            let kind = entry.file_type()?;
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if name.starts_with('.')
                || matches!(name.as_ref(), "target" | "node_modules" | "build" | "dist")
            {
                continue;
            }
            if kind.is_dir() {
                worklist.push((path, depth + 1));
            } else if kind.is_file() && path.extension().is_some_and(|ext| ext == "vr") {
                ensure!(sources.len() < max_sources, "Project source limit exceeded");
                owners.insert(path.clone(), module_path(root, &path, prefix)?);
                if open_paths.contains_key(&path) {
                    // Effective contents come from the open editor buffer; avoid disk I/O.
                    continue;
                }
                seen_disk_paths.insert(path.clone());
                let meta = entry.metadata()?;
                let size = meta.len();
                ensure!(
                    size <= 512 * 1024,
                    "Source exceeds analysis limit: {}",
                    path.display()
                );
                let stamp = DiskFileStamp::from_metadata(&meta);
                let (text, sha256) = if let Some(ref stamp) = stamp
                    && let Some(cached) = disk_cache.get(&path)
                    && cached.stamp == *stamp
                {
                    (cached.text.clone(), cached.sha256)
                } else {
                    let text: Text = std::fs::read_to_string(&path)?.into();
                    let sha256: [u8; 32] = Sha256::digest(text.as_bytes()).into();
                    *disk_read_count += 1;
                    if let Some(stamp) = stamp {
                        disk_cache.insert(
                            path.clone(),
                            CachedDiskFile {
                                stamp,
                                text: text.clone(),
                                sha256,
                            },
                        );
                    }
                    (text, sha256)
                };
                *bytes += text.len();
                ensure!(*bytes <= 64 * 1024 * 1024, "Project byte limit exceeded");
                sources.insert(path, (Cow::Owned(text), sha256));
            }
        }
    }
    Ok(())
}

pub(crate) fn declaration_name(item: &verum_ast::Item) -> Option<&verum_ast::Ident> {
    match &item.kind {
        ItemKind::Function(decl) => Some(&decl.name),
        ItemKind::Type(decl) => Some(&decl.name),
        ItemKind::Const(decl) => Some(&decl.name),
        ItemKind::Context(decl) => Some(&decl.name),
        ItemKind::Protocol(decl) => Some(&decl.name),
        ItemKind::Module(decl) => Some(&decl.name),
        _ => None,
    }
}

#[derive(Default)]
struct DefinitionTarget {
    location: Option<Location>,
    sdk_export: Option<(Text, Text)>,
}

/// Follow the compiler-resolved public mount graph, preserving aliases at each hop.
/// A cycle or unavailable source has no invented navigation target.
fn definition_target(
    registry: &SharedModuleRegistry,
    sources: &Map<ModuleId, &Source>,
    base: &ModuleRegistry,
    mut module: ModuleId,
    mut name: Text,
) -> Option<DefinitionTarget> {
    let mut visited = Set::new();
    let mut resolver = ImportResolver::new();
    while visited.insert((module, name.clone())) {
        let info = registry.read().get(module)?;
        if info.file_id.is_dummy() {
            // The projected SDK registry points through its own re-exports
            // directly to the declaring module. It has no workspace Source.
            let export = info.exports.get(&name)?;
            if !export.visibility.is_public() { return None; }
            let owner = registry.read().get(export.source_module)?;
            let original = export.original_name.as_ref().unwrap_or(&export.name);
            return Some(DefinitionTarget {
                location: None,
                sdk_export: Some((owner.path.to_string().into(), original.clone())),
            });
        }
        let source = sources.get(&module)?;
        for item in &info.ast.items {
            let declared = declaration_name(item);
            if let Some(ident) = declared.filter(|ident| ident.as_str() == name.as_str()) {
                return Some(DefinitionTarget {
                    location: Some(Location {
                        uri: Url::from_file_path(&source.path).ok()?,
                        range: ast_span_to_range(&ident.span, &source.text),
                    }),
                    sdk_export: None,
                });
            }
        }
        let next = info.ast.items.iter().find_map(|item| {
            let ItemKind::Mount(decl) = &item.kind else {
                return None;
            };
            if decl.visibility != verum_ast::Visibility::Public {
                return None;
            }
            resolver
                .resolve_import_in_registry(decl, module, base)
                .ok()?
                .items
                .into_iter()
                .find(|binding| binding.name == name)
        })?;
        module = next.source_module;
        name = next.original_name;
    }
    None
}

/// Extract local path dependencies declared inside a PEP-723-style
/// `// /// script` ... `// ///` frontmatter block.
///
/// Supports both array-of-tables syntax:
/// `dependencies = [{ name = "helper", path = "./helper" }]`
/// and table syntax:
/// `[dependencies]` / `helper = { path = "./helper" }`.
pub(crate) fn extract_script_frontmatter_path_deps(source: &str) -> Vec<(String, String)> {
    let stripped = source.strip_prefix('\u{FEFF}').unwrap_or(source);
    let mut lines = stripped.lines();
    let mut in_block = false;
    let mut toml_body = String::new();

    for line in &mut lines {
        let trimmed = line.trim();
        if !in_block {
            if trimmed.is_empty() || trimmed.starts_with("#!") {
                continue;
            }
            if trimmed == "// /// script" {
                in_block = true;
                continue;
            }
            return Vec::new();
        }
        if trimmed == "// ///" {
            break;
        }
        if let Some(rest) = trimmed.strip_prefix("//") {
            toml_body.push_str(rest.strip_prefix(' ').unwrap_or(rest));
            toml_body.push('\n');
        } else {
            return Vec::new();
        }
    }

    if !in_block || toml_body.trim().is_empty() {
        return Vec::new();
    }

    let Ok(val) = toml::from_str::<toml::Value>(&toml_body) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    match val.get("dependencies") {
        Some(toml::Value::Array(items)) => {
            for item in items {
                if let Some(table) = item.as_table()
                    && let Some(name) = table.get("name").and_then(|v| v.as_str())
                    && let Some(path) = table.get("path").and_then(|v| v.as_str())
                {
                    out.push((name.replace('-', "_"), path.to_string()));
                }
            }
        }
        Some(toml::Value::Table(table)) => {
            for (name, spec) in table {
                if let Some(path) = spec.get("path").and_then(|v| v.as_str()) {
                    out.push((name.replace('-', "_"), path.to_string()));
                }
            }
        }
        _ => {}
    }
    out
}

#[cfg(test)]
mod script_frontmatter_tests {
    use super::extract_script_frontmatter_path_deps;

    #[test]
    fn extracts_array_and_table_path_deps() {
        let array_src = r#"#!/usr/bin/env verum
// /// script
// dependencies = [
//   "json@1",
//   { name = "my-helper", path = "./local/helper" }
// ]
// ///
print("ok");
"#;
        assert_eq!(
            extract_script_frontmatter_path_deps(array_src),
            vec![("my_helper".to_string(), "./local/helper".to_string())]
        );

        let table_src = r#"// /// script
// [dependencies]
// utils = { path = "../utils" }
// ///
print("ok");
"#;
        assert_eq!(
            extract_script_frontmatter_path_deps(table_src),
            vec![("utils".to_string(), "../utils".to_string())]
        );
    }

    #[test]
    fn non_script_files_return_empty() {
        assert!(extract_script_frontmatter_path_deps("fn main() {}\n").is_empty());
    }
}

#[cfg(test)]
#[path = "../tests/project_context/receipt_retention.rs"]
mod receipt_retention;
