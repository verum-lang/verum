#![allow(unexpected_cfgs)]
// Suppress informational clippy lints
#![allow(clippy::result_large_err)]
#![allow(clippy::large_enum_variant)]
#![allow(clippy::type_complexity)]
#![allow(clippy::too_many_arguments)]
#![allow(clippy::missing_safety_doc)]
#![allow(clippy::cast_precision_loss)]
#![allow(clippy::cast_possible_truncation)]
#![allow(clippy::collapsible_if)]
#![allow(clippy::collapsible_match)]
#![allow(clippy::match_like_matches_macro)]
#![allow(clippy::vec_init_then_push)]
#![allow(clippy::should_implement_trait)]
#![allow(clippy::filter_map_identity)]
#![allow(clippy::manual_filter_map)]
#![allow(clippy::unnecessary_filter_map)]
//! Module system for the Verum programming language.
//!
//! This crate provides comprehensive module resolution, loading, and management
//! for the Verum compiler. It implements the Verum module system with three
//! core responsibilities: namespace management (hierarchical modules), visibility
//! control (private-by-default with public/public(crate)/public(super)/public(in path)),
//! and dependency resolution (deterministic, unambiguous name resolution).
//!
//! # Overview
//!
//! The module system provides:
//!
//! - **Name Resolution**: Resolves identifiers to their definitions across modules
//! - **Module Loading**: Loads modules from the filesystem (.vr files)
//! - **Dependency Management**: Tracks module dependencies and compilation order
//! - **Import/Export**: Manages visibility and re-exports
//! - **Caching**: Caches parsed modules for performance
//! - **Language Profiles**: Profile-aware module control (Application/Systems/Research)
//! - **Protocol Coherence**: Orphan rule validation and overlap detection
//!
//! # Architecture
//!
//! ```text
//! ┌─────────────────┐
//! │ ModuleLoader │ ← Loads .vr files from filesystem
//! └────────┬────────┘
//!  │
//!  v
//! ┌─────────────────┐
//! │ ProfileChecker │ ← Validates language profile compatibility
//! └────────┬────────┘
//!  │
//!  v
//! ┌─────────────────┐
//! │ DependencyGraph│ ← Builds module dependency graph
//! └────────┬────────┘
//!  │
//!  v
//! ┌─────────────────┐
//! │ NameResolver │ ← Resolves names with scope rules
//! └────────┬────────┘
//!  │
//!  v
//! ┌─────────────────┐
//! │VisibilityChecker│ ← Checks access permissions
//! └────────┬────────┘
//!  │
//!  v
//! ┌─────────────────┐
//! │CoherenceChecker │ ← Validates protocol implementations
//! └─────────────────┘
//! ```
//!
//! # Language Profiles
//!
//! Verum supports three language profiles:
//! - **Application**: Safe, productive, async-first (default)
//! - **Systems**: Unsafe allowed, manual memory management
//! - **Research**: Formal verification, dependent types, proofs
//!
//! Modules can declare their profile with `@profile(application)`, `@profile(systems)`,
//! or `@profile(research)`. Child modules inherit parent profile restrictions.
//!
//! # Example Usage
//!
//! ```rust,ignore
//! use verum_modules::{ModuleLoader, NameResolver, ProfileChecker};
//! use std::path::Path;
//!
//! // Create module loader
//! let mut loader = ModuleLoader::new(Path::new("src"));
//!
//! // Load module
//! let module_info = loader.load_and_parse(&ModulePath::root(), ModuleId::new(0))?;
//!
//! // Check profile compatibility
//! let profile_checker = ProfileChecker::new(LanguageProfile::Application);
//! profile_checker.check_module(&module_info)?;
//!
//! // Resolve names
//! let resolver = NameResolver::new();
//! resolver.resolve(&module_info)?;
//! ```
//!
//! # Key Design Principles
//!
//! - Explicit is better than implicit (no magical globals)
//! - File system mirrors module hierarchy
//! - Visibility defaults to private (principle of least privilege)
//! - Name resolution is deterministic and unambiguous

#![deny(missing_debug_implementations)]
#![deny(rust_2018_idioms)]
#![allow(dead_code)]

// v6.0-BALANCED semantic types (MANDATORY)
use verum_common::{List, Map, Maybe, Set, Shared, Text};

pub mod cache;
pub mod cog_resolver;
pub mod coherence;
pub mod dependency;
pub mod documentation;
mod observations;
pub use observations::{ModuleDependencies, ModuleObservations};
pub mod error;
pub mod exports;
pub mod imports;
pub mod interface_fingerprint;
pub use interface_fingerprint::{hash_span_insensitive, module_interface_fingerprint};
pub use verum_ast::mount_paths;
pub mod loader;
// File-relative mount resolution (#5 / P1.5) — plugs
// `mount ./helper.vr;` into the existing module-path
// pipeline by synthesising a module name per loaded file.
pub mod file_mount;
pub mod parallel;
pub mod path;
pub mod profile;
pub mod refinement_info;
pub mod resolver;
pub mod suggestions;
pub mod visibility;
pub mod warnings;

// Re-export main types
pub use cache::{ModuleCache, ModuleCacheEntry};
pub use coherence::{CoherenceChecker, CoherenceError, ImplEntry};
pub use dependency::{
    BackendState, CompilationTier, DependencyGraph, DependencyNode, IncrementalGraph, ModuleState,
    compute_content_hash,
};
pub use error::{
    CycleBreakKind, CycleBreakSuggestion, ModuleError, ModuleResult,
    generate_cycle_break_suggestions,
};
pub use exports::{
    ContextSourceKind, ExportKind, ExportTable, ExportedContext, ExportedItem,
    extract_contexts_from_module, extract_exports_from_module, resolve_glob_reexports,
    resolve_specific_reexport_kinds,
};
pub use imports::{ImportResolver, ResolvedImport};
pub use loader::{LazyModuleResolver, ModuleLoader, ModuleSource, SharedModuleResolver};
// Re-export cfg types for conditional compilation configuration
pub use parallel::{
    ParallelLoadConfig, ParallelLoadResult, ParallelLoadStats, ParallelLoader, SyncParallelLoader,
};
pub use path::{ModuleId, ModulePath, resolve_import};
pub use profile::{LanguageProfile, ModuleFeature, ModuleProfile, ProfileChecker};
pub use resolver::{NameResolver, ResolvedName, Scope};
pub use suggestions::{
    Suggestion, find_similar, find_similar_items, find_similar_modules, format_module_suggestions,
    format_suggestions, levenshtein_distance, similarity_ratio,
};
pub use verum_ast::cfg::{CfgEvaluator, CfgPredicate, TargetConfig};
pub use visibility::{Visibility, VisibilityChecker};
pub use warnings::{
    ModuleWarning, PreludeShadowingChecker, WarningCollector, WarningKind, WarningSeverity,
};

use verum_ast::{FileId, Item, Module as AstModule};

/// Lazily built structural index over a [`ModuleInfo`]'s top-level items.
///
/// Maps type names and mount leaf names to source-ordered item indices so
/// repeated lexical/re-export walks skip unrelated declarations and mounts
/// in O(1) instead of rescanning the entire AST on every lookup.
#[derive(Debug)]
pub struct ModuleItemIndex {
    items_ptr: usize,
    items_len: usize,
    type_items: std::collections::HashMap<Text, Vec<usize>>,
    named_mounts: std::collections::HashMap<Text, Vec<usize>>,
    glob_mounts: Vec<usize>,
}

impl ModuleItemIndex {
    fn build(items: &[Item]) -> Self {
        use verum_ast::{
            ItemKind,
            decl::MountTreeKind,
            ty::PathSegment,
        };
        let mut type_items: std::collections::HashMap<Text, Vec<usize>> =
            std::collections::HashMap::new();
        let mut named_mounts: std::collections::HashMap<Text, Vec<usize>> =
            std::collections::HashMap::new();
        let mut glob_mounts: Vec<usize> = Vec::new();
        let mut stack: Vec<(&verum_ast::decl::MountTree, Option<&verum_ast::Ident>)> = Vec::new();

        for (idx, item) in items.iter().enumerate() {
            match &item.kind {
                ItemKind::Type(decl) => {
                    let entry = type_items.entry(decl.name.name.clone()).or_default();
                    if entry.last() != Some(&idx) {
                        entry.push(idx);
                    }
                }
                ItemKind::Mount(mount) => {
                    let root_alias = match &mount.tree.kind {
                        MountTreeKind::Path(_) => mount.alias.as_ref(),
                        _ => {
                            if let Some(alias) = &mount.alias {
                                let entry = named_mounts.entry(alias.name.clone()).or_default();
                                if entry.last() != Some(&idx) {
                                    entry.push(idx);
                                }
                            }
                            None
                        }
                    };
                    stack.clear();
                    stack.push((&mount.tree, root_alias));
                    while let Some((tree, inherited_alias)) = stack.pop() {
                        if let Some(alias) = tree.alias.as_ref() {
                            let entry = named_mounts.entry(alias.name.clone()).or_default();
                            if entry.last() != Some(&idx) {
                                entry.push(idx);
                            }
                        }
                        match &tree.kind {
                            MountTreeKind::Path(path) => {
                                let bound = tree.alias.as_ref().or(inherited_alias).or_else(|| {
                                    match path.segments.last() {
                                        Some(PathSegment::Name(ident)) => Some(ident),
                                        _ => None,
                                    }
                                });
                                if let Some(ident) = bound {
                                    let entry = named_mounts.entry(ident.name.clone()).or_default();
                                    if entry.last() != Some(&idx) {
                                        entry.push(idx);
                                    }
                                }
                            }
                            MountTreeKind::Glob(_) => {
                                if glob_mounts.last() != Some(&idx) {
                                    glob_mounts.push(idx);
                                }
                            }
                            MountTreeKind::Nested { trees, .. } => {
                                for child in trees.iter().rev() {
                                    stack.push((child, None));
                                }
                            }
                            MountTreeKind::File { .. } => {}
                        }
                    }
                }
                _ => {}
            }
        }

        Self {
            items_ptr: items.as_ptr() as usize,
            items_len: items.len(),
            type_items,
            named_mounts,
            glob_mounts,
        }
    }

    #[inline]
    pub fn type_item_indices(&self, name: &str) -> &[usize] {
        self.type_items.get(name).map(Vec::as_slice).unwrap_or(&[])
    }

    #[inline]
    pub fn named_mount_indices(&self, name: &str) -> &[usize] {
        self.named_mounts.get(name).map(Vec::as_slice).unwrap_or(&[])
    }

    #[inline]
    pub fn glob_mount_indices(&self) -> &[usize] {
        self.glob_mounts.as_slice()
    }
}

#[derive(Default)]
struct CachedModuleItemIndex(std::sync::Arc<std::sync::OnceLock<ModuleItemIndex>>);

impl Clone for CachedModuleItemIndex {
    fn clone(&self) -> Self {
        Self(std::sync::Arc::clone(&self.0))
    }
}

impl PartialEq for CachedModuleItemIndex {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl std::fmt::Debug for CachedModuleItemIndex {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("CachedModuleItemIndex(..)")
    }
}

/// A loaded module with metadata.
///
/// This represents a fully parsed module ready for name resolution.
/// Includes profile information for language profile enforcement.
///
/// Represents a fully loaded, parsed module with its metadata, exports, imports,
/// child relationships, and language profile. This is the primary unit of
/// organization in the Verum module system.
#[derive(Debug, Clone, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ModuleInfo {
    /// Unique module identifier
    pub id: ModuleId,
    /// Module path (e.g., std.collections.List)
    pub path: ModulePath,
    /// The AST of this module
    pub ast: AstModule,
    /// Items exported by this module
    pub exports: ExportTable,
    /// Modules imported by this module
    pub imports: List<ResolvedImport>,
    /// Child modules (inline or file-based)
    pub children: List<ModuleId>,
    /// Parent module (None for root)
    pub parent: Maybe<ModuleId>,
    /// Source file information
    pub file_id: FileId,
    /// Full source code
    pub source: Text,
    /// Language profile for this module (Application/Systems/Research).
    /// Modules declare their profile with @profile(application|systems|research).
    /// Child modules inherit parent profile restrictions but can be more restrictive.
    /// Research is most permissive, Application is most restrictive (default).
    pub profile: ModuleProfile,
    /// MOD-MED-1 — header-validation warnings produced
    /// at parse time. Carries dangling forward-decls and
    /// inline-vs-filesystem overlaps. Drained by the pipeline at
    /// load time and emitted as diagnostics; never blocks module
    /// loading by itself.
    #[serde(skip)]
    pub header_warnings: Vec<crate::loader::ModuleHeaderWarning>,
    /// Lazily populated O(1) index of top-level type declarations and mounts.
    #[serde(skip)]
    item_index: CachedModuleItemIndex,
}

impl ModuleInfo {
    pub fn new(
        id: ModuleId,
        path: ModulePath,
        ast: AstModule,
        file_id: FileId,
        source: Text,
    ) -> Self {
        Self {
            id,
            path,
            ast,
            exports: ExportTable::new(),
            imports: List::new(),
            children: List::new(),
            parent: Maybe::None,
            file_id,
            source,
            profile: ModuleProfile::default(),
            header_warnings: Vec::new(),
            item_index: CachedModuleItemIndex::default(),
        }
    }

    /// Return the lazily constructed structural index for `self.ast.items`,
    /// or `None` if `self.ast.items` was mutated after indexing.
    #[inline]
    pub fn item_index(&self) -> Option<&ModuleItemIndex> {
        let index = self
            .item_index
            .0
            .get_or_init(|| ModuleItemIndex::build(&self.ast.items));
        (index.items_ptr == self.ast.items.as_ptr() as usize
            && index.items_len == self.ast.items.len())
        .then_some(index)
    }

    /// Create a new module with a specific profile.
    pub fn with_profile(mut self, profile: ModuleProfile) -> Self {
        self.profile = profile;
        self
    }

    /// Set the module's profile.
    pub fn set_profile(&mut self, profile: ModuleProfile) {
        self.profile = profile;
    }

    /// Get the module's language profile.
    pub fn language_profile(&self) -> LanguageProfile {
        self.profile.profile
    }

    /// Check if this module has a specific feature enabled.
    pub fn has_feature(&self, feature: ModuleFeature) -> bool {
        self.profile.has_feature(feature)
    }

    /// Check if unsafe code is allowed in this module.
    pub fn allows_unsafe(&self) -> bool {
        self.profile.has_feature(ModuleFeature::Unsafe)
    }

    /// Get all public items in this module
    pub fn public_items(&self) -> impl Iterator<Item = &Item> {
        self.ast.items.iter().filter(|item| {
            use verum_ast::decl::Visibility;
            // Check if item is public
            match &item.kind {
                verum_ast::ItemKind::Function(f) => f.visibility == Visibility::Public,
                verum_ast::ItemKind::Type(t) => t.visibility == Visibility::Public,
                verum_ast::ItemKind::Protocol(p) => p.visibility == Visibility::Public,
                verum_ast::ItemKind::Module(m) => m.visibility == Visibility::Public,
                verum_ast::ItemKind::Const(c) => c.visibility == Visibility::Public,
                verum_ast::ItemKind::Static(s) => s.visibility == Visibility::Public,
                _ => false,
            }
        })
    }

    /// Check if this is a root module (crate root)
    pub fn is_root(&self) -> bool {
        self.parent.is_none()
    }

    /// Get the module name
    pub fn name(&self) -> &str {
        self.path
            .segments()
            .last()
            .map(|s| s.as_str())
            .unwrap_or("")
    }
}

/// Declaration data owned by one immutable registry generation.
///
/// A snapshot shares this generation. Every write first obtains a unique copy,
/// so lazy imports cannot change another consumer's names or exports.
#[derive(Debug, Clone, Default)]
struct RegistryData {
    modules: Map<ModuleId, Shared<ModuleInfo>>,
    /// Exact declared owners; lookup aliases never rewrite declaration identity.
    path_to_id: Map<Text, ModuleId>,
    path_aliases: Map<Text, Text>,
    cog_name: Option<Text>,
    external_cogs: Set<Text>,
    generation: u64,
}

impl RegistryData {
    /// Missing and ambiguous are distinct: an alias must never conceal an
    /// ambiguous direct request by selecting an unrelated third declaration.
    fn resolve_path_id(&self, path: &str) -> Result<Option<ModuleId>, ()> {
        let qualified = path::qualified_module_key(path, self.cog_name.as_deref(), |first| {
            self.external_cogs.contains_borrowed(first)
        });
        let exact = self.path_to_id.get_borrowed(path).copied();
        if qualified.as_ref() == path {
            return Ok(exact);
        }
        let relative = self.path_to_id.get_borrowed(qualified.as_ref()).copied();
        match (exact, relative) {
            (Some(left), Some(right)) if left != right => Err(()),
            (Some(id), _) | (_, Some(id)) => Ok(Some(id)),
            _ => Ok(None),
        }
    }

    fn lookup_by_path(&self, path: &str) -> Maybe<Shared<ModuleInfo>> {
        self.resolve_path_id(path).ok().flatten()
            .and_then(|id| self.modules.get(&id).cloned())
    }

    fn lookup_by_path_aliased(&self, path: &str) -> Maybe<Shared<ModuleInfo>> {
        match self.resolve_path_id(path) {
            Ok(Some(id)) => self.modules.get(&id).cloned(),
            Ok(None) => self.path_aliases.get_borrowed(path)
                .and_then(|canonical| self.lookup_by_path(canonical.as_str())),
            Err(()) => Maybe::None,
        }
    }
}

/// Borrowed view over a local overlay and optional immutable parent layer.
/// Used by both [`ModuleRegistry`] lookups and [`observations`] validation so
/// overlay semantics have one authoritative implementation.
#[derive(Clone, Copy)]
pub(crate) struct LayeredData<'a> {
    pub(crate) local: &'a RegistryData,
    pub(crate) parent: Option<&'a RegistryData>,
}

impl<'a> LayeredData<'a> {
    #[inline]
    pub(crate) fn same_backing(self, other: Self) -> bool {
        let same_parent = match (self.parent, other.parent) {
            (None, None) => true,
            (Some(a), Some(b)) => std::ptr::eq(a, b),
            _ => false,
        };
        std::ptr::eq(self.local, other.local) && same_parent
    }

    #[inline]
    pub(crate) fn cog_name(self) -> Option<&'a str> {
        self.local
            .cog_name
            .as_deref()
            .or_else(|| self.parent.and_then(|p| p.cog_name.as_deref()))
    }

    #[inline]
    pub(crate) fn get_by_id_ref(self, id: ModuleId) -> Option<&'a Shared<ModuleInfo>> {
        self.local
            .modules
            .get(&id)
            .or_else(|| self.parent.and_then(|p| p.modules.get(&id)))
    }

    #[inline]
    pub(crate) fn lookup_by_id(self, id: ModuleId) -> Maybe<Shared<ModuleInfo>> {
        self.get_by_id_ref(id).cloned()
    }

    pub(crate) fn resolve_path_id(self, path: &str) -> Result<Option<ModuleId>, ()> {
        let Some(parent) = self.parent else {
            return self.local.resolve_path_id(path);
        };
        let cog = self.cog_name();
        let qualified = path::qualified_module_key(path, cog, |first| {
            self.local.external_cogs.contains_borrowed(first)
                || parent.external_cogs.contains_borrowed(first)
        });
        let lookup_id = |key: &str| {
            self.local
                .path_to_id
                .get_borrowed(key)
                .or_else(|| parent.path_to_id.get_borrowed(key))
                .copied()
        };
        let exact = lookup_id(path);
        if qualified.as_ref() == path {
            return Ok(exact);
        }
        let relative = lookup_id(qualified.as_ref());
        match (exact, relative) {
            (Some(left), Some(right)) if left != right => Err(()),
            (Some(id), _) | (_, Some(id)) => Ok(Some(id)),
            _ => Ok(None),
        }
    }

    pub(crate) fn lookup_by_path(self, path: &str) -> Maybe<Shared<ModuleInfo>> {
        self.resolve_path_id(path)
            .ok()
            .flatten()
            .and_then(|id| self.lookup_by_id(id))
    }

    pub(crate) fn lookup_by_path_aliased(self, path: &str) -> Maybe<Shared<ModuleInfo>> {
        match self.resolve_path_id(path) {
            Ok(Some(id)) => self.lookup_by_id(id),
            Ok(None) => self
                .local
                .path_aliases
                .get_borrowed(path)
                .or_else(|| self.parent.and_then(|p| p.path_aliases.get_borrowed(path)))
                .and_then(|canonical| self.lookup_by_path(canonical.as_str())),
            Err(()) => Maybe::None,
        }
    }

    pub(crate) fn module_count(self) -> usize {
        let mut count = self.local.modules.len();
        if let Some(parent) = self.parent {
            count += parent
                .modules
                .keys()
                .filter(|id| !self.local.modules.contains_key(id))
                .count();
        }
        count
    }

    pub(crate) fn is_empty(self) -> bool {
        self.local.modules.is_empty()
            && self.parent.is_none_or(|parent| parent.modules.is_empty())
    }

    pub(crate) fn iter_modules(self) -> impl Iterator<Item = (&'a ModuleId, &'a Shared<ModuleInfo>)> {
        let local = &self.local.modules;
        local.iter().chain(
            self.parent
                .into_iter()
                .flat_map(move |p| p.modules.iter().filter(move |(id, _)| !local.contains_key(id))),
        )
    }

    pub(crate) fn same_alias_table(self, other: Self) -> bool {
        if self.parent.is_none() && other.parent.is_none() {
            return self.local.path_aliases == other.local.path_aliases;
        }
        fn lookup<'x>(view: LayeredData<'x>, k: &Text) -> Option<&'x Text> {
            view.local
                .path_aliases
                .get(k)
                .or_else(|| view.parent.and_then(|p| p.path_aliases.get(k)))
        }
        let keys_self = self.local.path_aliases.keys().chain(
            self.parent
                .into_iter()
                .flat_map(|p| p.path_aliases.keys()),
        );
        for k in keys_self {
            if lookup(self, k) != lookup(other, k) {
                return false;
            }
        }
        let keys_other = other.local.path_aliases.keys().chain(
            other
                .parent
                .into_iter()
                .flat_map(|p| p.path_aliases.keys()),
        );
        for k in keys_other {
            if lookup(self, k) != lookup(other, k) {
                return false;
            }
        }
        true
    }
}

/// Central storage for loaded modules, with constant-time immutable snapshots.
///
/// Clones share declarations until a write; their monotone ID allocator remains
/// shared. Use [`Self::deep_clone`] for an independent allocator as well.
#[derive(Debug, Clone)]
pub struct ModuleRegistry {
    data: Shared<RegistryData>,
    /// Optional immutable base layer (e.g. frozen stdlib registry in LSP/Studio,
    /// T5584). User module writes land in `data` without triggering a COW copy
    /// of hundreds of stdlib modules on every keystroke.
    parent: Option<Shared<RegistryData>>,
    next_id: Shared<std::sync::atomic::AtomicU32>,
    observations: Option<std::sync::Arc<observations::Recorder>>,
    frozen: bool,
}

impl ModuleRegistry {
    /// A prepared analysis may issue further reads only against the same
    /// declarations and the same active dependency recorder.
    pub fn shares_read_context(&self, other: &Self) -> bool {
        let same_parent = match (&self.parent, &other.parent) {
            (None, None) => true,
            (Some(a), Some(b)) => std::ptr::eq(&**a, &**b),
            _ => false,
        };
        std::ptr::eq(&*self.data, &*other.data)
            && same_parent
            && match (&self.observations, &other.observations) {
                (None, None) => true,
                (Some(a), Some(b)) => std::sync::Arc::ptr_eq(a, b),
                _ => false,
            }
    }

    pub fn new() -> Self {
        Self {
            data: Shared::new(RegistryData::default()),
            parent: None,
            next_id: Shared::new(std::sync::atomic::AtomicU32::new(0)),
            observations: None,
            frozen: false,
        }
    }

    /// Create an empty mutable overlay backed by `parent` as an immutable base
    /// layer in O(1) without cloning `parent`'s modules or export tables (T5584).
    pub fn with_immutable_parent(parent: &Self) -> Self {
        if parent.parent.is_some() {
            // Keep overlay depth <= 1 by flattening nested overlays.
            let mut flat = parent.deep_clone();
            flat.flatten_parent_into_local();
            return Self::with_immutable_parent(&flat);
        }
        let max_id = parent
            .data
            .modules
            .keys()
            .map(|id| id.as_u32())
            .max()
            .unwrap_or(0);
        Self {
            data: Shared::new(RegistryData::default()),
            parent: Some(parent.data.clone()),
            next_id: Shared::new(std::sync::atomic::AtomicU32::new(max_id + 1)),
            observations: None,
            frozen: false,
        }
    }

    /// True when this registry overlays an immutable parent base layer.
    #[inline]
    pub fn has_immutable_parent(&self) -> bool {
        self.parent.is_some()
    }

    fn flatten_parent_into_local(&mut self) {
        let Some(parent) = self.parent.take() else {
            return;
        };
        let local_modules = self.data.modules.clone();
        let local_paths = self.data.path_to_id.clone();
        let local_aliases = self.data.path_aliases.clone();
        let local_cog = self.data.cog_name.clone();
        let local_ext = self.data.external_cogs.clone();
        let data = self.data_mut();
        *data = (*parent).clone();
        for (id, info) in local_modules {
            data.modules.insert(id, info);
        }
        for (path, id) in local_paths {
            data.path_to_id.insert(path, id);
        }
        for (alias, target) in local_aliases {
            data.path_aliases.insert(alias, target);
        }
        if local_cog.is_some() {
            data.cog_name = local_cog;
        }
        for ext in local_ext {
            data.external_cogs.insert(ext);
        }
        data.generation = data.generation.wrapping_add(1);
    }

    #[inline]
    pub(crate) fn layered(&self) -> LayeredData<'_> {
        LayeredData {
            local: &*self.data,
            parent: self.parent.as_deref(),
        }
    }

    fn lookup_module_by_id_raw(&self, id: ModuleId) -> Maybe<Shared<ModuleInfo>> {
        self.layered().lookup_by_id(id)
    }

    fn lookup_by_path_raw(&self, path: &str) -> Maybe<Shared<ModuleInfo>> {
        self.layered().lookup_by_path(path)
    }

    fn lookup_by_path_aliased_raw(&self, path: &str) -> Maybe<Shared<ModuleInfo>> {
        self.layered().lookup_by_path_aliased(path)
    }

    /// Mark this snapshot as immutable for batch read-only analysis (T5591).
    /// Any subsequent mutation via `data_mut` clears `frozen` and advances
    /// `data`'s pointer/generation so frozen dependency checks remain exact.
    pub fn freeze(&mut self) {
        self.frozen = true;
    }

    /// True when this registry snapshot is frozen for zero-overhead observation.
    #[inline]
    pub fn is_frozen(&self) -> bool {
        self.frozen
    }

    /// Returns an exact `(data_ptr, generation)` token identifying this
    /// immutable declaration snapshot. Changes on any mutation via `data_mut`.
    #[inline]
    pub fn generation(&self) -> (usize, u64) {
        (&*self.data as *const RegistryData as usize, self.data.generation)
    }

    /// True when read observations are currently being recorded.
    #[inline]
    pub fn has_observations(&self) -> bool {
        self.observations.is_some()
    }

    /// The only mutable access to a declaration generation. Invalidation belongs
    /// here so export resolution cannot bypass the same rule as lazy loading.
    fn data_mut(&mut self) -> &mut RegistryData {
        self.frozen = false;
        self.observe_mutation();
        if Shared::get_mut(&mut self.data).is_none() {
            self.data = Shared::new((*self.data).clone());
        }
        let data = Shared::get_mut(&mut self.data)
            .expect("detached registry generation is uniquely owned");
        data.generation = data.generation.wrapping_add(1);
        data
    }

    /// Register a path-alias: when callers do `get_by_path_aliased(alias)`
    /// the registry first probes the canonical path-to-id map, then
    /// rewrites via this alias map and probes again. The pipeline /
    /// loader installs the standard set of aliases (`std.foo` →
    /// `core.foo`, semantic shorthand like `core.memory` →
    /// `core.base.memory`, platform-specific `core.thread` resolution)
    /// once at startup so the type-resolver does not re-derive aliases
    /// per call.
    ///
    /// MOD-CRIT-1: this is the funnel point that closes the loader/
    /// resolver path-dedup incoherence — every alias decision lives in
    /// one map, owned by the registry, queried by every consumer
    /// (loader for resolution, type-resolver for import lookup, CLI
    /// audits for path normalisation).
    pub fn register_path_alias(&mut self, alias: impl Into<Text>, canonical: impl Into<Text>) {
        self.data_mut().path_aliases.insert(alias.into(), canonical.into());
    }

    /// Read-only access to the alias table. Useful for diagnostics
    /// (e.g. `verum audit --module-aliases`) and for downstream
    /// tooling that needs to render the alias chain.
    pub fn path_aliases(&self) -> &Map<Text, Text> {
        self.observe(|reads| reads.alias_table = true);
        &self.data.path_aliases
    }

    /// Set the primary cog for relative lookup. Declared owners stay exact,
    /// including metadata registered before this context was configured.
    pub fn set_cog_name(&mut self, cog_name: impl Into<String>) {
        self.data_mut().cog_name = Some(Text::from(cog_name.into()));
    }

    /// Current cog name, if set.
    pub fn cog_name(&self) -> Option<&str> {
        self.observe(|reads| reads.cog_name = true);
        self.data
            .cog_name
            .as_deref()
            .or_else(|| self.parent.as_deref().and_then(|p| p.cog_name.as_deref()))
    }

    /// Mark a dependency namespace as absolute, rather than cog-relative.
    pub fn register_external_cog(&mut self, name: impl Into<Text>) {
        self.data_mut().external_cogs.insert(name.into());
    }

    /// Allocate a new module ID
    pub fn allocate_id(&self) -> ModuleId {
        let id = self
            .next_id
            .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        ModuleId::new(id)
    }

    /// Reserve an externally assigned identity before allocating new modules.
    pub fn reserve_id(&self, id: ModuleId) {
        self.next_id.fetch_max(
            id.as_u32().checked_add(1).expect("module identity space exhausted"),
            std::sync::atomic::Ordering::SeqCst,
        );
    }

    /// Hand out the underlying Arc for the ModuleId allocator so other
    /// subsystems (ModuleLoader, Session, infer) can share the same
    /// monotonic counter. Without this, each subsystem's own
    /// `allocate_id()` / `allocate_module_id()` runs on a *separate*
    /// counter, and two modules can end up with the same numeric ID
    /// — which is the root of a whole class of "phantom duplicate"
    /// bugs the registry has no chance of detecting.
    pub fn id_allocator(&self) -> Shared<std::sync::atomic::AtomicU32> {
        self.next_id.clone()
    }

    /// Register a module.
    ///
    /// Dedupes only the exact declared owner. Loaders resolve request aliases
    /// before constructing ModuleInfo, so local and external declarations
    /// cannot coalesce merely because stripping a prefix gives the same text.
    /// Existing populated entries retain their ID and exports; empty forward
    /// declarations can be completed without changing that identity.
    pub fn register(&mut self, module: ModuleInfo) -> ModuleId {
        self.reserve_id(module.id);
        let path_key = Text::from(module.path.to_string());
        let existing_id = self
            .data
            .path_to_id
            .get(&path_key)
            .or_else(|| self.parent.as_deref().and_then(|p| p.path_to_id.get(&path_key)))
            .copied();
        if let Some(existing_id) = existing_id {
            let placeholder = self.lookup_module_by_id_raw(existing_id).is_some_and(|existing| {
                existing.exports.all_exports().count() == 0 && existing.imports.is_empty()
            });
            if placeholder {
                let mut completed = module;
                completed.id = existing_id;
                let data = self.data_mut();
                data.modules.insert(existing_id, Shared::new(completed));
                data.path_to_id.insert(path_key, existing_id);
            } else {
                // Preserve first-registration-wins and the observation of an
                // attempted write without copying an unchanged generation.
                self.observe_mutation();
            }
            return existing_id;
        }
        let id = module.id;
        let data = self.data_mut();
        data.modules.insert(id, Shared::new(module));
        data.path_to_id.insert(path_key, id);
        id
    }

    /// Get a module by ID
    pub fn get(&self, id: ModuleId) -> Maybe<Shared<ModuleInfo>> {
        self.observe(|reads| { reads.ids.insert(id); });
        self.lookup_module_by_id_raw(id)
    }

    /// Resolve an exact or cog-relative request without changing ownership.
    /// A relative spelling with two distinct candidates is unavailable; callers
    /// must qualify it. Namespace and shorthand aliases are explicit policy.
    pub fn get_by_path(&self, path: &str) -> Maybe<Shared<ModuleInfo>> {
        self.observe(|reads| { reads.paths.insert(path.into()); });
        self.lookup_by_path_raw(path)
    }

    /// Alias-aware variant of [`Self::get_by_path`]. Probes the direct
    /// canonical path first; on miss, consults the registered
    /// path_aliases map and probes the canonical translation.
    ///
    /// MOD-CRIT-1: the type-resolver's `get_module_with_path_aliases`
    /// (infer.rs) used to host a hardcoded alias table, creating two
    /// independent canonical-path maps (loader's `module_path_to_id`
    /// + resolver's hardcoded aliases). With this method, both
    /// subsystems route through one alias map — installed by the
    /// pipeline at startup, queried by every consumer.
    pub fn get_by_path_aliased(&self, path: &str) -> Maybe<Shared<ModuleInfo>> {
        self.observe(|reads| { reads.aliases.insert(path.into()); });
        self.lookup_by_path_aliased_raw(path)
    }

    /// Lexical enclosure exists only for a body declared inside the same file.
    /// A file module can have the same path prefix without sharing that scope.
    pub fn inline_parent(&self, module: &ModuleInfo) -> Maybe<Shared<ModuleInfo>> {
        let parent = self.get_by_path(&module.path.parent()?.to_string())?;
        if parent.file_id != module.file_id {
            return None;
        }
        let is_inline = parent.ast.items.iter().any(|item| {
            item.span == module.ast.span
                && matches!(
                    &item.kind, verum_ast::ItemKind::Module(decl)
                        if decl.items.is_some() && decl.name.as_str() == module.name()
                )
        });
        is_inline.then_some(parent)
    }

    /// Iterate only the local mutable overlay modules (skipping the immutable
    /// parent base layer when present, T5584).
    pub fn all_local_modules(&self) -> impl Iterator<Item = (&ModuleId, &Shared<ModuleInfo>)> {
        self.observe(|reads| reads.all = true);
        self.data.modules.iter()
    }

    /// Get all modules (local overlay plus non-shadowed immutable parent entries).
    pub fn all_modules(&self) -> impl Iterator<Item = (&ModuleId, &Shared<ModuleInfo>)> {
        self.observe(|reads| reads.all = true);
        let local = &self.data.modules;
        local.iter().chain(
            self.parent
                .iter()
                .flat_map(move |parent| parent.modules.iter().filter(move |(id, _)| !local.contains_key(id))),
        )
    }

    /// Update a module's exports by adding items from another export table.
    ///
    /// This is used for glob re-exports (`public import path.*`).
    /// The source exports are copied to the target module's export table.
    ///
    /// Returns the number of new names. The glob resolver tracks changes
    /// to existing bindings separately when computing its fixed point.
    pub fn add_exports_to_module(
        &mut self,
        target_id: ModuleId,
        source_exports: &exports::ExportTable,
    ) -> usize {
        let mut changes = exports::ExportChanges::default();
        self.merge_exports_to_module(target_id, source_exports.items(), &mut changes);
        changes.added
    }

    fn merge_exports_to_module<'a>(
        &mut self,
        target_id: ModuleId,
        items: impl Iterator<Item = &'a exports::ExportedItem>,
        changes: &mut exports::ExportChanges,
    ) {
        // Never take a second handle to a local target. It may already
        // be uniquely owned and writable without copying its AST.
        let inherited = if self.data.modules.contains_key(&target_id) {
            None
        } else {
            let Some(module) = self.lookup_module_by_id_raw(target_id) else {
                self.observe_mutation();
                return;
            };
            Some(module)
        };

        // Even a duplicate is an attempted write. Invalidate the receipt
        // and promote inherited targets, sharing the unchanged payload.
        let data = self.data_mut();
        if let Some(module) = inherited {
            data.path_to_id
                .insert(Text::from(module.path.to_string()), target_id);
            data.modules.insert(target_id, module);
        }
        let slot = data
            .modules
            .get_mut(&target_id)
            .expect("local or promoted module");
        exports::ExportTable::merge_into(items, slot, changes);
    }

    /// Check if a module exists
    pub fn contains(&self, id: ModuleId) -> bool {
        self.get(id).is_some()
    }

    /// Clear all modules
    pub fn clear(&mut self) {
        self.parent = None;
        let data = self.data_mut();
        data.modules.clear();
        data.path_to_id.clear();
    }

    /// Drop every module whose canonical path is NOT in `keep`.
    ///
    /// Returns `(kept, dropped)` counts. The `path_to_id` map is
    /// rewritten to mirror the surviving module set so subsequent
    /// `get_by_path` lookups are still consistent. Path aliases are
    /// preserved verbatim — they are textual rewrites that resolve
    /// to canonical paths, and a stale alias to a dropped module
    /// simply yields `None` on the next probe (which is the desired
    /// "not loaded" behaviour for the on-demand loader).
    ///
    /// This is the keystone of the on-demand stdlib loader: after the
    /// usual full / cached load populates the registry, the pipeline
    /// computes the user's reachable set and calls this method to
    /// narrow the visible module surface for downstream type-check
    /// passes (which see fewer exports → fewer name candidates →
    /// faster resolution).
    pub fn retain_paths(&mut self, keep: &std::collections::HashSet<String>) -> (usize, usize) {
        self.flatten_parent_into_local();
        let data = self.data_mut();
        let pre_len = data.modules.len();
        let surviving_ids: Set<ModuleId> = data.path_to_id.iter()
            .filter_map(|(path, id)| keep.contains(path.as_str()).then_some(*id))
            .collect();
        data.modules.retain(|id, _| surviving_ids.contains(id));
        data.path_to_id.retain(|path, _| keep.contains(path.as_str()));
        let post_len = data.modules.len();
        (post_len, pre_len.saturating_sub(post_len))
    }

    /// Get the number of registered modules
    pub fn len(&self) -> usize {
        self.observe(|reads| reads.length = true);
        let mut count = self.data.modules.len();
        if let Some(parent) = &self.parent {
            count += parent
                .modules
                .keys()
                .filter(|id| !self.data.modules.contains_key(id))
                .count();
        }
        count
    }

    /// Check if the registry is empty
    pub fn is_empty(&self) -> bool {
        self.observe(|reads| reads.empty = true);
        self.data.modules.is_empty()
            && self
                .parent
                .as_deref()
                .is_none_or(|parent| parent.modules.is_empty())
    }
}

impl Default for ModuleRegistry {
    fn default() -> Self {
        Self::new()
    }
}

/// A reference-counted, interior-mutable handle to a [`ModuleRegistry`].
///
/// This is the canonical shape for sharing a registry across the compiler's
/// concurrently-compiled module set. Most components — `verum_types`,
/// `verum_compiler`, `verum_lsp` — store one of these and call [`Self::read`]
/// / [`Self::write`] to access the inner registry.
///
/// The newtype encapsulates the locking choice (currently
/// `Shared<parking_lot::RwLock<ModuleRegistry>>`); future refactors can switch
/// to a different concurrent map (e.g. `DashMap`) without touching call sites.
///
/// # Why this exists
///
/// Earlier code spelled out the wrapping inline at every construction site:
///
/// ```ignore
/// let reg = Shared::new(parking_lot::RwLock::new(ModuleRegistry::new()));
/// ```
///
/// That repetition is both verbose and a foot-gun: tests and dev tools
/// frequently constructed `Shared::new(ModuleRegistry::new())` (no `RwLock`)
/// and silently passed a `Shared<ModuleRegistry>` into APIs expecting a
/// `Shared<RwLock<ModuleRegistry>>` — producing 30+ `mismatched types` build
/// failures when the API tightened. This newtype makes such drift impossible
/// at the type level: the inner shape is private.
#[derive(Clone)]
pub struct SharedModuleRegistry {
    inner: Shared<parking_lot::RwLock<ModuleRegistry>>,
}

impl SharedModuleRegistry {
    /// Create a new shared registry containing an empty [`ModuleRegistry`].
    pub fn empty() -> Self {
        Self {
            inner: Shared::new(parking_lot::RwLock::new(ModuleRegistry::new())),
        }
    }

    /// Wrap an existing [`ModuleRegistry`] into a shared handle.
    pub fn from_registry(registry: ModuleRegistry) -> Self {
        Self {
            inner: Shared::new(parking_lot::RwLock::new(registry)),
        }
    }

    /// Construct from an already-wrapped registry. Accepts any
    /// `Shared<RwLock<ModuleRegistry>>`-compatible handle.
    ///
    /// Useful at module boundaries where another component has already done
    /// the wrapping. Avoids double-locking.
    pub fn from_raw(inner: Shared<parking_lot::RwLock<ModuleRegistry>>) -> Self {
        Self { inner }
    }

    /// Acquire a read guard. Multiple read guards may exist concurrently;
    /// they exclude write guards.
    pub fn read(&self) -> parking_lot::RwLockReadGuard<'_, ModuleRegistry> {
        self.inner.read()
    }

    /// Acquire a write guard. Excludes all other guards.
    pub fn write(&self) -> parking_lot::RwLockWriteGuard<'_, ModuleRegistry> {
        self.inner.write()
    }

    /// Borrow the inner `Shared<RwLock<ModuleRegistry>>` for legacy APIs that
    /// still take it directly. Prefer [`Self::read`] / [`Self::write`].
    pub fn as_inner(&self) -> &Shared<parking_lot::RwLock<ModuleRegistry>> {
        &self.inner
    }

    /// Return the inner handle, consuming this wrapper. Symmetric with
    /// [`Self::from_raw`].
    pub fn into_inner(self) -> Shared<parking_lot::RwLock<ModuleRegistry>> {
        self.inner
    }

    /// Strong reference count for the inner handle. For diagnostic and test
    /// use only.
    pub fn strong_count(&self) -> usize {
        Shared::strong_count(&self.inner)
    }
}

impl Default for SharedModuleRegistry {
    fn default() -> Self {
        Self::empty()
    }
}

impl std::fmt::Debug for SharedModuleRegistry {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("SharedModuleRegistry")
            .field("strong_count", &self.strong_count())
            .finish_non_exhaustive()
    }
}

/// Convenience: any `ModuleRegistry` can be `.into()`-converted into a shared
/// handle. Equivalent to [`SharedModuleRegistry::from_registry`].
impl From<ModuleRegistry> for SharedModuleRegistry {
    fn from(registry: ModuleRegistry) -> Self {
        Self::from_registry(registry)
    }
}

impl ModuleRegistry {
    /// Snapshot the declarations with an independent ID allocator.
    ///
    /// The allocator starts after the maximum registered ID, preserving the
    /// independent-analysis contract. Declaration indexes remain shared until
    /// either registry is mutated; allocation alone never changes a declaration.
    pub fn deep_clone(&self) -> Self {
        let local_max = self.data.modules.keys().map(|id| id.as_u32()).max().unwrap_or(0);
        let parent_max = self
            .parent
            .as_deref()
            .and_then(|p| p.modules.keys().map(|id| id.as_u32()).max())
            .unwrap_or(0);
        let max_id = local_max.max(parent_max);
        Self {
            data: self.data.clone(),
            parent: self.parent.clone(),
            next_id: Shared::new(std::sync::atomic::AtomicU32::new(max_id + 1)),
            observations: self.observations.clone(),
            frozen: false,
        }
    }

    /// Create a registry pre-populated with another registry's contents.
    ///
    /// This is an alias for `deep_clone` that makes the intent clearer.
    pub fn with_base(base: &Self) -> Self {
        base.deep_clone()
    }
}
