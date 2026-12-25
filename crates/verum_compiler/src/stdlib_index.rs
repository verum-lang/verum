//! Lightweight module-path index over the embedded stdlib.
//!
//! Bridges `embedded_stdlib::StdlibArchive` (file-relative-path keyed)
//! to the compiler's module-path namespace (`core.shell.exec` etc.).
//! Provides O(1) lookups in both directions and a single sorted listing
//! for deterministic enumeration.
//!
//! # Why a separate index
//!
//! The archive stores raw `.vr` source bytes keyed by relative file path
//! (e.g. `"shell/exec.vr"`). Almost every consumer in the compiler thinks
//! in module-path terms (`"core.shell.exec"`). Doing the conversion
//! ad-hoc at every call-site spreads the convention across many files
//! and makes future changes (e.g. a different file→module mapping for
//! generated VBC modules) costly.
//!
//! The index is the single place that owns the convention:
//!
//!  `core/shell/exec.vr` → `core.shell.exec`
//!  `core/shell/mod.vr` → `core.shell`
//!  `core/database/sqlite/native/l7_api/database.vr`
//!  → `core.database.sqlite.native.l7_api.database`
//!
//! # Performance contract
//!
//! - `module_to_file()` / `file_to_module()`: O(1) HashMap lookup
//! - `all_modules()`: returns a borrow of a pre-sorted list
//! - First call indexes the embedded paths without loading source text.
//! - Both maps borrow file names directly from the static directory.
//!
//! # Threading
//!
//! The index lives in a `OnceLock`; the first reader builds it, all
//! subsequent readers see the populated value. No mutation after build.

use std::sync::OnceLock;

use verum_common::{List, Map, Text};

use crate::embedded_stdlib::StdlibArchive;

/// NUL-terminated UTF-8 paths emitted alongside the source archive entries.
/// Keep the feature gate in lockstep with the source archive: a VBC-only
/// host must enumerate the actual bytecode modules, not the build tree.
#[cfg(feature = "embed-stdlib-source")]
static SOURCE_PATHS: &str = include_str!(concat!(env!("OUT_DIR"), "/stdlib_source_paths.nul"));

/// Singleton module-path index over the embedded stdlib archive.
static MODULE_INDEX: OnceLock<Option<StdlibModuleIndex>> = OnceLock::new();

/// Two-way map between module paths and their backing stdlib file paths.
pub struct StdlibModuleIndex {
    /// `core.shell.exec` → `shell/exec.vr`
    by_module: Map<Text, &'static str>,
    /// `shell/exec.vr` → index of `core.shell.exec` in `sorted_modules`.
    by_file: Map<&'static str, usize>,
    /// All module paths, sorted lexicographically. Lets enumeration be
    /// deterministic without re-sorting the HashMap on each access.
    sorted_modules: List<String>,
}

impl StdlibModuleIndex {
    #[cfg(feature = "embed-stdlib-source")]
    fn from_source_paths(paths: &'static str) -> Self {
        let mut entries: List<_> = paths
            .split_terminator('\0')
            .map(|path| (file_path_to_module_path(path), path))
            .collect();
        // The archive is keyed by normalized file path. Collapse duplicate
        // keys only, preserving distinct files mapping to the same module.
        entries.sort_unstable();
        entries.dedup();
        let mut by_module = Map::with_capacity(entries.len());
        let mut by_file = Map::with_capacity(entries.len());
        let mut sorted_modules = List::with_capacity(entries.len());

        for (module_path, file_path) in entries {
            // For an alias pair the sorted file keys put X.vr ahead of
            // X/mod.vr, the same precedence as SdkLookup::read_module_source.
            by_module
                .entry(Text::from(module_path.as_str()))
                .or_insert(file_path);
            by_file.insert(file_path, sorted_modules.len());
            sorted_modules.push(module_path);
        }

        Self {
            by_module,
            by_file,
            sorted_modules,
        }
    }

    /// #102 — Build the index from the precompiled VBC archive's
    /// module index instead of the source archive.  Each
    /// `archive.index[i].name` is already the canonical dotted
    /// module path (`core.text`, `core.io.fs`).  No file-path side
    /// of the bidirectional map is populated — `module_to_file` and
    /// `file_to_module` return `None` after this build path.
    /// Source-walking dev tools (classifier / audit) MUST consume
    /// source via `SdkLookup` rather than this index.
    fn build_from_vbc(archive: &verum_vbc::archive::VbcArchive) -> Self {
        let n = archive.index.len();
        let mut sorted_modules = List::with_capacity(n);
        for entry in &archive.index {
            sorted_modules.push(entry.name.clone());
        }
        sorted_modules.sort();
        sorted_modules.dedup();
        Self {
            by_module: Map::new(),
            by_file: Map::new(),
            sorted_modules,
        }
    }

    /// Look up the source file path for a module path.
    /// Returns `None` if the module is not in the embedded stdlib (e.g. a
    /// user-defined cog module or a forward-declared module without a
    /// source file).
    pub fn module_to_file(&self, module_path: &str) -> Option<&str> {
        self.by_module.get_borrowed(module_path).copied()
    }

    /// Reverse lookup: `shell/exec.vr` → `core.shell.exec`.
    pub fn file_to_module(&self, file_path: &str) -> Option<&str> {
        self.by_file
            .get_borrowed(file_path)
            .map(|&index| self.sorted_modules[index].as_str())
    }

    /// All module paths in the embedded stdlib, sorted lexicographically.
    /// The slice borrow is valid for the lifetime of the index (process-
    /// long via the `OnceLock`).
    pub fn all_modules(&self) -> &[String] {
        self.sorted_modules.as_slice()
    }

    /// Count of modules in the index. Diagnostics only.
    pub fn len(&self) -> usize {
        self.sorted_modules.len()
    }

    /// Whether the index contains any modules.
    pub fn is_empty(&self) -> bool {
        self.sorted_modules.is_empty()
    }

    /// Look up the source bytes for a module path. Combines the index
    /// lookup and the archive read in one call — the most common shape
    /// for downstream consumers (parsers, reachability walks).
    pub fn module_source<'a>(
        &self,
        archive: &'a StdlibArchive,
        module_path: &str,
    ) -> Option<&'a str> {
        let file = self.module_to_file(module_path)?;
        archive.get_file(file)
    }
}

/// Convert a stdlib file-relative path to its canonical module path.
///
/// Examples:
///
/// ```text
/// "base/maybe.vr" → "core.base.maybe"
/// "shell/exec.vr" → "core.shell.exec"
/// "shell/mod.vr" → "core.shell"
/// "database/sqlite/native/l7_api/database.vr"
///  → "core.database.sqlite.native.l7_api.database"
/// ```
///
/// This function is the single source of truth for the file→module
/// mapping. The same convention is implemented inline in
/// `pipeline.rs::load_stdlib_modules` (lines 3805-3829); both must stay
/// in sync. Future cleanup can replace the inline version with a call
/// here once the index is fully wired through.
pub fn file_path_to_module_path(relative_file: &str) -> String {
    // Strip any platform-specific separator just in case (the archive
    // normalises to forward slashes at build time, but defensive code is
    // cheap).
    let normalised = relative_file.replace('\\', "/");

    // "core" is the implicit root namespace for every embedded file.
    let mut parts: Vec<&str> = vec!["core"];
    for component in normalised.split('/') {
        if component.is_empty() {
            continue;
        }
        let trimmed = component.strip_suffix(".vr").unwrap_or(component);
        parts.push(trimmed);
    }

    let joined = parts.join(".");

    // `mod.vr` represents its parent directory: collapse the trailing
    // `.mod` segment.
    joined
        .strip_suffix(".mod")
        .map(str::to_string)
        .unwrap_or(joined)
}

/// Get the global module index. Builds on first call; later calls are
/// HashMap reads.  Returns `None` only when neither the legacy source
/// archive nor the embedded VBC archive is available (true minimal
/// builds without a stdlib).
///
/// #102 — preference order:
///  1. The filtered path directory provides one entry per `.vr`
///     file without opening the source archive, matching the
///     reachability walker's expectation (`core.shell.exec`,
///     `core.shell.builtins`, …).  Used while the embedded source
///     archive remains in the binary.
///  2. `embedded_stdlib_vbc::get_runtime_archive()` — bootstrap /
///     `embedded_stdlib`-removed fallback.  Granularity is per-VBC-
///     module (which may bundle several `.vr` files under one entry
///     when source files share a `module X;` declaration), so glob
///     expansion downstream may surface as `core.shell` rather than
///     individual leaves like `core.shell.exec`.  Acceptable because
///     the codegen-side archive_ctx_loader uses the same VBC module
///     boundaries.
pub fn get_module_index() -> Option<&'static StdlibModuleIndex> {
    MODULE_INDEX
        .get_or_init(|| {
            #[cfg(feature = "embed-stdlib-source")]
            if !SOURCE_PATHS.is_empty() {
                return Some(StdlibModuleIndex::from_source_paths(SOURCE_PATHS));
            }
            crate::embedded_stdlib_vbc::get_runtime_archive().map(StdlibModuleIndex::build_from_vbc)
        })
        .as_ref()
}

#[cfg(test)]
#[path = "../tests/unit/stdlib_source_index.rs"]
mod directory_tests;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn file_to_module_handles_mod_files() {
        assert_eq!(file_path_to_module_path("shell/mod.vr"), "core.shell");
        assert_eq!(file_path_to_module_path("base/maybe.vr"), "core.base.maybe");
        assert_eq!(file_path_to_module_path("mod.vr"), "core");
    }

    #[test]
    fn file_to_module_handles_deep_nesting() {
        assert_eq!(
            file_path_to_module_path("database/sqlite/native/l7_api/database.vr"),
            "core.database.sqlite.native.l7_api.database"
        );
    }

    #[test]
    fn file_to_module_normalises_backslashes() {
        // Defensive — archive uses forward slashes, but be safe.
        assert_eq!(
            file_path_to_module_path("shell\\exec.vr"),
            "core.shell.exec"
        );
    }

    #[test]
    fn index_round_trip_when_archive_present() {
        // Skip if no embedded stdlib (minimal build).
        let Some(index) = get_module_index() else {
            return;
        };
        // Round-trip a known stdlib module.
        if let Some(file) = index.module_to_file("core.shell") {
            assert_eq!(index.file_to_module(file), Some("core.shell"));
        }
    }
}
