//! Module path handling and resolution.
//!
//! This module defines the structure and manipulation of module paths in Verum.
//! Module paths follow a hierarchical structure (e.g., `std.collections.List`).
//!
//! Module paths follow hierarchical structure (e.g., `std.collections.List`).
//! Absolute paths start from crate root (`crate.*`), relative paths use
//! `self`, `super`, or direct names. Segments are dot-separated identifiers.

use serde::{Deserialize, Serialize};
use verum_common::{List, Maybe, Text};

/// Unique identifier for a module.
///
/// Module IDs are allocated sequentially and remain stable throughout
/// a compilation session.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub struct ModuleId(u32);

impl ModuleId {
    pub fn new(id: u32) -> Self {
        Self(id)
    }

    pub fn as_u32(self) -> u32 {
        self.0
    }

    /// Get the inner u32 value (for internal use)
    pub fn get(&self) -> u32 {
        self.0
    }

    /// The root module ID (cog root)
    pub const ROOT: ModuleId = ModuleId(0);
}

impl std::fmt::Display for ModuleId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "ModuleId({})", self.0)
    }
}

/// A module path representing the hierarchical location of a module.
///
/// Examples:
/// - `std` → ["std"]
/// - `std.collections` → ["std", "collections"]
/// - `cog.parser.ast` → ["cog", "parser", "ast"]
///
/// # Specification
///
/// Module paths follow these rules:
/// - Absolute paths start from cog root (`cog.*`) or external cog
/// - Relative paths use `self`, `super`, or direct names
/// - Path segments are identifiers
///
/// Absolute paths start from cog root (`cog.*`) or external cog.
/// Relative paths use `self`, `super`, or direct names.
/// Path segments are identifiers separated by dots.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ModulePath {
    segments: List<Text>,
}

impl ModulePath {
    /// Create a new module path from segments.
    pub fn new(segments: List<Text>) -> Self {
        Self { segments }
    }

    /// Create a module path from a string (dot-separated).
    ///
    /// Example: `ModulePath::from_str("std.collections.List")`
    pub fn from_str(path: &str) -> Self {
        let segments = path.split('.').map(Text::from).collect::<List<_>>();
        Self {
            segments: List::from_iter(segments),
        }
    }

    /// Canonical source identity used by project compilation and editor analysis.
    /// The caller selects the source root; `mod.vr` names its directory,
    /// while `main.vr` and `lib.vr` remain ordinary project modules.
    pub fn for_source_file(root: &std::path::Path, prefix: &str, file: &std::path::Path) -> Self {
        let relative = file
            .parent()
            .and_then(|parent| parent.strip_prefix(root).ok())
            .unwrap_or(std::path::Path::new(""));
        let mut parts = List::new();
        if !prefix.is_empty() {
            parts.push(Text::from(prefix));
        }
        for component in relative.components() {
            if let std::path::Component::Normal(segment) = component {
                if let Some(segment) = segment.to_str() {
                    parts.push(segment.into());
                }
            }
        }
        let stem = file
            .file_stem()
            .and_then(|stem| stem.to_str())
            .unwrap_or("unknown");
        if stem != "mod" {
            parts.push(stem.into());
        }
        Self::new(parts)
    }

    /// Create a root path (cog root).
    pub fn root() -> Self {
        Self {
            segments: List::new(),
        }
    }

    /// Create a single-segment path.
    pub fn single(name: impl Into<Text>) -> Self {
        Self {
            segments: vec![name.into()].into(),
        }
    }

    /// Get the segments of this path.
    pub fn segments(&self) -> &List<Text> {
        &self.segments
    }

    /// Consume the path and return its segments as a `Vec<Text>`.
    /// Used by relative-import resolvers that need to manipulate the
    /// segment list (e.g., strip a trailing leaf-name).
    pub fn into_segments(self) -> Vec<Text> {
        self.segments.into_iter().collect()
    }

    /// Get the last segment (the name).
    pub fn name(&self) -> Maybe<&Text> {
        match self.segments.last() {
            Some(v) => Maybe::Some(v),
            None => Maybe::None,
        }
    }

    /// Get the parent path (all but the last segment).
    pub fn parent(&self) -> Option<ModulePath> {
        if self.segments.len() <= 1 {
            None
        } else {
            let mut parent_segments = self.segments.clone();
            parent_segments.pop();
            Some(ModulePath::new(parent_segments))
        }
    }

    /// Append a segment to this path.
    pub fn push(&mut self, segment: impl Into<Text>) {
        self.segments.push(segment.into());
    }

    /// Create a new path by appending a segment.
    pub fn join(&self, segment: impl Into<Text>) -> ModulePath {
        let mut new_path = self.clone();
        new_path.push(segment);
        new_path
    }

    /// Check if this is a root path.
    pub fn is_root(&self) -> bool {
        self.segments.is_empty()
    }

    /// Check if this is an absolute path (starts with `crate` or external crate name).
    pub fn is_absolute(&self) -> bool {
        self.segments
            .first()
            .map(|s| s.as_str() == "cog" || !s.as_str().starts_with("self"))
            .unwrap_or(false)
    }

    /// Check if this is a relative path (starts with `self` or `super`).
    pub fn is_relative(&self) -> bool {
        self.segments
            .first()
            .map(|s| s.as_str() == "self" || s.as_str() == "super")
            .unwrap_or(false)
    }

    /// Resolve a relative path from a base path.
    ///
    /// # Example
    /// ```
    /// use verum_modules::ModulePath;
    ///
    /// let base = ModulePath::from_str("cog.parser.ast");
    /// let relative = ModulePath::from_str("super.lexer");
    /// let resolved = base.resolve(&relative).unwrap();
    /// assert_eq!(resolved.to_string(), "cog.parser.lexer");
    /// ```
    pub fn resolve(&self, relative: &ModulePath) -> Option<ModulePath> {
        if !relative.is_relative() {
            return Some(relative.clone());
        }

        let mut result = self.clone();

        for segment in relative.segments.iter() {
            match segment.as_str() {
                "self" => {
                    // Stay in current module
                }
                "super" => {
                    // Go to parent module
                    if result.segments.is_empty() {
                        return None; // Can't go above root
                    }
                    result.segments.pop();
                }
                name => {
                    // Append child module
                    result.segments.push(Text::from(name));
                }
            }
        }

        Some(result)
    }

    /// Resolve an import path string relative to a current module path.
    ///
    /// This is the centralized import resolution logic. It handles:
    /// - `self.foo` -> sibling module (parent.foo) or child module for mod.vr
    /// - `super.foo` -> parent's sibling module
    /// - Absolute paths -> returned as-is
    ///
    /// # Arguments
    /// * `import_path` - The import path string (e.g., "self.foo", "super.bar", "std.io")
    /// * `current` - The current module's path
    ///
    /// # Returns
    /// * `Ok(ModulePath)` - The resolved absolute module path
    /// * `Err(ModuleError)` - If the path cannot be resolved (e.g., super from root)
    ///
    /// # Example
    /// ```
    /// use verum_modules::ModulePath;
    ///
    /// let current = ModulePath::from_str("handlers.search");
    /// let resolved = ModulePath::resolve_import("self.utils", &current).unwrap();
    /// assert_eq!(resolved.to_string(), "handlers.utils");
    ///
    /// // `super` names a SIBLING — it resolves through the parent, so from
    /// // `handlers.search` it yields `handlers.contexts`, not `contexts`.
    /// // This matches how the stdlib uses it: `core/sys/darwin/time.vr` says
    /// // `mount super.libsystem.{…}` and `libsystem.vr` sits beside it in
    /// // `core/sys/darwin/`.
    /// let resolved = ModulePath::resolve_import("super.contexts", &current).unwrap();
    /// assert_eq!(resolved.to_string(), "handlers.contexts");
    /// ```
    pub fn resolve_import(
        import_path: &str,
        current: &ModulePath,
    ) -> Result<ModulePath, crate::error::ModuleError> {
        use crate::error::ModuleError;

        if import_path.starts_with("self.") {
            // self.foo.bar means:
            // - For regular modules (handlers.search): handlers.foo.bar (sibling)
            // - For mod.vr modules (contexts): contexts.foo.bar (child)
            //

            // The key insight: mod.vr files represent the "parent" directory, so
            // their children are direct children. Regular files are at the same
            // level as their siblings.
            //

            // We detect mod.vr modules by checking if the current module has a parent.
            // If it does, use parent.rest (sibling). If not, use current.rest (child).
            let rest = import_path.strip_prefix("self.").unwrap_or("");
            if current.is_root() {
                Ok(ModulePath::from_str(rest))
            } else if let Some(parent) = current.parent() {
                // Regular module like handlers.search: self.foo -> handlers.foo
                let mut result = parent;
                for segment in rest.split('.') {
                    if !segment.is_empty() {
                        result.push(segment);
                    }
                }
                Ok(result)
            } else {
                // Top-level mod.vr module like contexts: self.database -> contexts.database
                let mut result = current.clone();
                for segment in rest.split('.') {
                    if !segment.is_empty() {
                        result.push(segment);
                    }
                }
                Ok(result)
            }
        } else if import_path.starts_with("super.") || import_path == "super" {
            // **`super` semantics — fundamental fix (#187 follow-up).**
            //
            // `super.X` means "X resolved relative to the parent module
            // of the current one". Previously the resolver popped TWO
            // segments off `current` (parent.parent()) — this assumed
            // every module's path's leaf was a regular `.vr` file
            // skippable by `parent()`, and broke for nested directories
            // where the user expected one-level-up navigation.
            //
            // Correct semantics:
            //   * From regular file `core.verify.kernel_v0.soundness`,
            //     `super.X` resolves to `core.verify.kernel_v0.X`
            //     (sibling within the same directory).
            //   * From `mod.vr` module `core.verify.kernel_v0`,
            //     `super.X` resolves to `core.verify.X` (sibling of
            //     the directory itself).
            //
            // Both cases are uniformly modelled by `current.parent()`:
            // the parent of `core.verify.kernel_v0.soundness` is
            // `core.verify.kernel_v0` (the directory `soundness.vr`
            // lives in); the parent of `core.verify.kernel_v0` is
            // `core.verify` (the directory `kernel_v0/` lives in).
            //
            // The previous `parent.parent()` form double-stripped, so
            // `super.X` from `kernel_v0.soundness` resolved to
            // `core.verify.X` (skipping `kernel_v0`!) — which silently
            // failed every nested-multi-segment mount in the
            // `kernel_v0/soundness.vr` aggregator.
            //
            // Each leading `super.` peels one parent level (so
            // `super.super.X` works from a deeply-nested file).

            let mut remaining = import_path;
            let mut base = current.clone();

            // Peel each leading `super` segment, walking up one parent
            // per peel.
            loop {
                if remaining == "super" {
                    base = match base.parent() {
                        Some(p) => p,
                        None => {
                            return Err(ModuleError::InvalidPath {
                                path: Text::from(import_path),
                                reason: Text::from(
                                    "cannot use 'super' from root module",
                                ),
                                span: None,
                            });
                        }
                    };
                    remaining = "";
                    break;
                } else if let Some(rest) = remaining.strip_prefix("super.") {
                    base = match base.parent() {
                        Some(p) => p,
                        None => {
                            return Err(ModuleError::InvalidPath {
                                path: Text::from(import_path),
                                reason: Text::from(
                                    "cannot use 'super' from root module",
                                ),
                                span: None,
                            });
                        }
                    };
                    remaining = rest;
                } else {
                    break;
                }
            }

            for segment in remaining.split('.') {
                if !segment.is_empty() {
                    base.push(segment);
                }
            }
            Ok(base)
        } else {
            // Absolute path, return as-is
            Ok(ModulePath::from_str(import_path))
        }
    }

    /// Get the depth (number of segments).
    pub fn depth(&self) -> usize {
        self.segments.len()
    }

    /// Check if this path is a prefix of another path.
    pub fn is_prefix_of(&self, other: &ModulePath) -> bool {
        if self.segments.len() > other.segments.len() {
            return false;
        }

        self.segments
            .iter()
            .zip(other.segments.iter())
            .all(|(a, b)| a == b)
    }

    /// Check if this path is a descendant of another path.
    pub fn is_descendant_of(&self, ancestor: &ModulePath) -> bool {
        ancestor.is_prefix_of(self) && self.segments.len() > ancestor.segments.len()
    }
}

impl std::fmt::Display for ModulePath {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.segments.is_empty() {
            write!(f, "<root>")
        } else {
            write!(
                f,
                "{}",
                self.segments
                    .iter()
                    .map(|s| s.as_str())
                    .collect::<List<_>>()
                    .join(".")
            )
        }
    }
}

impl From<&str> for ModulePath {
    fn from(s: &str) -> Self {
        Self::from_str(s)
    }
}

impl From<Text> for ModulePath {
    fn from(s: Text) -> Self {
        Self::from_str(s.as_str())
    }
}

use crate::error::ModuleError;

/// Resolve an import path relative to the current module.
///
/// # Arguments
/// * `import_path` - Raw import path (e.g., "super.super.domain.Package")
/// * `current_module` - Full path of the importing module (e.g., "services.package_service")
///
/// # Returns
/// Fully resolved module path
///
/// # Examples
/// ```
/// // From services.package_service:
/// // super -> services (parent)
/// // super.super.domain -> domain (sibling of services)
/// // crate.domain -> domain (absolute)
/// ```
pub fn resolve_import(
    import_path: &str,
    current_module: &ModulePath,
) -> Result<ModulePath, ModuleError> {
    let segments: Vec<&str> = import_path.split('.').collect();

    // Determine if the import is relative (starts with self/super/cog) or absolute.
    // Absolute imports resolve from the project root, not relative to the current module.
    let first_is_relative = segments
        .first()
        .is_some_and(|s| *s == "self" || *s == "super" || *s == "cog");
    let mut result_segments = if first_is_relative {
        current_module.segments.clone()
    } else {
        // Absolute import: resolve from project root
        verum_common::List::new()
    };

    for (i, segment) in segments.iter().enumerate() {
        match *segment {
            "self" => {
                // self only valid as first segment
                // self.foo means sibling access: pop to parent, then navigate
                // Example: from domain.package, self.version -> domain.version
                if i != 0 {
                    return Err(ModuleError::InvalidPath {
                        path: Text::from(import_path),
                        reason: Text::from("'self' can only appear at the start of path"),
                        span: None,
                    });
                }
                // Pop to parent for sibling access (if not at root)
                // This aligns with ModulePath::resolve_import semantics
                if !result_segments.is_empty() {
                    result_segments.pop();
                }
            }
            "super" => {
                if result_segments.is_empty() {
                    return Err(ModuleError::InvalidPath {
                        path: Text::from(import_path),
                        reason: Text::from("cannot use 'super' from root module"),
                        span: None,
                    });
                }
                result_segments.pop();
            }
            "cog" | "crate" => {
                // Reset to root - only valid as first segment
                if i != 0 {
                    return Err(ModuleError::InvalidPath {
                        path: Text::from(import_path),
                        reason: Text::from("'cog' can only appear at the start of path"),
                        span: None,
                    });
                }
                result_segments.clear();
            }
            name => {
                result_segments.push(Text::from(name));
            }
        }
    }

    Ok(ModulePath::new(result_segments))
}

#[cfg(test)]
mod super_resolution_tests {
    //! Test coverage for the `super.` path-resolution fix landed in
    //! the #187 root-cause investigation.  The old resolver popped
    //! TWO levels (`current.parent().parent()`) which silently
    //! mis-resolved every nested `mount super.X.{Y};` form in
    //! kernel_v0/soundness.vr.  These tests pin the corrected
    //! one-parent-per-`super.` semantics.
    use super::ModulePath;

    #[test]
    fn super_from_regular_file_resolves_to_parent_directory() {
        // `core.verify.kernel_v0.soundness` is a regular file inside
        // the `kernel_v0/` directory.  `super.X` from it should land
        // in `core.verify.kernel_v0.X` (sibling within same dir).
        let cur = ModulePath::from_str("core.verify.kernel_v0.soundness");
        let resolved =
            ModulePath::resolve_import("super.rules.k_var", &cur).unwrap();
        assert_eq!(
            resolved,
            ModulePath::from_str("core.verify.kernel_v0.rules.k_var"),
        );
    }

    #[test]
    fn super_super_from_nested_file_pops_two_levels() {
        // `core.verify.kernel_v0.rules.k_var` is two levels deep
        // (k_var.vr lives in rules/, which lives in kernel_v0/).
        // `super.super.X` should land in `core.verify.kernel_v0.X`
        // (out of rules/, then add X).
        let cur = ModulePath::from_str("core.verify.kernel_v0.rules.k_var");
        let resolved =
            ModulePath::resolve_import("super.super.context", &cur).unwrap();
        assert_eq!(
            resolved,
            ModulePath::from_str("core.verify.kernel_v0.context"),
        );
    }

    #[test]
    fn super_from_mod_vr_pops_one_directory_level() {
        // mod.vr files represent the directory itself, so
        // `core.verify.kernel_v0` (mod.vr) → `super.X` = `core.verify.X`.
        let cur = ModulePath::from_str("core.verify.kernel_v0");
        let resolved = ModulePath::resolve_import("super.foundation", &cur)
            .unwrap();
        assert_eq!(resolved, ModulePath::from_str("core.verify.foundation"));
    }

    #[test]
    fn super_super_super_pops_three_levels() {
        let cur = ModulePath::from_str("a.b.c.d.e");
        let resolved = ModulePath::resolve_import("super.super.super.x", &cur)
            .unwrap();
        assert_eq!(resolved, ModulePath::from_str("a.b.x"));
    }

    #[test]
    fn super_into_nested_subpath_preserves_dotted_tail() {
        let cur = ModulePath::from_str("a.b.c");
        let resolved =
            ModulePath::resolve_import("super.rules.k_var", &cur).unwrap();
        assert_eq!(resolved, ModulePath::from_str("a.b.rules.k_var"));
    }

    #[test]
    fn super_from_root_returns_invalid_path_error() {
        let cur = ModulePath::from_str("");
        let res = ModulePath::resolve_import("super.x", &cur);
        assert!(res.is_err());
    }

    #[test]
    fn super_super_too_deep_returns_invalid_path_error() {
        // current = "a" (depth 1).  super pops to root.
        // super.super tries to pop again → error.
        let cur = ModulePath::from_str("a");
        let res = ModulePath::resolve_import("super.super.x", &cur);
        assert!(res.is_err());
    }

    #[test]
    fn bare_super_without_dotted_tail_resolves() {
        // `mount super;` is unusual but accepted by the parser; the
        // resolver should produce the parent path without crashing.
        let cur = ModulePath::from_str("a.b.c");
        let resolved = ModulePath::resolve_import("super", &cur).unwrap();
        assert_eq!(resolved, ModulePath::from_str("a.b"));
    }

    #[test]
    fn absolute_paths_pass_through_unchanged() {
        let cur = ModulePath::from_str("a.b.c");
        let resolved =
            ModulePath::resolve_import("core.verify.kernel_v0.context", &cur)
                .unwrap();
        assert_eq!(
            resolved,
            ModulePath::from_str("core.verify.kernel_v0.context"),
        );
    }

    #[test]
    fn self_dot_x_resolves_to_sibling_for_regular_file() {
        // self.X from a regular file is the parent + X (sibling).
        let cur = ModulePath::from_str("a.b.c");
        let resolved = ModulePath::resolve_import("self.d", &cur).unwrap();
        assert_eq!(resolved, ModulePath::from_str("a.b.d"));
    }
}


/// Qualify a local request without erasing external cog identity. Callers
/// supply the configured namespace boundaries; spellings do not imply one.
pub(crate) fn qualified_module_key<'a>(
    path: &'a str,
    cog: Option<&'a str>,
    external: impl FnOnce(&str) -> bool,
) -> std::borrow::Cow<'a, str> {
    use std::borrow::Cow;
    if path.split('.').next().is_some_and(external) {
        return Cow::Borrowed(path);
    }
    let Some(cog) = cog.filter(|name| !name.is_empty()) else {
        return Cow::Borrowed(path);
    };
    if path.is_empty() {
        return Cow::Borrowed(cog);
    }
    if path == cog || path.strip_prefix(cog).is_some_and(|rest| rest.starts_with('.')) {
        Cow::Borrowed(path)
    } else {
        Cow::Owned([cog, ".", path].concat())
    }
}
