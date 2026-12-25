//! Target specification: decomposed view of a Rust-style target triple.
//!
//! The `target_triple` field on `CompilerOptions` is the canonical
//! source of cross-compilation intent — but a triple alone (e.g.
//! `"aarch64-unknown-linux-gnu"`) is opaque. Every `@cfg(...)`
//! evaluation site needs the FOUR semantic axes:
//!
//!  * `target_os` — `"linux"`, `"macos"`, `"windows"`, `"wasi"`
//!  * `target_arch` — `"x86_64"`, `"aarch64"`, `"riscv64"`,
//!  `"wasm32"`, …
//!  * `target_pointer_width` — `"16"` / `"32"` / `"64"` (string per Rust's
//!  cfg vocabulary)
//!  * `target_endian` — `"little"` / `"big"`
//!
//! Pre-A4 the compiler hardcoded `cfg!(target_os = "...")` —
//! evaluating the COMPILER's host, not the target. Cross-compiling
//! from macOS to Linux silently dropped Linux modules. This module
//! gives every cfg site one canonical answer.

use verum_ast::cfg::TargetConfig;
use verum_common::Text;

/// Decomposed target spec, derived from a target triple or the
/// process's host configuration when no triple was specified.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetSpec {
    /// `target_os = "..."`
    pub os: Text,
    /// `target_arch = "..."`
    pub arch: Text,
    /// Pointer width in bits, or "unknown" if the ABI is unresolved.
    pub pointer_width: Text,
    /// `target_endian = "little"` or `"big"`
    pub endian: Text,
    /// The full triple (preserved for diagnostics + LLVM forwarding).
    pub triple: Text,
}

impl TargetSpec {
    /// Only an absent triple requests the compiler host.
    pub fn from_triple(triple: Option<&str>) -> Self {
        match triple {
            Some(t) => Self::parse_triple(t),
            None => Self::host(),
        }
    }

    /// Share the source evaluator's layout and normalization rules. Retain the
    /// exact input for diagnostics and the native backend.
    pub fn parse_triple(triple: &str) -> Self {
        Self::from_config(TargetConfig::for_target(triple), Text::from(triple))
    }

    pub fn host() -> Self {
        let config = TargetConfig::host();
        let triple = Text::from(format!(
            "{}-unknown-{}",
            config.target_arch, config.target_os
        ));
        Self::from_config(config, triple)
    }

    fn from_config(config: TargetConfig, triple: Text) -> Self {
        Self {
            os: config.target_os,
            arch: config.target_arch,
            pointer_width: config.target_pointer_width,
            endian: config.target_endian,
            triple,
        }
    }

    /// Evaluate a `key = "value"` cfg predicate against this target.
    /// Returns `Some(true|false)` when the predicate is one of the
    /// four target axes; `None` for predicates this evaluator
    /// doesn't recognise (callers fall back to feature-flag /
    /// custom-cfg evaluators).
    pub fn matches_predicate(&self, key: &str, value: &str) -> Option<bool> {
        match key {
            "target_os" => Some(self.os.as_str() == value),
            "target_arch" => Some(self.arch.as_str() == value),
            "target_pointer_width" => Some(self.pointer_width.as_str() == value),
            "target_endian" => Some(self.endian.as_str() == value),
            _ => None,
        }
    }

    /// Convenience: match a single textual predicate of the form
    /// `key = "value"`. Returns `None` for non-target-axis predicates.
    pub fn matches_textual(&self, predicate: &str) -> Option<bool> {
        // Tokens: `target_arch = "x86_64"` or `target_arch="x86_64"`.
        let mut iter = predicate.splitn(2, '=');
        let key = iter.next()?.trim();
        let value_raw = iter.next()?.trim();
        let value = value_raw.trim_matches('"');
        self.matches_predicate(key, value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_aarch64_linux_triple() {
        let s = TargetSpec::parse_triple("aarch64-unknown-linux-gnu");
        assert_eq!(s.os.as_str(), "linux");
        assert_eq!(s.arch.as_str(), "aarch64");
        assert_eq!(s.pointer_width.as_str(), "64");
        assert_eq!(s.endian.as_str(), "little");
    }

    #[test]
    fn parse_x86_64_macos_triple() {
        let s = TargetSpec::parse_triple("x86_64-apple-darwin");
        assert_eq!(s.os.as_str(), "macos");
        assert_eq!(s.arch.as_str(), "x86_64");
        assert_eq!(s.pointer_width.as_str(), "64");
    }

    #[test]
    fn parse_riscv32_imac_triple() {
        let s = TargetSpec::parse_triple("riscv32-unknown-linux");
        assert_eq!(s.arch.as_str(), "riscv32");
        assert_eq!(s.pointer_width.as_str(), "32");
        assert_eq!(s.os.as_str(), "linux");
    }

    #[test]
    fn parse_wasm32_unknown() {
        let s = TargetSpec::parse_triple("wasm32-unknown-unknown");
        assert_eq!(s.arch.as_str(), "wasm32");
        assert_eq!(s.pointer_width.as_str(), "32");
        assert_eq!(s.os.as_str(), "unknown");
    }

    #[test]
    fn parse_powerpc64_big_endian() {
        let s = TargetSpec::parse_triple("powerpc64-unknown-linux");
        assert_eq!(s.arch.as_str(), "powerpc64");
        assert_eq!(s.endian.as_str(), "big");
        assert_eq!(s.pointer_width.as_str(), "64");
    }

    #[test]
    fn matches_predicate_target_os() {
        let s = TargetSpec::parse_triple("aarch64-unknown-linux-gnu");
        assert_eq!(s.matches_predicate("target_os", "linux"), Some(true));
        assert_eq!(s.matches_predicate("target_os", "macos"), Some(false));
    }

    #[test]
    fn matches_predicate_target_arch() {
        let s = TargetSpec::parse_triple("aarch64-unknown-linux-gnu");
        assert_eq!(s.matches_predicate("target_arch", "aarch64"), Some(true));
        assert_eq!(s.matches_predicate("target_arch", "x86_64"), Some(false));
    }

    #[test]
    fn matches_predicate_target_pointer_width() {
        let s = TargetSpec::parse_triple("riscv32-unknown-linux");
        assert_eq!(
            s.matches_predicate("target_pointer_width", "32"),
            Some(true)
        );
        assert_eq!(
            s.matches_predicate("target_pointer_width", "64"),
            Some(false)
        );
    }

    #[test]
    fn matches_predicate_target_endian() {
        let s = TargetSpec::parse_triple("powerpc64-unknown-linux");
        assert_eq!(s.matches_predicate("target_endian", "big"), Some(true));
        assert_eq!(s.matches_predicate("target_endian", "little"), Some(false));
    }

    #[test]
    fn matches_predicate_unknown_returns_none() {
        let s = TargetSpec::host();
        assert_eq!(s.matches_predicate("target_feature", "avx2"), None);
        assert_eq!(s.matches_predicate("custom_flag", "true"), None);
    }

    #[test]
    fn matches_textual_with_quotes() {
        let s = TargetSpec::parse_triple("aarch64-unknown-linux-gnu");
        assert_eq!(s.matches_textual("target_os = \"linux\""), Some(true));
        assert_eq!(s.matches_textual("target_os=\"macos\""), Some(false));
    }

    #[test]
    fn from_triple_none_uses_host() {
        let s = TargetSpec::from_triple(None);
        let h = TargetSpec::host();
        assert_eq!(s.os, h.os);
        assert_eq!(s.arch, h.arch);
    }
}
