//! Conditional Compilation Configuration (`@cfg`) for Verum.
//!
//! This module provides the AST types and evaluation logic for conditional
//! compilation based on target platform, features, and custom conditions.
//!
//! # Syntax
//!
//! ```verum
//! // Simple predicate
//! @cfg(unix)
//! @cfg(windows)
//! @cfg(debug_assertions)
//!
//! // Key-value predicates
//! @cfg(target_os = "linux")
//! @cfg(target_arch = "x86_64")
//! @cfg(feature = "simd")
//!
//! // Combinators
//! @cfg(all(unix, target_arch = "x86_64"))
//! @cfg(any(target_os = "linux", target_os = "macos"))
//! @cfg(not(windows))
//! @cfg(all(unix, not(target_os = "ios")))
//! ```
//!
//! # Target Configuration
//!
//! The following cfg options are predefined:
//!
//! | Option | Values | Description |
//! |--------|--------|-------------|
//! | `target_os` | linux, macos, windows, ios, android, freebsd, etc. | Operating system |
//! | `target_arch` | x86, x86_64, arm, aarch64, wasm32, riscv64, etc. | CPU architecture |
//! | `target_family` | unix, windows, wasm | OS family |
//! | `target_pointer_width` | "16", "32", "64", "unknown" | Pointer size in bits |
//! | `target_endian` | "little", "big", "unknown" | Byte order |
//! | `target_env` | gnu, musl, msvc, sgx | C runtime environment |
//! | `target_vendor` | unknown, apple, pc, nvidia | Hardware vendor |
//! | `feature` | user-defined | Cargo-style feature flags |
//!
//! # Simple Predicates
//!
//! These are shorthand for common conditions:
//!
//! | Predicate | Equivalent |
//! |-----------|------------|
//! | `unix` | `target_family = "unix"` |
//! | `windows` | `target_family = "windows"` |
//! | `test` | Running in test mode |
//! | `debug_assertions` | Debug build |
//!
//! # Conditional Compilation
//!
//! Verum supports only the C ABI for FFI (the only stable, universal ABI).
//! Platform-specific code is selected via @cfg predicates that query target_os,
//! target_arch, target_family, target_pointer_width, target_endian, target_env,
//! target_vendor, and user-defined feature flags. Predicates can be combined
//! with all(...), any(...), and not(...) combinators.

use crate::span::{Span, Spanned};
use serde::{Deserialize, Serialize};
use verum_common::{List, Map, Maybe, Text};

// =============================================================================
// CFG PREDICATE AST
// =============================================================================

/// A cfg predicate for conditional compilation.
///
/// This represents the condition inside `@cfg(...)`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CfgPredicate {
    pub kind: CfgPredicateKind,
    pub span: Span,
}

impl CfgPredicate {
    pub fn new(kind: CfgPredicateKind, span: Span) -> Self {
        Self { kind, span }
    }

    /// Create a simple identifier predicate like `@cfg(unix)`.
    pub fn ident(name: impl Into<Text>, span: Span) -> Self {
        Self::new(CfgPredicateKind::Ident(name.into()), span)
    }

    /// Create a key-value predicate like `@cfg(target_os = "linux")`.
    pub fn key_value(key: impl Into<Text>, value: impl Into<Text>, span: Span) -> Self {
        Self::new(
            CfgPredicateKind::KeyValue {
                key: key.into(),
                value: value.into(),
            },
            span,
        )
    }

    /// Create an `all(...)` combinator.
    pub fn all(predicates: Vec<CfgPredicate>, span: Span) -> Self {
        Self::new(CfgPredicateKind::All(List::from(predicates)), span)
    }

    /// Create an `any(...)` combinator.
    pub fn any(predicates: Vec<CfgPredicate>, span: Span) -> Self {
        Self::new(CfgPredicateKind::Any(List::from(predicates)), span)
    }

    /// Create a `not(...)` combinator.
    pub fn not(predicate: CfgPredicate, span: Span) -> Self {
        Self::new(CfgPredicateKind::Not(Box::new(predicate)), span)
    }

    /// Evaluate this predicate against a target configuration.
    pub fn evaluate(&self, config: &TargetConfig) -> bool {
        match &self.kind {
            CfgPredicateKind::Ident(name) => config.is_set(name),
            CfgPredicateKind::KeyValue { key, value } => config.matches(key, value),
            CfgPredicateKind::All(predicates) => predicates.iter().all(|p| p.evaluate(config)),
            CfgPredicateKind::Any(predicates) => predicates.iter().any(|p| p.evaluate(config)),
            CfgPredicateKind::Not(predicate) => !predicate.evaluate(config),
        }
    }
}

impl Spanned for CfgPredicate {
    fn span(&self) -> Span {
        self.span
    }
}

/// The kind of cfg predicate.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum CfgPredicateKind {
    /// Simple identifier: `unix`, `windows`, `test`, `debug_assertions`
    Ident(Text),

    /// Key-value pair: `target_os = "linux"`, `feature = "simd"`
    KeyValue { key: Text, value: Text },

    /// All predicates must be true: `all(unix, target_arch = "x86_64")`
    All(List<CfgPredicate>),

    /// Any predicate must be true: `any(target_os = "linux", target_os = "macos")`
    Any(List<CfgPredicate>),

    /// Negation: `not(windows)`
    Not(Box<CfgPredicate>),
}

// =============================================================================
// TARGET CONFIGURATION
// =============================================================================

/// Target platform configuration for conditional compilation.
///
/// This struct holds all the information about the compilation target
/// that cfg predicates can query.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TargetConfig {
    /// Operating system: "linux", "macos", "windows", "ios", "android", etc.
    pub target_os: Text,

    /// CPU architecture: "x86", "x86_64", "arm", "aarch64", "wasm32", etc.
    pub target_arch: Text,

    /// OS family: "unix", "windows", "wasm"
    pub target_family: Text,

    /// Pointer width in bits, or "unknown" when the ABI is unresolved.
    pub target_pointer_width: Text,

    /// Byte order: "little", "big" or "unknown"
    pub target_endian: Text,

    /// C runtime environment: "gnu", "musl", "msvc", "sgx"
    pub target_env: Text,

    /// Hardware vendor: "unknown", "apple", "pc", "nvidia"
    pub target_vendor: Text,

    /// Enabled feature flags
    pub features: List<Text>,

    /// Test mode enabled
    pub test: bool,

    /// Debug assertions enabled
    pub debug_assertions: bool,

    /// Additional custom cfg options
    pub custom: Map<Text, Text>,
}

impl TargetConfig {
    // Both archive producers and consumers construct TargetConfig directly.
    // Keep the profile in the same map as explicit settings so an override
    // replaces the default, including for is_set() and serialized configs.
    fn target_defaults(os: &str, arch: &str) -> Map<Text, Text> {
        let mut settings = Map::new();
        if matches!(
            (os, arch),
            ("linux" | "macos", "aarch64" | "x86_64") | ("windows", "x86_64")
        ) {
            settings.insert("runtime".into(), "full".into());
        }
        settings
    }

    /// Create a new TargetConfig with default values for the current host.
    #[must_use]
    pub fn host() -> Self {
        // Normalize OS names: std::env::consts::OS returns "darwin" on macOS,
        // but Verum uses "macos" to match Rust's target_os naming convention.
        let raw_os = std::env::consts::OS;
        let normalized_os = match raw_os {
            "darwin" => "macos",
            other => other,
        };

        Self {
            target_os: Text::from(normalized_os),
            target_arch: Text::from(std::env::consts::ARCH),
            target_family: if cfg!(unix) {
                Text::from("unix")
            } else if cfg!(windows) {
                Text::from("windows")
            } else if cfg!(target_family = "wasm") {
                Text::from("wasm")
            } else {
                Text::from("unknown")
            },
            target_pointer_width: Text::from(usize::BITS.to_string()),
            target_endian: if cfg!(target_endian = "little") {
                Text::from("little")
            } else {
                Text::from("big")
            },
            target_env: if cfg!(target_env = "gnu") {
                Text::from("gnu")
            } else if cfg!(target_env = "musl") {
                Text::from("musl")
            } else if cfg!(target_env = "msvc") {
                Text::from("msvc")
            } else {
                Text::from("")
            },
            target_vendor: Text::from("unknown"),
            features: List::new(),
            test: cfg!(test),
            debug_assertions: cfg!(debug_assertions),
            custom: Self::target_defaults(normalized_os, std::env::consts::ARCH),
        }
    }

    /// Resolve the data layout independently of source-profile and runtime support.
    /// Width describes the LLVM generic data pointer (address space zero).
    /// Neither the object class nor a GPU's private pointers determine it.
    fn target_layout(arch: &str, env: &str) -> (&'static str, &'static str) {
        match arch {
            "avr" | "msp430" => ("16", "little"),
            "x86_64" | "amd64" | "x86_64h" if matches!(env, "gnux32" | "muslx32") => {
                ("32", "little")
            }
            "aarch64" | "arm64" if env == "gnu_ilp32" => ("32", "little"),
            "aarch64_be" if env == "gnu_ilp32" => ("32", "big"),
            "mips64" if env == "gnuabin32" => ("32", "big"),
            "mips64el" if env == "gnuabin32" => ("32", "little"),
            "arm64_32" | "aarch64_32" | "loongarch32" | "xcore" | "nvptx" | "spirv32" | "r600" => {
                ("32", "little")
            }
            "ve" | "spirv64" | "nvptx64" => ("64", "little"),
            _ if Self::amdgpu_arch(arch) => ("64", "little"),
            "x86" | "arm" | "armv4t" | "armv5te" | "armv6" | "armv7" | "armv7a" | "armv7r"
            | "armv7s" | "thumbv6m" | "thumbv7m" | "thumbv7em" | "thumbv7neon"
            | "thumbv8m.base" | "thumbv8m.main" | "thumbv8.1m.main" | "riscv32" | "riscv32e"
            | "riscv32em" | "riscv32emc" | "riscv32i" | "riscv32im" | "riscv32imc"
            | "riscv32imac" | "riscv32imafc" | "riscv32imafdc" | "riscv32gc" | "xtensa"
            | "wasm32" | "mipsel" | "hexagon" => ("32", "little"),
            "lanai" | "powerpc" | "sparc" | "mips" | "armeb" | "armebv7r" => ("32", "big"),
            "x86_64" | "x86_64h" | "aarch64" | "arm64" | "arm64e" | "arm64ec" | "amd64"
            | "powerpc64le" | "ppc64le" | "riscv64" | "riscv64gc" | "riscv64imac" | "wasm64"
            | "mips64el" | "loongarch64" | "bpfel" => ("64", "little"),
            "powerpc64" | "ppc64" | "s390x" | "mips64" | "sparc64" | "sparcv9" | "aarch64_be"
            | "bpfeb" => ("64", "big"),
            _ => ("unknown", "unknown"),
        }
    }

    /// Check a user-supplied source target before resolving conditional declarations.
    /// Knowing a layout is insufficient to enable a new stdlib source profile.
    pub fn check_source_target(triple: &str) -> Result<(), &'static str> {
        let (arch, vendor, raw_os, env) = Self::target_parts(triple)
            .filter(|_| triple.contains('-'))
            .ok_or("expected ARCH-OS or ARCH-VENDOR-OS[-ENV]")?;
        let target = Self::from_target_parts(arch, vendor, raw_os, env);
        if target.target_pointer_width.as_str() == "unknown" {
            return Err("unknown architecture for conditional compilation");
        }
        let supported = match arch {
            "x86_64" | "aarch64" => target.target_pointer_width.as_str() == "64",
            "powerpc64" | "powerpc64le" | "s390x" | "riscv64" | "wasm64" | "x86" | "i386"
            | "i486" | "i586" | "i686" | "arm" | "armv7" | "powerpc" | "riscv32" | "wasm32"
            | "mips" | "mipsel" => true,
            _ => false,
        };
        if !supported || env == "ilp32" {
            return Err("unsupported stdlib source profile for this architecture or ABI");
        }
        // Linker aliases do not extend the accepted source-profile spellings.
        let os = target.target_os.as_str();
        if os == "watchos" {
            return Err("unsupported stdlib source profile for this operating system");
        }
        if (raw_os != os && !matches!(raw_os, "darwin" | "win32"))
            || (target.target_family.as_str() == "unknown" && os != "none")
        {
            return Err("unknown operating system for conditional compilation");
        }
        if os == "none" && !matches!(env, "" | "elf" | "eabi" | "eabihf") {
            return Err("unsupported bare-metal ABI for conditional compilation");
        }
        Ok(())
    }

    /// Parse the LLVM 23 AMDGPU architecture spelling, including the optional
    /// generation and revision. LLVM's target parser owns device availability
    /// and compatibility with an explicit CPU. The source layer needs only the
    /// common generic data layout and must preserve the exact device spelling.
    fn amdgpu_arch(arch: &str) -> bool {
        let Some(suffix) = arch.strip_prefix("amdgpu") else {
            return false;
        };
        if suffix.is_empty() {
            return true;
        }
        let (generation, revision) = suffix
            .split_once('.')
            .map_or((suffix, None), |(g, r)| (g, Some(r)));
        matches!(
            generation,
            "6" | "7" | "8" | "9" | "10" | "11" | "12" | "13"
        ) && revision.is_none_or(
            |r| matches!(r.as_bytes(), [b'0'..=b'9'] | [b'0'..=b'9', b'0'..=b'9' | b'a'..=b'f']),
        )
    }

    /// Extract the four slots without allocating based on the number of separators.
    fn target_parts(triple: &str) -> Maybe<(&str, &str, &str, &str)> {
        let atom =
            |s: &str| !s.is_empty() && s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_');
        let mut fields = triple.split('-');
        let arch = fields.next()?;
        if !atom(arch)
            && !matches!(arch, "thumbv8m.main" | "thumbv8m.base" | "thumbv8.1m.main")
            && !Self::amdgpu_arch(arch)
        {
            return None;
        }
        let (vendor, os, env) = match (fields.next(), fields.next(), fields.next(), fields.next()) {
            (None, None, None, None) => ("unknown", "unknown", None),
            (Some(os), None, None, None) => ("unknown", os, None),
            (Some("none"), Some(env), None, None) => ("unknown", "none", Some(env)),
            (Some(vendor), Some(os), env, None) => (vendor, os, env),
            _ => return None,
        };
        if !atom(vendor)
            || env.is_some_and(|token| !atom(token))
            || Self::base_os(os).is_none()
            || (os == "linux"
                && env
                    .is_some_and(|value| value.starts_with("android") && !Self::android_abi(value)))
        {
            return None;
        }
        Some((arch, vendor, os, env.unwrap_or("")))
    }

    // Android encodes an optional decimal API level after android or androideabi.
    // Do not treat lookalike strings as Android or allow them to select Linux.
    fn android_abi(token: &str) -> bool {
        token
            .strip_prefix("androideabi")
            .or_else(|| token.strip_prefix("android"))
            .is_some_and(|api| {
                api.is_empty()
                    || (api.bytes().all(|c| c.is_ascii_digit())
                        && api.parse::<u32>().is_ok_and(|n| n > 0))
            })
    }

    fn base_os(os: &str) -> Maybe<&str> {
        if os.is_empty() {
            return None;
        }
        if os.starts_with("android") {
            return Self::android_abi(os).then_some("android");
        }
        match os.trim_end_matches(|c: char| c.is_ascii_digit() || c == '.') {
            base @ ("macos" | "macosx" | "darwin" | "ios" | "watchos" | "tvos" | "xros"
            | "dragonfly" | "freebsd" | "openbsd" | "netbsd") => {
                let version = &os[base.len()..];
                if !version.is_empty() && version.split('.').any(str::is_empty) {
                    return None;
                }
                Some(base)
            }
            _ if os.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_') => Some(os),
            _ => None,
        }
    }

    /// Return the exact target axes for both cfg evaluation and archive selection.
    /// Only the absence of a target selects host values. Explicit unknown axes
    /// stay unknown, including the OS on freestanding WebAssembly.
    #[must_use]
    pub fn for_target(target_triple: &str) -> Self {
        let (arch, vendor, os, env) =
            Self::target_parts(target_triple).unwrap_or(("unknown", "unknown", "unknown", ""));
        Self::from_target_parts(arch, vendor, os, env)
    }

    /// The OS axis used by both source configuration and LLVM IR generation.
    /// This path avoids allocating a full configuration for each emitted primitive.
    pub fn os_for_target(triple: &str) -> &str {
        let Some((arch, vendor, os, env)) = Self::target_parts(triple) else {
            return "unknown";
        };
        Self::normalized_parts(arch, vendor, os, env).2
    }

    fn normalized_parts<'a>(
        arch: &'a str,
        vendor: &'a str,
        os: &'a str,
        env: &'a str,
    ) -> (&'a str, &'a str, &'a str, &'a str) {
        // LLVM expands ARCH-linux-androidNN into ARCH-unknown-linux-androidNN
        // and drops the explicit EABI spelling. Both forms describe Android.
        let android_env = if matches!(arch, "arm" | "armv7" | "armv7a" | "thumbv7neon") {
            "eabi"
        } else {
            ""
        };
        let (vendor, os, env) = match (vendor, Self::base_os(os).unwrap_or("unknown"), env) {
            ("windows", abi @ ("msvc" | "gnu" | "gnullvm"), "") => ("unknown", "windows", abi),
            (vendor, "mingw32" | "mingw", "") => (vendor, "windows", "gnu"),
            ("linux", "android", "") => ("unknown", "android", android_env),
            (vendor, "linux", abi) if Self::android_abi(abi) => (vendor, "android", android_env),
            (vendor, "android", "") => (vendor, "android", android_env),
            ("unknown", abi @ ("elf" | "eabi" | "eabihf"), "")
            | ("unknown", "unknown", abi @ ("elf" | "eabi" | "eabihf")) => ("unknown", "none", abi),
            (
                "linux",
                abi @ ("gnu" | "musl" | "gnueabi" | "gnueabihf" | "musleabi" | "musleabihf"
                | "gnux32" | "muslx32" | "gnu_ilp32" | "gnuabin32"),
                "",
            ) => ("unknown", "linux", abi),
            (wasi @ ("wasi" | "wasip1" | "wasip2"), "threads", "") => ("unknown", wasi, "threads"),
            parts => parts,
        };
        let arch = match arch {
            "i386" | "i486" | "i586" | "i686" => "x86",
            "rv32" => "riscv32",
            "rv32i" => "riscv32i",
            "rv32im" => "riscv32im",
            "rv32imc" => "riscv32imc",
            "rv32imac" => "riscv32imac",
            "rv64" => "riscv64",
            _ => arch,
        };
        let os = match os {
            "darwin" | "macosx" => "macos",
            "wasip1" | "wasip2" if matches!(arch, "wasm32" | "wasm64") => "wasi",
            "win32" => "windows",
            _ => os,
        };
        (arch, vendor, os, env)
    }

    fn from_target_parts(arch: &str, vendor: &str, os: &str, env: &str) -> Self {
        let (arch, vendor, os, env) = Self::normalized_parts(arch, vendor, os, env);
        let family = match os {
            "unknown" | "none" | "wasi" | "wasm" | "wasm32" | "wasm64"
                if matches!(arch, "wasm32" | "wasm64") =>
            {
                "wasm"
            }
            _ if matches!(arch, "wasm32" | "wasm64") => "unknown",
            "linux" | "macos" | "freebsd" | "openbsd" | "netbsd" | "dragonfly" | "illumos"
            | "solaris" | "ios" | "watchos" | "android" => "unix",
            "windows" => "windows",
            _ => "unknown",
        };
        let (pointer_width, endian) = Self::target_layout(arch, env);
        let desktop_abi = matches!(
            (os, env, pointer_width),
            ("linux", "" | "gnu" | "musl", "64")
                | ("windows", "" | "msvc" | "gnu" | "gnullvm", "64")
                | ("macos", "", "64")
        );
        Self {
            target_os: Text::from(os),
            target_arch: Text::from(arch),
            target_family: Text::from(family),
            target_pointer_width: Text::from(pointer_width),
            target_endian: Text::from(endian),
            target_env: Text::from(env),
            target_vendor: Text::from(vendor),
            features: List::new(),
            test: false,
            debug_assertions: true,
            custom: if desktop_abi {
                Self::target_defaults(os, arch)
            } else {
                Map::new()
            },
        }
    }

    /// Check if a simple predicate is set.
    pub fn is_set(&self, name: &str) -> bool {
        match name {
            // OS family shortcuts
            "unix" => self.target_family.as_str() == "unix",
            "windows" => self.target_family.as_str() == "windows",
            "wasm" => self.target_family.as_str() == "wasm",

            // Build mode flags.
            //
            // `debug` / `release` are the spelling the LANGUAGE uses:
            // `core/base/panic.vr` guards its four assertion pairs with
            // `@cfg(debug)` / `@cfg(not(debug))`, and the conformance
            // specs under `vcs/specs/L1-core/meta/cfg/` are written
            // against the `debug` / `release` pair.  Until 2026-08-15
            // this match knew only `debug_assertions`, so both names
            // fell through to the custom-flag lookup below and were
            // silently false — which made `@cfg(not(debug))` silently
            // TRUE and kept the empty arm of every pair.  Every
            // `debug_assert*` in the prelude was a no-op in every build
            // mode, `-O0` included (T0750).
            //
            // They are aliases, not separate state: one build is either
            // carrying debug assertions or it is not, and
            // `Session::build_target_config` already derives that field
            // from the manifest override, else `optimization_level == 0`.
            "test" => self.test,
            "debug_assertions" | "debug" => self.debug_assertions,
            "release" => !self.debug_assertions,

            // OS shortcuts
            "linux" => self.target_os.as_str() == "linux",
            "macos" => self.target_os.as_str() == "macos",
            "ios" => self.target_os.as_str() == "ios",
            "android" => self.target_os.as_str() == "android",
            "freebsd" => self.target_os.as_str() == "freebsd",

            // Architecture shortcuts
            "x86" => self.target_arch.as_str() == "x86",
            "x86_64" => self.target_arch.as_str() == "x86_64",
            "arm" => self.target_arch.as_str() == "arm",
            "aarch64" => self.target_arch.as_str() == "aarch64",
            "wasm32" => self.target_arch.as_str() == "wasm32",
            "wasm64" => self.target_arch.as_str() == "wasm64",
            "riscv32" => self.target_arch.as_str() == "riscv32",
            "riscv64" => self.target_arch.as_str() == "riscv64",

            // Check custom predicates
            _ => self.custom.contains_key(&Text::from(name)),
        }
    }

    /// Check if a key-value predicate matches.
    pub fn matches(&self, key: &str, value: &str) -> bool {
        match key {
            "target_os" => self.target_os.as_str() == value,
            "target_arch" => self.target_arch.as_str() == value,
            "target_family" => self.target_family.as_str() == value,
            "target_pointer_width" => self.target_pointer_width.as_str() == value,
            "target_endian" => self.target_endian.as_str() == value,
            "target_env" => self.target_env.as_str() == value,
            "target_vendor" => self.target_vendor.as_str() == value,
            "feature" => self.features.iter().any(|f| f.as_str() == value),
            _ => self
                .custom
                .get(&Text::from(key))
                .map(|v| v.as_str() == value)
                .unwrap_or(false),
        }
    }

    /// Enable a feature flag.
    pub fn enable_feature(&mut self, feature: impl Into<Text>) {
        let feature = feature.into();
        if !self.features.contains(&feature) {
            self.features.push(feature);
        }
    }

    /// Check if a feature is enabled.
    pub fn has_feature(&self, feature: &str) -> bool {
        self.features.iter().any(|f| f.as_str() == feature)
    }

    /// Set a custom cfg option.
    pub fn set_custom(&mut self, key: impl Into<Text>, value: impl Into<Text>) {
        self.custom.insert(key.into(), value.into());
    }

    /// Enable test mode.
    pub fn with_test(mut self, enabled: bool) -> Self {
        self.test = enabled;
        self
    }

    /// Enable debug assertions.
    pub fn with_debug_assertions(mut self, enabled: bool) -> Self {
        self.debug_assertions = enabled;
        self
    }
}

impl Default for TargetConfig {
    fn default() -> Self {
        Self::host()
    }
}

// =============================================================================
// CFG PREDICATE PARSING
// =============================================================================

/// Parse a cfg predicate from an attribute expression.
///
/// This function converts a generic Expr (from the parser) into a
/// structured CfgPredicate.
pub fn parse_cfg_predicate(expr: &crate::expr::Expr) -> Maybe<CfgPredicate> {
    use crate::expr::{BinOp, ExprKind};
    use crate::literal::LiteralKind;

    let span = expr.span;

    match &expr.kind {
        // Simple identifier: @cfg(unix)
        ExprKind::Path(path) => path
            .as_ident()
            .map(|ident| CfgPredicate::ident(ident.name.clone(), span)),

        // Key-value: @cfg(target_os = "linux")
        ExprKind::Binary { left, op, right } if *op == BinOp::Assign => {
            if let ExprKind::Path(key_path) = &left.kind {
                if let Some(key_ident) = key_path.as_ident() {
                    if let ExprKind::Literal(lit) = &right.kind {
                        if let LiteralKind::Text(string_lit) = &lit.kind {
                            return Maybe::Some(CfgPredicate::key_value(
                                key_ident.name.clone(),
                                Text::from(string_lit.as_str()),
                                span,
                            ));
                        }
                    }
                }
            }
            Maybe::None
        }

        // Function call: all(...), any(...), not(...)
        ExprKind::Call { func, args, .. } => {
            if let ExprKind::Path(func_path) = &func.kind {
                if let Some(func_ident) = func_path.as_ident() {
                    let name = func_ident.name.as_str();
                    match name {
                        "all" => {
                            let predicates: Vec<CfgPredicate> =
                                args.iter().filter_map(parse_cfg_predicate).collect();
                            if predicates.len() == args.len() {
                                Maybe::Some(CfgPredicate::all(predicates, span))
                            } else {
                                Maybe::None
                            }
                        }
                        "any" => {
                            let predicates: Vec<CfgPredicate> =
                                args.iter().filter_map(parse_cfg_predicate).collect();
                            if predicates.len() == args.len() {
                                Maybe::Some(CfgPredicate::any(predicates, span))
                            } else {
                                Maybe::None
                            }
                        }
                        "not" => {
                            if args.len() == 1 {
                                parse_cfg_predicate(&args[0])
                                    .map(|inner| CfgPredicate::not(inner, span))
                            } else {
                                Maybe::None
                            }
                        }
                        // Single identifier passed as function call (shouldn't happen, but handle gracefully)
                        _ => Maybe::Some(CfgPredicate::ident(name, span)),
                    }
                } else {
                    Maybe::None
                }
            } else {
                Maybe::None
            }
        }

        _ => Maybe::None,
    }
}

// =============================================================================
// CFG EVALUATOR
// =============================================================================

/// Evaluator for @cfg attributes on declarations.
///
/// This struct manages the target configuration and provides methods
/// to filter declarations based on cfg predicates.
#[derive(Debug, Clone)]
pub struct CfgEvaluator {
    config: TargetConfig,
}

impl CfgEvaluator {
    /// Create a new evaluator for the current host.
    pub fn new() -> Self {
        Self {
            config: TargetConfig::host(),
        }
    }

    /// Create an evaluator for a specific target.
    pub fn for_target(target_triple: &str) -> Self {
        Self {
            config: TargetConfig::for_target(target_triple),
        }
    }

    /// Create an evaluator with a custom configuration.
    pub fn with_config(config: TargetConfig) -> Self {
        Self { config }
    }

    /// Get the target configuration.
    pub fn config(&self) -> &TargetConfig {
        &self.config
    }

    /// Get mutable access to the target configuration.
    pub fn config_mut(&mut self) -> &mut TargetConfig {
        &mut self.config
    }

    /// Evaluate a cfg predicate.
    pub fn evaluate(&self, predicate: &CfgPredicate) -> bool {
        predicate.evaluate(&self.config)
    }

    /// Check if an item with the given attributes should be included.
    ///
    /// Returns `true` if all @cfg attributes on the item evaluate to true,
    /// or if the item has no @cfg attributes.
    ///
    /// **Fail-open on parse failure**: when an `@cfg(...)` predicate
    /// is structurally malformed (e.g. `@cfg(...)` with no args, or
    /// `@cfg(some_macro_invocation())` instead of an identifier /
    /// key-value / `all`/`any`/`not` form), the attribute is silently
    /// ignored and the item is included. This is intentional for
    /// forward-compatibility with future cfg dialect extensions, but
    /// callers that want to surface the failure should use
    /// [`Self::should_include_with_failures`] which returns the list
    /// of unparseable predicates alongside the include decision.
    pub fn should_include(&self, attrs: &[crate::attr::Attribute]) -> bool {
        if attrs.is_empty() {
            return true;
        }
        for attr in attrs {
            if attr.name.as_str() == "cfg" {
                let parsed = match &attr.args {
                    Maybe::Some(args) => match args.first() {
                        Some(first_arg) => parse_cfg_predicate(first_arg),
                        None => Maybe::None,
                    },
                    Maybe::None => Maybe::None,
                };
                if let Maybe::Some(predicate) = parsed
                    && !self.evaluate(&predicate)
                {
                    return false;
                }
            }
        }
        true
    }

    /// Same as [`should_include`] but additionally returns the list
    /// of `@cfg` attributes whose predicate failed to parse. An
    /// empty `Vec` means every cfg attribute on the item parsed
    /// cleanly. Non-empty means at least one cfg was silently
    /// ignored — callers (lints, diagnostics, strict-mode CI gates)
    /// can choose to surface this as a warn or error.
    ///
    /// Architectural note: the include decision still falls through
    /// on parse failure (fail-open) for forward-compatibility. This
    /// method just hands the failures back instead of swallowing
    /// them so observability isn't compromised.
    pub fn should_include_with_failures<'a>(
        &self,
        attrs: &'a [crate::attr::Attribute],
    ) -> (bool, Vec<&'a crate::attr::Attribute>) {
        let mut failures: Vec<&'a crate::attr::Attribute> = Vec::new();
        let mut include = true;
        for attr in attrs {
            if attr.name.as_str() == "cfg" {
                let parsed = match &attr.args {
                    Maybe::Some(args) => match args.first() {
                        Some(first_arg) => parse_cfg_predicate(first_arg),
                        None => Maybe::None,
                    },
                    Maybe::None => Maybe::None,
                };
                match parsed {
                    Maybe::Some(predicate) => {
                        include &= self.evaluate(&predicate);
                    }
                    Maybe::None => {
                        failures.push(attr);
                    }
                }
            }
        }
        (include, failures)
    }

    /// Select declarations only when all their conditions are well formed.
    pub fn checked_attributes(&self, attributes: &[crate::Attribute]) -> Result<bool, crate::Span> {
        let (include, failures) = self.should_include_with_failures(attributes);
        match failures.first() {
            Some(attribute) => Err(attribute.span),
            None => Ok(include),
        }
    }

    /// Filter a list of declarations, keeping only those that pass cfg checks.
    pub fn filter_decls<D: HasAttributes>(&self, decls: Vec<D>) -> Vec<D> {
        decls
            .into_iter()
            .filter(|d| self.should_include(d.attributes()))
            .collect()
    }

    /// Filter items from a module, keeping only those that pass cfg checks.
    ///
    /// This method is specifically designed for processing module items
    /// which are stored in a `List<Item>`.
    pub fn filter_items(&self, items: &List<crate::decl::Item>) -> List<crate::decl::Item> {
        items
            .iter()
            .filter(|item| self.should_include_item(item))
            .cloned()
            .collect()
    }

    /// Check if an individual Item should be included based on its @cfg attributes.
    ///
    /// Walks BOTH the outer `Item.attributes` list AND any inner-decl
    /// attribute list that the parser may have populated instead of
    /// the outer one. Per `verum_fast_parser/src/decl.rs`, type /
    /// function declarations carry their `@cfg` attributes on the
    /// *inner* `TypeDecl.attributes` / `FunctionDecl.attributes`
    /// field, leaving `Item.attributes` empty. An outer-only check
    /// silently bypasses every type-level / function-level @cfg gate
    /// in the stdlib — see #170 / #181 for the audit history.
    pub fn should_include_item(&self, item: &crate::decl::Item) -> bool {
        // Outer-Item.attributes — covers `mount`, `module`, `impl`,
        // `const`, `static` (no inner attribute storage on those).
        if !self.should_include(&item.attributes) {
            return false;
        }
        // Inner-decl attributes for the kinds that store them there.
        match &item.kind {
            crate::decl::ItemKind::Type(td) => self.should_include(&td.attributes),
            crate::decl::ItemKind::Function(f) => self.should_include(&f.attributes),
            _ => true,
        }
    }

    /// Select the same declaration members for code generation and for
    /// archived source evidence. Check malformed gates even after a false one.
    pub fn selected_impl_items<'a>(
        &self,
        declaration: &'a crate::decl::ImplDecl,
    ) -> Result<List<&'a crate::decl::ImplItem>, Span> {
        let mut selected = List::new();
        for item in &declaration.items {
            let attributes: &[crate::attr::Attribute] = match &item.kind {
                crate::decl::ImplItemKind::Function(function) => &function.attributes,
                _ => &[],
            };
            let mut active = true;
            for attribute in item.attributes.iter().chain(attributes) {
                let (include, failures) =
                    self.should_include_with_failures(std::slice::from_ref(attribute));
                if !failures.is_empty() {
                    return Err(attribute.span);
                }
                active &= include;
            }
            if active {
                selected.push(item);
            }
        }
        Ok(selected)
    }
}

impl Default for CfgEvaluator {
    fn default() -> Self {
        Self::new()
    }
}

/// Selection of the sources backing a module, evaluated from declarations.
/// A child can have several conditional declarations; any active declaration
/// makes its backing source available.
#[derive(Debug)]
pub struct SourceModuleSelection {
    pub include: bool,
    pub children: Map<Text, bool>,
}

impl SourceModuleSelection {
    pub fn unrestricted() -> Self {
        Self {
            include: true,
            children: Map::new(),
        }
    }

    pub fn includes_child(&self, name: &str) -> bool {
        self.children.iter().all(|(child, active)| {
            *active
                || (name != child.as_str()
                    && !name
                        .strip_prefix(child.as_str())
                        .is_some_and(|tail| tail.starts_with('.')))
        })
    }

    /// An ancestor's restriction cannot be undone by a child's declaration.
    pub fn intersect(&mut self, inherited: Self) {
        self.include &= inherited.include;
        for (name, active) in inherited.children {
            self.children
                .entry(name)
                .and_modify(|own| *own &= active)
                .or_insert(active);
        }
    }

    pub fn for_child(&self, name: &str) -> Self {
        let prefix = format!("{name}.");
        Self {
            include: self.include && self.includes_child(name),
            children: self
                .children
                .iter()
                .filter_map(|(child, active)| {
                    child
                        .strip_prefix(&prefix)
                        .map(|tail| (Text::from(tail), *active))
                })
                .collect(),
        }
    }
}

impl CfgEvaluator {
    /// Select a source file from its actual header and module attributes.
    /// A cfg attached to a mount or function does not condition the file.
    /// Validate every module predicate, including after an inactive condition.
    pub fn source_module_selection(
        &self,
        module: &crate::Module,
        owner: &str,
    ) -> Result<SourceModuleSelection, crate::Span> {
        let mut selection = SourceModuleSelection::unrestricted();
        selection.include = self.checked_attributes(&module.attributes)?;
        let header = module.file_header_index();
        for (index, item) in module.items.iter().enumerate() {
            let crate::ItemKind::Module(declaration) = &item.kind else {
                continue;
            };
            if declaration.items.is_some() {
                continue;
            }
            let selected = self.checked_attributes(&item.attributes)?;
            if Some(index) == header {
                selection.include &= selected;
            } else {
                let name = declaration.name.name.as_str();
                let relative = name
                    .strip_prefix(owner)
                    .and_then(|tail| tail.strip_prefix('.'))
                    .unwrap_or(name);
                selection
                    .children
                    .entry(Text::from(relative))
                    .and_modify(|active| *active |= selected)
                    .or_insert(selected);
            }
        }
        Ok(selection)
    }
}

/// Trait for types that have attributes (for cfg filtering).
pub trait HasAttributes {
    fn attributes(&self) -> &[crate::attr::Attribute];
}

impl HasAttributes for crate::decl::Item {
    fn attributes(&self) -> &[crate::attr::Attribute] {
        &self.attributes
    }
}

impl HasAttributes for crate::Module {
    fn attributes(&self) -> &[crate::attr::Attribute] {
        &self.attributes
    }
}

// =============================================================================
// DISPLAY IMPLEMENTATIONS
// =============================================================================

impl std::fmt::Display for CfgPredicate {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.kind {
            CfgPredicateKind::Ident(name) => write!(f, "{}", name),
            CfgPredicateKind::KeyValue { key, value } => write!(f, "{} = \"{}\"", key, value),
            CfgPredicateKind::All(predicates) => {
                write!(f, "all(")?;
                for (i, p) in predicates.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}", p)?;
                }
                write!(f, ")")
            }
            CfgPredicateKind::Any(predicates) => {
                write!(f, "any(")?;
                for (i, p) in predicates.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}", p)?;
                }
                write!(f, ")")
            }
            CfgPredicateKind::Not(predicate) => write!(f, "not({})", predicate),
        }
    }
}

impl std::fmt::Display for TargetConfig {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}-{}-{}",
            self.target_arch, self.target_vendor, self.target_os
        )?;
        if !self.target_env.is_empty() {
            write!(f, "-{}", self.target_env)?;
        }
        Ok(())
    }
}

// =============================================================================
// COMMON TARGET CONFIGURATIONS
// =============================================================================

impl TargetConfig {
    /// Linux x86_64 (GNU libc)
    pub fn linux_x86_64() -> Self {
        Self::for_target("x86_64-unknown-linux-gnu")
    }

    /// Linux aarch64 (GNU libc)
    pub fn linux_aarch64() -> Self {
        Self::for_target("aarch64-unknown-linux-gnu")
    }

    /// macOS x86_64
    pub fn macos_x86_64() -> Self {
        Self::for_target("x86_64-apple-darwin")
    }

    /// macOS aarch64 (Apple Silicon)
    pub fn macos_aarch64() -> Self {
        Self::for_target("aarch64-apple-darwin")
    }

    /// Windows x86_64 (MSVC)
    pub fn windows_x86_64() -> Self {
        Self::for_target("x86_64-pc-windows-msvc")
    }

    /// Windows x86_64 (GNU/MinGW)
    pub fn windows_x86_64_gnu() -> Self {
        Self::for_target("x86_64-pc-windows-gnu")
    }

    /// WebAssembly (WASI)
    pub fn wasm32_wasi() -> Self {
        Self::for_target("wasm32-wasi")
    }

    /// WebAssembly (unknown target)
    pub fn wasm32_unknown() -> Self {
        Self::for_target("wasm32-unknown-unknown")
    }

    /// iOS aarch64
    pub fn ios_aarch64() -> Self {
        Self::for_target("aarch64-apple-ios")
    }

    /// Android aarch64
    pub fn android_aarch64() -> Self {
        Self::for_target("aarch64-linux-android")
    }

    // =========================================================================
    // EMBEDDED TARGETS (including <32-bit architectures)
    // =========================================================================

    /// ARM Cortex-M0/M0+ (ARMv6-M, 32-bit, no FPU)
    pub fn thumbv6m_none_eabi() -> Self {
        Self::for_target("thumbv6m-none-eabi")
    }

    /// ARM Cortex-M3 (ARMv7-M, 32-bit, no FPU)
    pub fn thumbv7m_none_eabi() -> Self {
        Self::for_target("thumbv7m-none-eabi")
    }

    /// ARM Cortex-M4/M7 with hardware FPU (ARMv7E-M, 32-bit)
    pub fn thumbv7em_none_eabihf() -> Self {
        Self::for_target("thumbv7em-none-eabihf")
    }

    /// ARM Cortex-M33 (ARMv8-M, 32-bit, TrustZone)
    pub fn thumbv8m_main_none_eabihf() -> Self {
        Self::for_target("thumbv8m.main-none-eabihf")
    }

    /// AVR microcontrollers (8-bit, e.g., ATmega328)
    /// Note: AVR uses 16-bit pointers despite being an 8-bit architecture
    pub fn avr_unknown() -> Self {
        Self {
            debug_assertions: false,
            ..Self::for_target("avr-unknown-none")
        }
    }

    /// MSP430 microcontrollers (16-bit, Texas Instruments)
    pub fn msp430_none_elf() -> Self {
        Self {
            debug_assertions: false,
            ..Self::for_target("msp430-none-elf")
        }
    }

    /// RISC-V 32-bit embedded (no OS, soft-float)
    pub fn riscv32i_unknown_none_elf() -> Self {
        Self::for_target("riscv32i-unknown-none-elf")
    }

    /// RISC-V 32-bit embedded with compressed instructions
    pub fn riscv32imc_unknown_none_elf() -> Self {
        Self::for_target("riscv32imc-unknown-none-elf")
    }

    /// RISC-V 64-bit embedded
    pub fn riscv64gc_unknown_none_elf() -> Self {
        Self::for_target("riscv64gc-unknown-none-elf")
    }

    /// Xtensa ESP32 (32-bit, Espressif)
    pub fn xtensa_esp32_none_elf() -> Self {
        Self {
            debug_assertions: false,
            ..Self::for_target("xtensa-espressif-none-elf")
        }
    }

    /// Generic bare-metal target (no OS) - for custom embedded platforms
    ///
    /// # Arguments
    /// * `arch` - CPU architecture name. Custom architectures default to little-endian.
    /// * `pointer_width` - Pointer width in bits (8, 16, 24, 32, 64)
    pub fn bare_metal(arch: &str, pointer_width: u8) -> Self {
        Self {
            target_arch: Text::from(arch),
            target_os: Text::from("none"),
            target_vendor: Text::from("unknown"),
            target_env: Text::from(""),
            target_family: Text::from(""),
            target_endian: Text::from(match Self::target_layout(arch, "").1 {
                "unknown" => "little",
                endian => endian,
            }),
            target_pointer_width: Text::from(pointer_width.to_string()),
            features: List::new(),
            test: false,
            debug_assertions: false,
            custom: Map::new(),
        }
    }
}

// =============================================================================
// TESTS
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use crate::span::{FileId, Span};

    fn dummy_span() -> Span {
        Span::new(0, 0, FileId::new(0))
    }

    #[test]
    fn test_simple_predicate_unix() {
        let config = TargetConfig::linux_x86_64();
        let pred = CfgPredicate::ident("unix", dummy_span());
        assert!(pred.evaluate(&config));
    }

    #[test]
    fn test_simple_predicate_windows_on_linux() {
        let config = TargetConfig::linux_x86_64();
        let pred = CfgPredicate::ident("windows", dummy_span());
        assert!(!pred.evaluate(&config));
    }

    #[test]
    fn test_key_value_target_os() {
        let config = TargetConfig::macos_aarch64();

        let pred_macos = CfgPredicate::key_value("target_os", "macos", dummy_span());
        assert!(pred_macos.evaluate(&config));

        let pred_linux = CfgPredicate::key_value("target_os", "linux", dummy_span());
        assert!(!pred_linux.evaluate(&config));
    }

    #[test]
    fn test_key_value_target_arch() {
        let config = TargetConfig::linux_x86_64();

        let pred = CfgPredicate::key_value("target_arch", "x86_64", dummy_span());
        assert!(pred.evaluate(&config));

        let pred_arm = CfgPredicate::key_value("target_arch", "aarch64", dummy_span());
        assert!(!pred_arm.evaluate(&config));
    }

    #[test]
    fn test_all_combinator() {
        let config = TargetConfig::linux_x86_64();

        // all(unix, target_arch = "x86_64") should be true
        let pred = CfgPredicate::all(
            vec![
                CfgPredicate::ident("unix", dummy_span()),
                CfgPredicate::key_value("target_arch", "x86_64", dummy_span()),
            ],
            dummy_span(),
        );
        assert!(pred.evaluate(&config));

        // all(unix, target_arch = "aarch64") should be false
        let pred_false = CfgPredicate::all(
            vec![
                CfgPredicate::ident("unix", dummy_span()),
                CfgPredicate::key_value("target_arch", "aarch64", dummy_span()),
            ],
            dummy_span(),
        );
        assert!(!pred_false.evaluate(&config));
    }

    #[test]
    fn test_any_combinator() {
        let config = TargetConfig::linux_x86_64();

        // any(target_os = "linux", target_os = "macos") should be true
        let pred = CfgPredicate::any(
            vec![
                CfgPredicate::key_value("target_os", "linux", dummy_span()),
                CfgPredicate::key_value("target_os", "macos", dummy_span()),
            ],
            dummy_span(),
        );
        assert!(pred.evaluate(&config));

        // any(target_os = "windows", target_os = "freebsd") should be false
        let pred_false = CfgPredicate::any(
            vec![
                CfgPredicate::key_value("target_os", "windows", dummy_span()),
                CfgPredicate::key_value("target_os", "freebsd", dummy_span()),
            ],
            dummy_span(),
        );
        assert!(!pred_false.evaluate(&config));
    }

    #[test]
    fn test_not_combinator() {
        let config = TargetConfig::linux_x86_64();

        // not(windows) should be true on Linux
        let pred = CfgPredicate::not(CfgPredicate::ident("windows", dummy_span()), dummy_span());
        assert!(pred.evaluate(&config));

        // not(unix) should be false on Linux
        let pred_false = CfgPredicate::not(CfgPredicate::ident("unix", dummy_span()), dummy_span());
        assert!(!pred_false.evaluate(&config));
    }

    #[test]
    fn test_nested_combinators() {
        let config = TargetConfig::linux_x86_64();

        // all(not(windows), any(target_arch = "x86_64", target_arch = "aarch64"))
        let pred = CfgPredicate::all(
            vec![
                CfgPredicate::not(CfgPredicate::ident("windows", dummy_span()), dummy_span()),
                CfgPredicate::any(
                    vec![
                        CfgPredicate::key_value("target_arch", "x86_64", dummy_span()),
                        CfgPredicate::key_value("target_arch", "aarch64", dummy_span()),
                    ],
                    dummy_span(),
                ),
            ],
            dummy_span(),
        );
        assert!(pred.evaluate(&config));
    }

    #[test]
    fn test_feature_flag() {
        let mut config = TargetConfig::host();

        let pred = CfgPredicate::key_value("feature", "simd", dummy_span());
        assert!(!pred.evaluate(&config));

        config.enable_feature("simd");
        assert!(pred.evaluate(&config));
    }

    #[test]
    fn test_debug_assertions() {
        let config = TargetConfig::host().with_debug_assertions(true);

        let pred = CfgPredicate::ident("debug_assertions", dummy_span());
        assert!(pred.evaluate(&config));

        let config_release = TargetConfig::host().with_debug_assertions(false);
        assert!(!pred.evaluate(&config_release));
    }

    /// `debug` / `release` are the spelling the LANGUAGE uses —
    /// `core/base/panic.vr` guards its four assertion pairs with
    /// `@cfg(debug)` / `@cfg(not(debug))`, and the conformance specs
    /// under `vcs/specs/L1-core/meta/cfg/` are written against
    /// `debug` / `release`.  `debug_assertions` is a third name for the
    /// same fact.
    ///
    /// Until 2026-08-15 `is_set` knew only the third one.  `debug` fell
    /// through to the custom-flag lookup and was silently false, which
    /// made `@cfg(not(debug))` silently TRUE and kept the EMPTY arm of
    /// every pair: every `debug_assert*` in the prelude did nothing, in
    /// every build mode, `-O0` included (T0750).
    ///
    /// `test_debug_assertions` above passed throughout.  It asked about
    /// the one spelling that worked — a test named for the concept while
    /// covering a single surface of it.
    ///
    /// The unknown-name case is asserted too, because it is the reason
    /// the defect was invisible rather than loud: an unrecognised bare
    /// predicate is not diagnosed, it is quietly false, and so a
    /// misspelling deletes code silently.
    #[test]
    fn test_debug_and_release_follow_debug_assertions() {
        for debug_on in [true, false] {
            let config = TargetConfig::host().with_debug_assertions(debug_on);

            for name in ["debug", "debug_assertions"] {
                assert_eq!(
                    CfgPredicate::ident(name, dummy_span()).evaluate(&config),
                    debug_on,
                    "@cfg({name}) must follow debug_assertions={debug_on}"
                );
            }

            assert_eq!(
                CfgPredicate::ident("release", dummy_span()).evaluate(&config),
                !debug_on,
                "@cfg(release) is the complement of @cfg(debug)"
            );

            assert!(
                !CfgPredicate::ident("no_such_cfg_flag", dummy_span()).evaluate(&config),
                "an unrecognised bare predicate is silently false — the \
                 fallthrough that hid T0750"
            );
        }
    }

    #[test]
    fn test_test_mode() {
        let config = TargetConfig::host().with_test(true);

        let pred = CfgPredicate::ident("test", dummy_span());
        assert!(pred.evaluate(&config));

        let config_no_test = TargetConfig::host().with_test(false);
        assert!(!pred.evaluate(&config_no_test));
    }

    #[test]
    fn test_target_config_from_triple() {
        let config = TargetConfig::for_target("aarch64-apple-darwin");

        assert_eq!(config.target_arch.as_str(), "aarch64");
        assert_eq!(config.target_os.as_str(), "macos");
        assert_eq!(config.target_vendor.as_str(), "apple");
        assert_eq!(config.target_family.as_str(), "unix");
        assert_eq!(config.target_pointer_width.as_str(), "64");
        assert_eq!(config.target_endian.as_str(), "little");
    }

    #[test]
    fn test_windows_target() {
        let config = TargetConfig::windows_x86_64();

        assert_eq!(config.target_os.as_str(), "windows");
        assert_eq!(config.target_family.as_str(), "windows");
        assert!(config.is_set("windows"));
        assert!(!config.is_set("unix"));
    }

    #[test]
    fn test_wasm_target() {
        let config = TargetConfig::wasm32_wasi();

        assert_eq!(config.target_arch.as_str(), "wasm32");
        assert_eq!(config.target_family.as_str(), "wasm");
        assert!(config.is_set("wasm"));
        assert_eq!(config.target_pointer_width.as_str(), "32");
    }

    #[test]
    fn test_cfg_evaluator() {
        let config = TargetConfig::linux_x86_64();
        let evaluator = CfgEvaluator::with_config(config);

        let pred_unix = CfgPredicate::ident("unix", dummy_span());
        assert!(evaluator.evaluate(&pred_unix));

        let pred_windows = CfgPredicate::ident("windows", dummy_span());
        assert!(!evaluator.evaluate(&pred_windows));
    }

    #[test]
    fn test_cfg_predicate_display() {
        let pred = CfgPredicate::all(
            vec![
                CfgPredicate::ident("unix", dummy_span()),
                CfgPredicate::key_value("target_arch", "x86_64", dummy_span()),
            ],
            dummy_span(),
        );

        let display = format!("{}", pred);
        assert_eq!(display, "all(unix, target_arch = \"x86_64\")");
    }

    /// `should_include_with_failures` must:
    ///  1. Return `(true, [])` for items with no `@cfg` attributes.
    ///  2. Return `(true, [&attr])` for a `@cfg(...)` whose
    ///  predicate failed to parse — fail-OPEN include but the
    ///  failed attribute is reported back to the caller.
    ///  3. Return `(false, [])` when a parseable predicate evaluates
    ///  to false.
    /// Pins the contract that observability isn't compromised by
    /// the fail-open include semantic.
    #[test]
    fn test_should_include_with_failures_reports_unparseable() {
        use crate::attr::Attribute;

        let evaluator = CfgEvaluator::with_config(TargetConfig::linux_x86_64());

        // (1) No attrs → include=true, no failures.
        let (incl, fails) = evaluator.should_include_with_failures(&[]);
        assert!(incl);
        assert_eq!(fails.len(), 0);

        // (2) `@cfg` with empty args is malformed — args.first() is
        // None so parse_cfg_predicate isn't even called; the cfg is
        // treated as unparseable. Item still includes, but the
        // failure is reported back.
        let bad_cfg = Attribute::simple(Text::from("cfg"), dummy_span());
        let attrs = vec![bad_cfg];
        let (incl, fails) = evaluator.should_include_with_failures(&attrs);
        assert!(incl, "fail-open semantic: malformed @cfg includes the item",);
        assert_eq!(
            fails.len(),
            1,
            "the failed attribute MUST be returned so callers can warn",
        );
        assert_eq!(fails[0].name.as_str(), "cfg");
    }

    /// Pin the contract that `should_include_item` walks BOTH the
    /// outer `Item.attributes` AND the inner-decl attributes for
    /// type / function declarations. Without this walk, the parser's
    /// inner-decl attribute placement (per `verum_fast_parser`) would
    /// silently bypass every type-level @cfg gate in the stdlib.
    /// See #170 / #181 audit history.
    #[test]
    fn test_should_include_item_walks_inner_typedecl_attrs() {
        use crate::attr::Attribute;
        use crate::decl::{Item, ItemKind, TypeDecl, TypeDeclBody, Visibility};
        use crate::expr::{BinOp, Expr, ExprKind};
        use crate::literal::{Literal, LiteralKind};
        use crate::ty::{Ident, Path, PathSegment};

        let evaluator = CfgEvaluator::with_config(TargetConfig::linux_x86_64());

        // Build `target_os = "windows"` — false on linux host.
        let key_path = Path::new(
            vec![PathSegment::Name(Ident::new(
                Text::from("target_os"),
                dummy_span(),
            ))]
            .into_iter()
            .collect(),
            dummy_span(),
        );
        let key_expr = Expr::new(ExprKind::Path(key_path), dummy_span());
        let val_expr = Expr::new(
            ExprKind::Literal(Literal::new(
                LiteralKind::Text(crate::literal::StringLit::Regular(Text::from("windows"))),
                dummy_span(),
            )),
            dummy_span(),
        );
        let bin = Expr::new(
            ExprKind::Binary {
                left: Box::new(key_expr),
                op: BinOp::Assign,
                right: Box::new(val_expr),
            },
            dummy_span(),
        );
        let cfg_attr = Attribute::new(
            Text::from("cfg"),
            Maybe::Some(vec![bin].into_iter().collect()),
            dummy_span(),
        );

        // Build a type item where the @cfg lives on the *inner*
        // TypeDecl, not on the outer Item — mimicking the parser's
        // actual attribute placement.
        let type_decl = TypeDecl {
            value_params: List::new(),
            visibility: Visibility::Public,
            name: Ident::new(Text::from("WindowsOnlyType"), dummy_span()),
            generics: List::new(),
            attributes: vec![cfg_attr].into_iter().collect(),
            body: TypeDeclBody::Record(List::new()),
            resource_modifier: Maybe::None,
            generic_where_clause: Maybe::None,
            meta_where_clause: Maybe::None,
            span: dummy_span(),
        };
        let item = Item::new(ItemKind::Type(type_decl), dummy_span());

        // `Item.attributes` is empty (parser put cfg on inner TypeDecl).
        // Outer-only check would falsely include this on linux; the
        // upgraded check walks the inner TypeDecl.attributes and
        // correctly returns false.
        assert!(item.attributes.is_empty());
        assert!(
            !evaluator.should_include_item(&item),
            "should_include_item must walk inner TypeDecl.attributes — \
             a `@cfg(target_os = \"windows\")` on the type's inner \
             attribute list must EXCLUDE the item on linux even \
             when Item.attributes is empty",
        );
    }

    #[test]
    fn test_custom_cfg() {
        let mut config = TargetConfig::host();
        config.set_custom("my_option", "enabled");

        assert!(config.is_set("my_option"));
        assert!(config.matches("my_option", "enabled"));
        assert!(!config.matches("my_option", "disabled"));
    }
}
