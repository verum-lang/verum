//! Linker configuration from Verum.toml
//!
//! This module provides comprehensive configuration for the linking phase,
//! supporting all LLD linker options through Verum.toml configuration.
//!
//! ## Configuration Schema
//!
//! ```toml
//! [linker]
//! # Output kind: "executable", "shared", "static", "object"
//! output = "executable"
//!
//! # LTO mode: "none", "thin", "full"
//! lto = "thin"
//!
//! # Use LLVM linker (lld) instead of system linker
//! use_lld = true
//!
//! # Enable position-independent code
//! pic = true
//!
//! # Strip debug symbols
//! strip = false
//!
//! # Keep debug info in output
//! debug_info = true
//!
//! # Static linking (no runtime dependencies)
//! static_link = false
//!
//! # Strip debug symbols only (keep function names)
//! strip_debug_only = false
//!
//! # Entry point symbol name (for executables)
//! entry_point = "main"
//!
//! # Target triple (e.g., "x86_64-unknown-linux-gnu")
//! target = "native"
//!
//! # Library search paths
//! library_paths = ["/usr/local/lib", "vendor/lib"]
//!
//! # Libraries to link (explicit FFI dependencies only — the Verum
//! # runtime itself needs NO libraries; see no-libc-architecture.md)
//! libraries = ["ssl", "crypto"]
//!
//! # Symbols to export (for shared libraries)
//! exports = ["api_init", "api_cleanup"]
//!
//! # Extra linker flags
//! extra_flags = ["-Wl,--as-needed"]
//!
//! # Platform-specific settings
//! [linker.linux]
//! libraries = ["ssl"]
//!
//! [linker.macos]
//! extra_flags = ["-framework", "Security"]
//!
//! [linker.windows]
//! libraries = ["kernel32", "user32"]
//! ```
//!

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
#[cfg(feature = "aot")]
use verum_common::{List, Text};

#[cfg(feature = "aot")]
use crate::phases::linking::{LTOConfig, LinkingConfig, OutputKind};

// V-LLSI no-libc linking configuration
#[cfg(feature = "aot")]
use verum_codegen::link::{NoLibcConfig, Platform};

/// Complete linker configuration from Verum.toml
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LinkerTomlConfig {
    /// Linker settings section
    #[serde(default)]
    pub linker: LinkerSection,
}

/// [linker] section in Verum.toml
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct LinkerSection {
    /// Output type: "executable", "shared", "static", "object"
    #[serde(default = "default_output")]
    pub output: String,

    /// LTO mode: "none", "thin", "full"
    #[serde(default = "default_lto")]
    pub lto: String,

    /// Use LLVM linker (lld) instead of system linker
    #[serde(default = "default_use_lld")]
    pub use_lld: bool,

    /// Enable position-independent code
    #[serde(default = "default_pic")]
    pub pic: bool,

    /// Strip all debug symbols from output
    #[serde(default)]
    pub strip: bool,

    /// Include debug info in output
    #[serde(default = "default_debug_info")]
    pub debug_info: bool,

    /// Enable static linking (no runtime dependencies)
    #[serde(default)]
    pub static_link: bool,

    /// Strip debug symbols only (keep function names for stack traces)
    #[serde(default)]
    pub strip_debug_only: bool,

    /// Optional entry symbol. Board firmware defaults to the linker script ENTRY.
    #[serde(default)]
    pub entry_point: Option<String>,

    /// Board memory map, relative to Verum.toml unless absolute.
    #[serde(default)]
    pub linker_script: Option<PathBuf>,

    /// Target-native relocatable board reset code.
    #[serde(default)]
    pub startup_object: Option<PathBuf>,

    /// Target triple (e.g., "x86_64-unknown-linux-gnu", "native" for host)
    #[serde(default)]
    pub target: Option<String>,

    /// Library search paths
    #[serde(default)]
    pub library_paths: Vec<String>,

    /// Libraries to link
    #[serde(default)]
    pub libraries: Vec<String>,

    /// Symbols to export (for shared libraries)
    #[serde(default)]
    pub exports: Vec<String>,

    /// Extra linker flags passed directly to the linker
    #[serde(default)]
    pub extra_flags: Vec<String>,

    /// Linux-specific settings
    #[serde(default)]
    pub linux: Option<PlatformLinkerSection>,

    /// macOS-specific settings
    #[serde(default)]
    pub macos: Option<PlatformLinkerSection>,

    /// Windows-specific settings
    #[serde(default)]
    pub windows: Option<PlatformLinkerSection>,
}

/// Platform-specific linker settings
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct PlatformLinkerSection {
    /// Additional library search paths for this platform
    #[serde(default)]
    pub library_paths: Vec<String>,

    /// Additional libraries to link for this platform
    #[serde(default)]
    pub libraries: Vec<String>,

    /// Additional symbols to export for this platform
    #[serde(default)]
    pub exports: Vec<String>,

    /// Additional linker flags for this platform
    #[serde(default)]
    pub extra_flags: Vec<String>,
}

// =============================================================================
// Default Values
// =============================================================================

fn default_output() -> String {
    "executable".to_string()
}

fn default_lto() -> String {
    "none".to_string()
}

fn default_use_lld() -> bool {
    true
}

fn default_pic() -> bool {
    true
}

fn default_debug_info() -> bool {
    true
}

// =============================================================================
// Default Implementations
// =============================================================================

impl Default for LinkerSection {
    fn default() -> Self {
        Self {
            output: default_output(),
            lto: default_lto(),
            use_lld: default_use_lld(),
            pic: default_pic(),
            strip: false,
            debug_info: default_debug_info(),
            static_link: false,
            strip_debug_only: false,
            entry_point: None,
            linker_script: None,
            startup_object: None,
            target: None,
            library_paths: Vec::new(),
            // Target ABI libraries are owned by NoLibcConfig, never by the host.
            libraries: Vec::new(),
            exports: Vec::new(),
            extra_flags: Vec::new(),
            linux: None,
            macos: None,
            windows: None,
        }
    }
}

impl Default for LinkerTomlConfig {
    fn default() -> Self {
        Self {
            linker: LinkerSection::default(),
        }
    }
}

// =============================================================================
// Parsing Methods
// =============================================================================

impl LinkerTomlConfig {
    /// Load from Verum.toml file
    pub fn load_from_file<P: AsRef<Path>>(path: P) -> Result<Self> {
        let content = std::fs::read_to_string(path.as_ref())
            .with_context(|| format!("Failed to read {}", path.as_ref().display()))?;

        let config: LinkerTomlConfig = toml::from_str(&content)
            .with_context(|| format!("Failed to parse {}", path.as_ref().display()))?;

        Ok(config)
    }

    /// Load from current directory (looks for Verum.toml)
    pub fn load() -> Result<Self> {
        let path = PathBuf::from("Verum.toml");
        if path.exists() {
            Self::load_from_file(path)
        } else {
            Ok(Self::default())
        }
    }

    /// Load from string content
    pub fn from_str(content: &str) -> Result<Self> {
        let config: LinkerTomlConfig =
            toml::from_str(content).with_context(|| "Failed to parse TOML content")?;
        Ok(config)
    }

    /// Convert to LinkingConfig for use in the compilation pipeline
    #[cfg(feature = "aot")]
    pub fn to_linking_config(&self, output_path: PathBuf) -> Result<LinkingConfig> {
        let section = &self.linker;

        // Parse output kind
        let output_kind = parse_output_kind(&section.output)?;

        // Parse LTO config
        let lto = parse_lto_config(&section.lto)?;

        // Parse target triple
        if section.target.as_ref().is_some_and(|triple| triple.trim().is_empty()) {
            anyhow::bail!("[linker].target must be a nonempty triple or 'native'");
        }
        for (field, value) in [
            ("linker_script", section.linker_script.as_deref()),
            ("startup_object", section.startup_object.as_deref()),
        ] {
            if value.is_some_and(|path| path.as_os_str().to_string_lossy().trim().is_empty()) {
                anyhow::bail!("[linker].{field} must name a nonempty file path");
            }
        }
        if section.entry_point.as_deref().is_some_and(|entry| entry.trim().is_empty()) {
            anyhow::bail!("[linker].entry_point cannot be blank. Omit it to use the default entry");
        }
        let target_triple = section.target.as_ref().and_then(|t| {
            if t == "native" {
                None
            } else {
                Some(Text::from(t.as_str()))
            }
        });

        let platform = match target_triple.as_ref() {
            Some(triple) => Platform::for_target(triple.as_str())?,
            None => Platform::host(),
        };
        if (section.startup_object.is_some() || section.linker_script.is_some())
            && platform != Platform::Embedded
        {
            anyhow::bail!("Board inputs in [linker] require a bare-metal --target or [llvm].target_triple");
        }
        let entry_point = match output_kind {
            OutputKind::Executable => section.entry_point.as_deref().map(Text::from)
                .or_else(|| (platform != Platform::Embedded).then(|| Text::from("main"))),
            _ => None,
        };
        let (library_paths, libraries, exports, extra_flags) =
            self.merge_platform_settings(section, platform);

        Ok(LinkingConfig {
            output_kind,
            lto,
            use_llvm_linker: section.use_lld,
            pic: section.pic,
            strip: section.strip,
            extra_flags,
            output_path,
            library_paths,
            libraries,
            exported_symbols: exports,
            entry_point,
            linker_script: section.linker_script.clone(),
            startup_object: section.startup_object.clone(),
            debug_info: section.debug_info,
            target_triple,
            static_link: section.static_link,
            strip_debug_only: section.strip_debug_only,
            // V-LLSI: Always use no-libc linking for self-contained binaries
            no_libc_config: Some(NoLibcConfig::for_platform(platform)),
        })
    }

    /// Merge base settings with platform-specific settings
    #[cfg(feature = "aot")]
    fn merge_platform_settings(
        &self,
        section: &LinkerSection,
        platform: Platform,
    ) -> (List<PathBuf>, List<Text>, List<Text>, List<Text>) {
        let mut library_paths: Vec<PathBuf> =
            section.library_paths.iter().map(PathBuf::from).collect();
        let mut libraries: Vec<Text> = section
            .libraries
            .iter()
            .map(|s| Text::from(s.as_str()))
            .collect();
        let mut exports: Vec<Text> = section
            .exports
            .iter()
            .map(|s| Text::from(s.as_str()))
            .collect();
        let mut extra_flags: Vec<Text> = section
            .extra_flags
            .iter()
            .map(|s| Text::from(s.as_str()))
            .collect();

        let platform_settings = match platform {
            Platform::Linux => section.linux.as_ref(),
            Platform::MacOS => section.macos.as_ref(),
            Platform::Windows => section.windows.as_ref(),
            _ => None,
        };

        if let Some(ps) = platform_settings {
            library_paths.extend(ps.library_paths.iter().map(PathBuf::from));
            libraries.extend(ps.libraries.iter().map(|s| Text::from(s.as_str())));
            exports.extend(ps.exports.iter().map(|s| Text::from(s.as_str())));
            extra_flags.extend(ps.extra_flags.iter().map(|s| Text::from(s.as_str())));
        }

        (
            List::from(library_paths),
            List::from(libraries),
            List::from(exports),
            List::from(extra_flags),
        )
    }
}

// =============================================================================
// Helper Functions
// =============================================================================

/// Parse output kind from string
#[cfg(feature = "aot")]
fn parse_output_kind(s: &str) -> Result<OutputKind> {
    match s.to_lowercase().as_str() {
        "executable" | "exe" | "bin" => Ok(OutputKind::Executable),
        "shared" | "dylib" | "so" | "dll" | "shared_library" | "dynamic" => {
            Ok(OutputKind::SharedLibrary)
        }
        "static" | "lib" | "a" | "static_library" | "archive" => Ok(OutputKind::StaticLibrary),
        "object" | "obj" | "o" => Ok(OutputKind::ObjectFile),
        _ => anyhow::bail!(
            "Invalid output kind '{}'. Expected: executable, shared, static, or object",
            s
        ),
    }
}

/// Parse LTO config from string
#[cfg(feature = "aot")]
fn parse_lto_config(s: &str) -> Result<LTOConfig> {
    match s.to_lowercase().as_str() {
        "none" | "off" | "false" | "0" => Ok(LTOConfig::None),
        "thin" | "thinlto" => Ok(LTOConfig::Thin),
        "full" | "lto" | "true" | "1" => Ok(LTOConfig::Full),
        _ => anyhow::bail!("Invalid LTO mode '{}'. Expected: none, thin, or full", s),
    }
}

// =============================================================================
// Profile-Based Configuration
// =============================================================================

/// Build profile configuration from Verum.toml
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProfileConfig {
    /// Profile-specific linker settings
    #[serde(default)]
    pub linker: LinkerSection,
}

impl Default for ProfileConfig {
    fn default() -> Self {
        Self {
            linker: LinkerSection::default(),
        }
    }
}

/// Complete project configuration from Verum.toml
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ProjectConfig {
    /// Cog metadata
    #[serde(default, rename = "cog")]
    pub cog: CogSection,

    /// Default linker settings
    #[serde(default)]
    pub linker: LinkerSection,

    /// Dev profile settings
    #[serde(default, rename = "profile.dev")]
    pub profile_dev: Option<ProfileConfig>,

    /// Release profile settings
    #[serde(default, rename = "profile.release")]
    pub profile_release: Option<ProfileConfig>,

    /// Custom profiles
    #[serde(default)]
    pub profile: std::collections::HashMap<String, ProfileConfig>,
}

/// [cog] section in Verum.toml
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct CogSection {
    /// Cog name
    #[serde(default)]
    pub name: String,

    /// Cog version
    #[serde(default)]
    pub version: String,

    /// Cog authors
    #[serde(default)]
    pub authors: Vec<String>,

    /// Cog description
    #[serde(default)]
    pub description: String,
}

impl Default for ProjectConfig {
    fn default() -> Self {
        Self {
            cog: CogSection::default(),
            linker: LinkerSection::default(),
            profile_dev: None,
            profile_release: None,
            profile: std::collections::HashMap::new(),
        }
    }
}

impl ProjectConfig {
    /// Load from Verum.toml file
    pub fn load_from_file<P: AsRef<Path>>(path: P) -> Result<Self> {
        let content = std::fs::read_to_string(path.as_ref())
            .with_context(|| format!("Failed to read {}", path.as_ref().display()))?;

        let config: ProjectConfig = toml::from_str(&content)
            .with_context(|| format!("Failed to parse {}", path.as_ref().display()))?;

        Ok(config)
    }

    /// Load from current directory (looks for Verum.toml)
    pub fn load() -> Result<Self> {
        let path = PathBuf::from("Verum.toml");
        if path.exists() {
            Self::load_from_file(path)
        } else {
            Ok(Self::default())
        }
    }

    /// Get linker configuration for a specific profile
    pub fn linker_config_for_profile(&self, profile: &str) -> LinkerSection {
        // First check named profiles
        if let Some(profile_config) = self.profile.get(profile) {
            return merge_linker_sections(&self.linker, &profile_config.linker);
        }

        // Check dev/release shortcuts
        match profile {
            "dev" | "debug" => {
                if let Some(ref dev) = self.profile_dev {
                    return merge_linker_sections(&self.linker, &dev.linker);
                }
            }
            "release" | "prod" => {
                if let Some(ref release) = self.profile_release {
                    return merge_linker_sections(&self.linker, &release.linker);
                }
            }
            _ => {}
        }

        // Fall back to default linker settings
        self.linker.clone()
    }

    /// Select profile flags using the target already chosen for cfg and codegen.
    /// A linker-only setting cannot retarget the generated object.
    #[cfg(feature = "aot")]
    pub fn linker_for_codegen(&self, profile: &str, target: Option<&str>) -> Result<LinkingConfig> {
        use verum_codegen::llvm::verum_llvm::targets::{TargetMachine, TargetTriple};

        let mut linker = self.linker_config_for_profile(profile);
        if let Some(triple) = target {
            linker.target = Some(triple.to_owned());
        }
        let config = LinkerTomlConfig { linker }.to_linking_config(PathBuf::new())?;
        if target.is_none()
            && let Some(requested) = &config.target_triple
        {
            let host = TargetMachine::normalize_triple(&TargetMachine::get_default_triple());
            let selected =
                TargetMachine::normalize_triple(&TargetTriple::create(requested.as_str()));
            if selected.as_str() != host.as_str() {
                anyhow::bail!(
                    "[linker].target requests {}, but LLVM is generating objects for {}. \
                     Use --target {} or set [llvm].target_triple to select the compilation target.",
                    requested,
                    host.as_str().to_string_lossy(),
                    requested,
                );
            }
        }
        Ok(config)
    }

    /// Convert to LinkingConfig for a specific profile and output path
    #[cfg(feature = "aot")]
    pub fn to_linking_config(&self, profile: &str, output_path: PathBuf) -> Result<LinkingConfig> {
        let section = self.linker_config_for_profile(profile);
        let toml_config = LinkerTomlConfig { linker: section };
        toml_config.to_linking_config(output_path)
    }
}

/// Merge two linker sections, with profile settings overriding base settings
fn merge_linker_sections(base: &LinkerSection, profile: &LinkerSection) -> LinkerSection {
    // For string fields, use profile if non-default, otherwise base
    let output = if profile.output != default_output() {
        profile.output.clone()
    } else {
        base.output.clone()
    };

    let lto = if profile.lto != default_lto() {
        profile.lto.clone()
    } else {
        base.lto.clone()
    };

    // Merge lists (profile adds to base)
    let mut library_paths = base.library_paths.clone();
    library_paths.extend(profile.library_paths.clone());

    let mut libraries = base.libraries.clone();
    libraries.extend(profile.libraries.clone());

    let mut exports = base.exports.clone();
    exports.extend(profile.exports.clone());

    let mut extra_flags = base.extra_flags.clone();
    extra_flags.extend(profile.extra_flags.clone());

    LinkerSection {
        output,
        lto,
        use_lld: profile.use_lld && base.use_lld,
        pic: profile.pic || base.pic,
        strip: profile.strip || base.strip,
        debug_info: profile.debug_info && base.debug_info,
        static_link: profile.static_link || base.static_link,
        strip_debug_only: profile.strip_debug_only || base.strip_debug_only,
        entry_point: profile
            .entry_point
            .clone()
            .or_else(|| base.entry_point.clone()),
        linker_script: profile.linker_script.clone().or_else(|| base.linker_script.clone()),
        startup_object: profile.startup_object.clone().or_else(|| base.startup_object.clone()),
        target: profile.target.clone().or_else(|| base.target.clone()),
        library_paths,
        libraries,
        exports,
        extra_flags,
        linux: merge_platform_sections(&base.linux, &profile.linux),
        macos: merge_platform_sections(&base.macos, &profile.macos),
        windows: merge_platform_sections(&base.windows, &profile.windows),
    }
}

/// Merge platform sections
fn merge_platform_sections(
    base: &Option<PlatformLinkerSection>,
    profile: &Option<PlatformLinkerSection>,
) -> Option<PlatformLinkerSection> {
    match (base, profile) {
        (None, None) => None,
        (Some(b), None) => Some(b.clone()),
        (None, Some(p)) => Some(p.clone()),
        (Some(b), Some(p)) => {
            let mut library_paths = b.library_paths.clone();
            library_paths.extend(p.library_paths.clone());

            let mut libraries = b.libraries.clone();
            libraries.extend(p.libraries.clone());

            let mut exports = b.exports.clone();
            exports.extend(p.exports.clone());

            let mut extra_flags = b.extra_flags.clone();
            extra_flags.extend(p.extra_flags.clone());

            Some(PlatformLinkerSection {
                library_paths,
                libraries,
                exports,
                extra_flags,
            })
        }
    }
}

// =============================================================================
// Tests
// =============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_default_config() {
        let config = LinkerTomlConfig::default();
        assert_eq!(config.linker.output, "executable");
        assert_eq!(config.linker.lto, "none");
        assert!(config.linker.use_lld);
        assert!(config.linker.pic);
        assert!(!config.linker.strip);
        assert!(config.linker.debug_info);
    }

    #[cfg(feature = "aot")]
    #[test]
    fn test_parse_output_kind() {
        assert_eq!(
            parse_output_kind("executable").unwrap(),
            OutputKind::Executable
        );
        assert_eq!(parse_output_kind("exe").unwrap(), OutputKind::Executable);
        assert_eq!(
            parse_output_kind("shared").unwrap(),
            OutputKind::SharedLibrary
        );
        assert_eq!(
            parse_output_kind("dylib").unwrap(),
            OutputKind::SharedLibrary
        );
        assert_eq!(
            parse_output_kind("static").unwrap(),
            OutputKind::StaticLibrary
        );
        assert_eq!(parse_output_kind("object").unwrap(), OutputKind::ObjectFile);
        assert!(parse_output_kind("invalid").is_err());
    }

    #[cfg(feature = "aot")]
    #[test]
    fn test_parse_lto_config() {
        assert_eq!(parse_lto_config("none").unwrap(), LTOConfig::None);
        assert_eq!(parse_lto_config("thin").unwrap(), LTOConfig::Thin);
        assert_eq!(parse_lto_config("full").unwrap(), LTOConfig::Full);
        assert_eq!(parse_lto_config("off").unwrap(), LTOConfig::None);
        assert!(parse_lto_config("invalid").is_err());
    }

    #[test]
    fn test_parse_basic_toml() {
        let toml_str = r#"
[linker]
output = "executable"
lto = "full"
use_lld = true
pic = true
strip = false
debug_info = true
static_link = false
entry_point = "main"
libraries = ["pthread", "m"]
extra_flags = ["-Wl,--as-needed"]
"#;

        let config: LinkerTomlConfig = toml::from_str(toml_str).unwrap();
        assert_eq!(config.linker.output, "executable");
        assert_eq!(config.linker.lto, "full");
        assert!(config.linker.use_lld);
        assert!(config.linker.pic);
        assert!(!config.linker.strip);
        assert!(config.linker.debug_info);
        assert_eq!(config.linker.libraries, vec!["pthread", "m"]);
        assert_eq!(config.linker.extra_flags, vec!["-Wl,--as-needed"]);
    }

    #[test]
    fn test_parse_platform_specific() {
        let toml_str = r#"
[linker]
output = "shared"
libraries = ["common"]

[linker.linux]
libraries = ["rt", "pthread"]
extra_flags = ["-Wl,-soname,libtest.so"]

[linker.macos]
extra_flags = ["-framework", "CoreFoundation"]

[linker.windows]
libraries = ["kernel32", "user32"]
"#;

        let config: LinkerTomlConfig = toml::from_str(toml_str).unwrap();
        assert_eq!(config.linker.output, "shared");
        assert_eq!(config.linker.libraries, vec!["common"]);

        let linux = config.linker.linux.as_ref().unwrap();
        assert_eq!(linux.libraries, vec!["rt", "pthread"]);

        let macos = config.linker.macos.as_ref().unwrap();
        assert_eq!(macos.extra_flags, vec!["-framework", "CoreFoundation"]);

        let windows = config.linker.windows.as_ref().unwrap();
        assert_eq!(windows.libraries, vec!["kernel32", "user32"]);
    }

    #[cfg(feature = "aot")]
    #[test]
    fn test_to_linking_config() {
        let toml_str = r#"
[linker]
output = "executable"
lto = "thin"
use_lld = true
libraries = ["pthread", "m"]
"#;

        let config: LinkerTomlConfig = toml::from_str(toml_str).unwrap();
        let linking_config = config.to_linking_config(PathBuf::from("output")).unwrap();

        assert_eq!(linking_config.output_kind, OutputKind::Executable);
        assert_eq!(linking_config.lto, LTOConfig::Thin);
        assert!(linking_config.use_llvm_linker);
    }

    #[test]
    fn test_project_config_profiles() {
        let toml_str = r#"
[cog]
name = "test_app"
version = "0.1.0"

[linker]
output = "executable"
lto = "none"
debug_info = true

[profile.release.linker]
lto = "full"
strip = true
debug_info = false
"#;

        let config: ProjectConfig = toml::from_str(toml_str).unwrap();
        assert_eq!(config.cog.name, "test_app");

        // Dev profile should inherit base settings
        let dev_linker = config.linker_config_for_profile("dev");
        assert_eq!(dev_linker.lto, "none");
        assert!(dev_linker.debug_info);
        assert!(!dev_linker.strip);

        // Release profile should override
        let release_linker = config.linker_config_for_profile("release");
        assert_eq!(release_linker.lto, "full");
        assert!(!release_linker.debug_info);
        assert!(release_linker.strip);
    }

    #[cfg(feature = "aot")]
    #[test]
    fn test_shared_library_config() {
        let toml_str = r#"
[linker]
output = "shared"
pic = true
exports = ["api_init", "api_process", "api_cleanup"]
"#;

        let config: LinkerTomlConfig = toml::from_str(toml_str).unwrap();
        let linking_config = config
            .to_linking_config(PathBuf::from("libtest.so"))
            .unwrap();

        assert_eq!(linking_config.output_kind, OutputKind::SharedLibrary);
        assert!(linking_config.pic);
        assert_eq!(linking_config.exported_symbols.len(), 3);
        assert!(linking_config.entry_point.is_none()); // No entry point for shared libs
    }

    #[cfg(feature = "aot")]
    #[test]
    fn test_static_library_config() {
        let toml_str = r#"
[linker]
output = "static"
"#;

        let config: LinkerTomlConfig = toml::from_str(toml_str).unwrap();
        let linking_config = config
            .to_linking_config(PathBuf::from("libtest.a"))
            .unwrap();

        assert_eq!(linking_config.output_kind, OutputKind::StaticLibrary);
        assert!(linking_config.entry_point.is_none());
    }
}
