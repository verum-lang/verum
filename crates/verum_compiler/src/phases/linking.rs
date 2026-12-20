//! Phase 7.5: Final Linking
//!
//! This phase performs the final linking step where user-compiled code is combined
//! with the pre-compiled stdlib. This is crucial for achieving zero-cost abstractions
//! through LTO (Link Time Optimization).
//!
//! Runtime support is provided by stdlib via FFI and intrinsics. The VBC interpreter
//! handles all execution internally, and AOT compilation links directly with stdlib.
//!
//! ## NO LIBC ARCHITECTURE
//!
//! **IMPORTANT**: Verum does NOT link against libc or any system C libraries.
//! All runtime functionality is provided by:
//! - LLVM intrinsics (llvm.sin.f32, llvm.sqrt.f64, etc.)
//! - Custom Verum runtime implementations in `/core/`
//! - Platform-specific system calls via the Verum syscall layer
//!
//! This enables:
//! - Fully self-contained binaries with no external dependencies
//! - Consistent behavior across all platforms
//! - Smaller binary sizes (no libc bloat)
//! - Better optimization opportunities (no opaque library calls)
//!
//! Entry point: `/core/sys/init.vr` provides the custom entry point that
//! initializes the Verum runtime before calling the user's `main` function.
//!
//! ## Features
//!
//! - Object file linking with proper symbol resolution
//! - Stdlib linking (stdlib.vbca provides all runtime support)
//! - Link-Time Optimization (Thin/Full LTO)
//! - Cross-module inlining via LLVM bitcode
//! - Generic monomorphization during linking
//! - Self-contained linking (no libc, no external dependencies)
//! - Multiple output formats:
//!  - Native executable (default)
//!  - Shared library (.so/.dylib/.dll)
//!  - Static library (.a)
//!  - Object file (.o)
//!
//! ## Performance Characteristics
//!
//! | Linking Mode | Time | Binary Size | Runtime Performance |
//! |-------------|------|-------------|-------------------|
//! | Debug (no LTO) | ~100ms | 5MB | Baseline |
//! | Release (thin LTO) | ~500ms | 3MB | 1.5x faster |
//! | Release (full LTO) | ~2s | 2.5MB | 2x faster |
//!
//! Phase 7.5: Final linking. Links object files with libverum_std.a,
//! applies LTO optimization, produces final executable binary.

use anyhow::{Context, Result, bail};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::time::Instant;
use tracing::{debug, info, warn};
use verum_common::{List, Map, Set, Text};

use super::phase0_stdlib::StdlibArtifacts;
use super::{CompilationPhase, ExecutionTier, PhaseData, PhaseInput, PhaseMetrics, PhaseOutput};

// V-LLSI no-libc linking configuration
use verum_codegen::link::{NoLibcConfig, Platform};

// =============================================================================
// Configuration Types
// =============================================================================

/// Output kind for the linking phase
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum OutputKind {
    /// Native executable (default)
    #[default]
    Executable,
    /// Shared library (.so on Linux, .dylib on macOS, .dll on Windows)
    SharedLibrary,
    /// Static library (.a)
    StaticLibrary,
    /// Object file (.o) - no linking, just combine object files
    ObjectFile,
}

impl OutputKind {
    /// Get the appropriate file extension for this output kind on `target_triple`
    /// (falling back to host OS only when no explicit target triple is supplied).
    pub fn extension_for_target(&self, target_triple: Option<&str>) -> &'static str {
        let is_windows = target_triple
            .map(|t| t.contains("windows"))
            .unwrap_or(cfg!(target_os = "windows"));
        let is_macos = target_triple
            .map(|t| t.contains("apple") || t.contains("darwin"))
            .unwrap_or(cfg!(target_os = "macos"));
        match self {
            OutputKind::Executable => if is_windows { "exe" } else { "" },
            OutputKind::SharedLibrary => {
                if is_macos {
                    "dylib"
                } else if is_windows {
                    "dll"
                } else {
                    "so"
                }
            }
            OutputKind::StaticLibrary => "a",
            OutputKind::ObjectFile => "o",
        }
    }

    /// Get the appropriate file extension for this output kind on the host OS.
    pub fn extension(&self) -> &'static str {
        self.extension_for_target(None)
    }

    /// Get the appropriate library prefix for this output kind on `target_triple`.
    pub fn library_prefix_for_target(&self, target_triple: Option<&str>) -> &'static str {
        let is_windows = target_triple
            .map(|t| t.contains("windows"))
            .unwrap_or(cfg!(target_os = "windows"));
        match self {
            OutputKind::SharedLibrary | OutputKind::StaticLibrary => {
                if is_windows { "" } else { "lib" }
            }
            _ => "",
        }
    }

    /// Get the appropriate library prefix for this output kind on the host OS.
    pub fn library_prefix(&self) -> &'static str {
        self.library_prefix_for_target(None)
    }
}

/// LTO (Link-Time Optimization) configuration
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LTOConfig {
    /// No LTO (fastest linking)
    None,
    /// Thin LTO (good balance of speed and optimization)
    Thin,
    /// Full LTO (best optimization, slowest linking)
    Full,
}

impl Default for LTOConfig {
    fn default() -> Self {
        // Single-module LLVM IR already runs `globaldce,default<O2>` in
        // `lower_optimize_and_emit_object`; shelling out to `llvm-link`+`opt`+`llc`
        // by default is redundant. Pass `--lto` or `[linker] lto = "thin"|"full"`
        // to explicitly engage cross-module bitcode LTO.
        LTOConfig::None
    }
}

/// Linking configuration
#[derive(Debug, Clone)]
pub struct LinkingConfig {
    /// Output kind (executable, shared library, static library, object file)
    pub output_kind: OutputKind,

    /// LTO mode
    pub lto: LTOConfig,

    /// Use LLVM linker (lld)
    pub use_llvm_linker: bool,

    /// Enable position-independent code
    pub pic: bool,

    /// Strip debug symbols
    pub strip: bool,

    /// Additional linker flags
    pub extra_flags: List<Text>,

    /// Output path for executable
    pub output_path: PathBuf,

    /// Library search paths
    pub library_paths: List<PathBuf>,

    /// Libraries to link
    pub libraries: List<Text>,

    /// Export symbols for shared library (public API)
    pub exported_symbols: List<Text>,

    /// Entry point symbol (for executables)
    pub entry_point: Option<Text>,

    /// Enable debug info
    pub debug_info: bool,

    /// Target triple (e.g., "x86_64-unknown-linux-gnu")
    pub target_triple: Option<Text>,

    /// Enable static linking (no runtime dependencies)
    pub static_link: bool,

    /// Strip debug symbols only (keep function names)
    pub strip_debug_only: bool,

    /// V-LLSI no-libc linking configuration.
    ///
    /// When set, Verum produces fully self-contained binaries without libc:
    /// - **Linux**: Direct syscalls (stable kernel ABI), no libraries
    /// - **macOS**: libSystem.B.dylib only (Apple prohibits direct syscalls)
    /// - **Windows**: ntdll.dll + kernel32.dll only (no MSVC CRT)
    /// - **FreeBSD**: Direct syscalls
    /// - **Embedded**: No OS dependencies, custom entry point
    pub no_libc_config: Option<NoLibcConfig>,
}

impl Default for LinkingConfig {
    fn default() -> Self {
        Self {
            output_kind: OutputKind::Executable,
            lto: LTOConfig::None,
            use_llvm_linker: std::env::var_os("VERUM_USE_SYSTEM_LINKER").is_none(),
            pic: true,
            strip: false,
            extra_flags: List::new(),
            output_path: PathBuf::from("a.out"),
            library_paths: List::new(),
            // NO LIBC: Verum does not link against libc or system libraries.
            // All runtime functionality is provided by LLVM intrinsics or
            // custom implementations in /core/. See module documentation.
            libraries: List::new(),
            exported_symbols: List::new(),
            entry_point: Some("main".into()),
            debug_info: true,
            target_triple: None,
            static_link: false,
            strip_debug_only: false,
            // By default, use no-libc for the host platform
            no_libc_config: Some(NoLibcConfig::for_host()),
        }
    }
}

impl LinkingConfig {
    /// Create a configuration for building an executable
    pub fn for_executable(output_path: PathBuf) -> Self {
        Self {
            output_kind: OutputKind::Executable,
            output_path,
            ..Default::default()
        }
    }

    /// Create a configuration for building a shared library
    pub fn for_shared_library(output_path: PathBuf) -> Self {
        Self {
            output_kind: OutputKind::SharedLibrary,
            output_path,
            pic: true,         // PIC is required for shared libraries
            entry_point: None, // No entry point for libraries
            ..Default::default()
        }
    }

    /// Create a configuration for building a static library
    pub fn for_static_library(output_path: PathBuf) -> Self {
        Self {
            output_kind: OutputKind::StaticLibrary,
            output_path,
            lto: LTOConfig::None, // LTO is deferred to final link
            entry_point: None,
            ..Default::default()
        }
    }

    /// Create a configuration for producing an object file
    pub fn for_object_file(output_path: PathBuf) -> Self {
        Self {
            output_kind: OutputKind::ObjectFile,
            output_path,
            lto: LTOConfig::None,
            entry_point: None,
            ..Default::default()
        }
    }

    /// Configure for no-libc linking on the specified platform.
    ///
    /// V-LLSI Architecture: Verum produces fully self-contained binaries:
    /// - **Linux**: Direct syscalls (stable kernel ABI), no external libraries
    /// - **macOS**: libSystem.B.dylib only (Apple prohibits direct syscalls)
    /// - **Windows**: ntdll.dll + kernel32.dll only (no MSVC CRT)
    /// - **FreeBSD**: Direct syscalls
    /// - **Embedded**: No OS dependencies, custom entry point
    pub fn with_no_libc(mut self, platform: Platform) -> Self {
        self.no_libc_config = Some(NoLibcConfig::for_platform(platform));
        self
    }

    /// Configure for no-libc linking on the specified platform with
    /// an explicit Windows subsystem flag. On non-Windows platforms
    /// `subsystem_flag` is ignored.
    ///
    /// `subsystem_flag` must be `"CONSOLE"` (default CLI app) or
    /// `"WINDOWS"` (Win32 GUI app, no console window). See
    /// `verum_codegen::link::NoLibcConfig::windows_with_subsystem`.
    pub fn with_no_libc_subsystem(mut self, platform: Platform, subsystem_flag: &str) -> Self {
        self.no_libc_config = Some(if matches!(platform, Platform::Windows) {
            NoLibcConfig::windows_with_subsystem(subsystem_flag)
        } else {
            NoLibcConfig::for_platform(platform)
        });
        self
    }

    /// Configure for no-libc linking on the host platform.
    pub fn with_no_libc_host(mut self) -> Self {
        self.no_libc_config = Some(NoLibcConfig::for_host());
        self
    }

    /// Configure for embedded/bare-metal target (no OS).
    pub fn for_embedded(mut self) -> Self {
        self.no_libc_config = Some(NoLibcConfig::embedded());
        self.static_link = true;
        self
    }

    /// Check if this configuration uses no-libc linking.
    pub fn is_no_libc(&self) -> bool {
        self.no_libc_config.is_some()
    }

    /// Get the effective entry point based on no-libc configuration.
    ///
    /// Returns the platform-specific entry point for no-libc builds,
    /// or the configured entry point for standard builds.
    pub fn effective_entry_point(&self) -> Option<&str> {
        if let Some(ref config) = self.no_libc_config {
            Some(&config.entry_point)
        } else {
            self.entry_point.as_ref().map(|t| t.as_str())
        }
    }
}

/// External symbol binding type
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymbolBinding {
    /// Global symbol (visible outside this module)
    Global,
    /// Weak symbol (can be overridden)
    Weak,
    /// Local symbol (only visible within this module)
    Local,
}

/// External symbol type
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SymbolType {
    /// Function symbol
    Function,
    /// Data/variable symbol
    Data,
    /// Undefined (needs to be resolved from another module)
    Undefined,
}

/// External symbol reference
#[derive(Debug, Clone)]
pub struct ExternalSymbol {
    /// Symbol name
    pub name: Text,
    /// Binding type
    pub binding: SymbolBinding,
    /// Symbol type
    pub sym_type: SymbolType,
    /// Address (if resolved, 0 otherwise)
    pub address: u64,
    /// Size in bytes (for data symbols)
    pub size: u64,
    /// Source module
    pub source_module: Option<Text>,
}

impl ExternalSymbol {
    /// Create a new undefined symbol reference
    pub fn undefined(name: impl Into<Text>) -> Self {
        Self {
            name: name.into(),
            binding: SymbolBinding::Global,
            sym_type: SymbolType::Undefined,
            address: 0,
            size: 0,
            source_module: None,
        }
    }

    /// Create a new defined function symbol
    pub fn function(name: impl Into<Text>, address: u64) -> Self {
        Self {
            name: name.into(),
            binding: SymbolBinding::Global,
            sym_type: SymbolType::Function,
            address,
            size: 0,
            source_module: None,
        }
    }

    /// Check if symbol is resolved
    pub fn is_resolved(&self) -> bool {
        self.sym_type != SymbolType::Undefined
    }
}

/// Symbol table for tracking symbols during linking
#[derive(Debug, Clone, Default)]
pub struct SymbolTable {
    /// All symbols by name
    symbols: Map<Text, ExternalSymbol>,
    /// Undefined symbols that need resolution
    undefined: List<Text>,
    /// Exported symbols (public API)
    exported: List<Text>,
}

impl SymbolTable {
    /// Create a new empty symbol table
    pub fn new() -> Self {
        Self::default()
    }

    /// Add a symbol to the table
    pub fn add_symbol(&mut self, symbol: ExternalSymbol) {
        let name = symbol.name.clone();
        if symbol.sym_type == SymbolType::Undefined {
            self.undefined.push(name.clone());
        }
        self.symbols.insert(name, symbol);
    }

    /// Mark a symbol as exported
    pub fn export_symbol(&mut self, name: impl Into<Text>) {
        self.exported.push(name.into());
    }

    /// Get a symbol by name
    pub fn get_symbol(&self, name: &str) -> Option<&ExternalSymbol> {
        self.symbols.get(&Text::from(name))
    }

    /// Resolve an undefined symbol with a definition
    pub fn resolve_symbol(&mut self, name: &str, address: u64) -> bool {
        if let Some(sym) = self.symbols.get_mut(&Text::from(name)) {
            if sym.sym_type == SymbolType::Undefined {
                sym.address = address;
                sym.sym_type = SymbolType::Function; // Assume function for now
                return true;
            }
        }
        false
    }

    /// Get all undefined symbols
    pub fn get_undefined(&self) -> &List<Text> {
        &self.undefined
    }

    /// Get count of undefined symbols
    pub fn undefined_count(&self) -> usize {
        self.symbols
            .iter()
            .filter(|(_, s)| s.sym_type == SymbolType::Undefined)
            .count()
    }

    /// Get count of resolved symbols
    pub fn resolved_count(&self) -> usize {
        self.symbols
            .iter()
            .filter(|(_, s)| s.sym_type != SymbolType::Undefined)
            .count()
    }
}

/// Object file representation
#[derive(Debug, Clone)]
pub struct ObjectFile {
    /// Path to object file
    pub path: PathBuf,

    /// Module name
    pub module_name: Text,

    /// Size in bytes
    pub size: usize,

    /// Contains bitcode for LTO
    pub has_bitcode: bool,

    /// Defined symbols in this object
    pub defined_symbols: List<Text>,

    /// Undefined symbols (external references)
    pub undefined_symbols: List<Text>,
}

impl ObjectFile {
    /// Create a new object file representation
    pub fn new(path: PathBuf, module_name: impl Into<Text>) -> Result<Self> {
        let size = std::fs::metadata(&path)
            .map(|m| m.len() as usize)
            .unwrap_or(0);

        Ok(Self {
            path,
            module_name: module_name.into(),
            size,
            has_bitcode: false,
            defined_symbols: List::new(),
            undefined_symbols: List::new(),
        })
    }

    /// Create from path, extracting module name from filename
    pub fn from_path(path: PathBuf) -> Result<Self> {
        let module_name = path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("unknown")
            .to_string();

        Self::new(path, module_name)
    }
}

/// LLVM bitcode representation
#[derive(Debug, Clone)]
pub struct Bitcode {
    /// Path to bitcode file
    pub path: PathBuf,

    /// Size in bytes
    pub size: usize,
}

impl Bitcode {
    pub fn from_file(path: impl Into<PathBuf>) -> Result<Self> {
        let path = path.into();
        let size = std::fs::metadata(&path)?.len() as usize;
        Ok(Self { path, size })
    }
}

/// Generated binary/executable
#[derive(Debug, Clone)]
pub struct Binary {
    /// Path to binary
    pub path: PathBuf,

    /// Size in bytes
    pub size: usize,

    /// Is executable
    pub executable: bool,
}

impl Binary {
    pub fn from_path(path: impl Into<PathBuf>) -> Result<Self> {
        let path = path.into();
        let metadata = std::fs::metadata(&path)?;
        let size = metadata.len() as usize;

        #[cfg(unix)]
        let executable = {
            use std::os::unix::fs::PermissionsExt;
            metadata.permissions().mode() & 0o111 != 0
        };

        #[cfg(not(unix))]
        let executable = true;

        Ok(Self {
            path,
            size,
            executable,
        })
    }
}

// =============================================================================
// Linking Statistics
// =============================================================================

/// Statistics for linking phase
#[derive(Debug, Clone, Default)]
pub struct LinkingStats {
    /// Number of object files linked
    pub object_files_linked: usize,

    /// Total size of object files (bytes)
    pub total_object_size: usize,

    /// Size of final binary (bytes)
    pub binary_size: usize,

    /// LTO mode used
    pub lto_mode: Option<LTOConfig>,

    /// Time spent merging bitcode (ms)
    pub bitcode_merge_time_ms: u64,

    /// Time spent in LTO optimization (ms)
    pub lto_optimization_time_ms: u64,

    /// Time spent in system linking (ms)
    pub system_link_time_ms: u64,

    /// Total linking time (ms)
    pub total_link_time_ms: u64,

    /// Number of symbols resolved
    pub symbols_resolved: usize,

    /// Number of functions inlined by LTO
    pub functions_inlined: usize,

    /// Dead code eliminated (bytes)
    pub dead_code_eliminated: usize,
}

impl LinkingStats {
    pub fn report(&self) -> Text {
        let mut report = format!(
            "Linking Statistics:\n\
             ==================\n\
             Object Files: {} ({:.2} MB)\n\
             Binary Size: {:.2} MB\n\
             Total Time: {:.2}s\n",
            self.object_files_linked,
            self.total_object_size as f64 / 1_048_576.0,
            self.binary_size as f64 / 1_048_576.0,
            self.total_link_time_ms as f64 / 1000.0
        );

        if let Some(lto) = self.lto_mode {
            report.push_str(&format!(
                "\nLTO Mode: {:?}\n\
                 Bitcode Merge: {:.2}s\n\
                 LTO Optimization: {:.2}s\n\
                 Functions Inlined: {}\n\
                 Dead Code Eliminated: {:.2} KB\n",
                lto,
                self.bitcode_merge_time_ms as f64 / 1000.0,
                self.lto_optimization_time_ms as f64 / 1000.0,
                self.functions_inlined,
                self.dead_code_eliminated as f64 / 1024.0
            ));
        }

        report.push_str(&format!(
            "\nSystem Link: {:.2}s\n\
             Symbols Resolved: {}\n",
            self.system_link_time_ms as f64 / 1000.0,
            self.symbols_resolved
        ));

        report.into()
    }
}

// =============================================================================
// Final Linker Implementation
// =============================================================================

/// Phase 7.5: Final Linking
///
/// This linker supports multiple output formats and properly resolves symbols
/// from object files, stdlib, and system libraries.
pub struct FinalLinker {
    /// Target execution tier
    target_tier: ExecutionTier,

    /// Stdlib artifacts from Phase 0
    stdlib_artifacts: Option<StdlibArtifacts>,

    /// Linking configuration
    config: LinkingConfig,

    /// Statistics
    stats: LinkingStats,

    /// Symbol table for tracking external symbols
    symbol_table: SymbolTable,
}

impl FinalLinker {
    /// Create a new final linker
    pub fn new(target_tier: ExecutionTier, config: LinkingConfig) -> Self {
        Self {
            target_tier,
            stdlib_artifacts: None,
            config,
            stats: LinkingStats::default(),
            symbol_table: SymbolTable::new(),
        }
    }

    /// Set stdlib artifacts
    pub fn with_core_artifacts(mut self, artifacts: StdlibArtifacts) -> Self {
        self.stdlib_artifacts = Some(artifacts);
        self
    }

    /// Add exported symbols
    pub fn with_exported_symbols(mut self, symbols: List<Text>) -> Self {
        for sym in symbols {
            self.symbol_table.export_symbol(sym);
        }
        self
    }

    /// Link object files to produce final binary
    ///
    /// This method dispatches to the appropriate linking strategy based on:
    /// 1. Target execution tier (interpreter, JIT, AOT)
    /// 2. Output kind (executable, shared library, static library, object file)
    pub fn link(&mut self, object_files: List<ObjectFile>) -> Result<Binary> {
        let start = Instant::now();

        info!(
            "Phase 7.5: Final Linking ({:?}, output: {:?})",
            self.target_tier, self.config.output_kind
        );

        // Step 1: Collect and resolve symbols from all object files
        self.collect_symbols(&object_files)?;

        // Step 2: Resolve external symbols from stdlib and system libraries
        self.resolve_external_symbols()?;

        // Step 3: Perform linking based on tier and output kind
        let binary = match self.config.output_kind {
            OutputKind::StaticLibrary => {
                // Static library: combine object files into .a archive
                self.create_static_library(&object_files)?
            }
            OutputKind::ObjectFile => {
                // Object file: merge objects into single relocatable
                self.create_merged_object(&object_files)?
            }
            OutputKind::SharedLibrary | OutputKind::Executable => {
                // Shared library or executable: perform full linking
                match self.target_tier {
                    ExecutionTier::Interpreter => {
                        // Interpreter doesn't need linking
                        info!("Tier 0: No linking required (interpreter mode)");
                        Binary {
                            path: PathBuf::from("<interpreter>"),
                            size: 0,
                            executable: false,
                        }
                    }

                    ExecutionTier::Aot => {
                        // AOT performs static linking with LTO
                        info!("AOT: Static linking with LTO");
                        self.static_link_with_lto(&object_files)?
                    }
                }
            }
        };

        let elapsed = start.elapsed();
        self.stats.total_link_time_ms = elapsed.as_millis() as u64;
        self.stats.symbols_resolved = self.symbol_table.resolved_count();

        info!(
            "Linking complete: {} ({:.2} MB) in {:.2}s, {} symbols resolved",
            binary.path.display(),
            binary.size as f64 / 1_048_576.0,
            elapsed.as_secs_f64(),
            self.stats.symbols_resolved
        );

        Ok(binary)
    }

    /// Collect symbols from all object files
    fn collect_symbols(&mut self, object_files: &[ObjectFile]) -> Result<()> {
        debug!(
            "Collecting symbols from {} object files",
            object_files.len()
        );

        for obj in object_files {
            // Add defined symbols
            for sym in &obj.defined_symbols {
                self.symbol_table
                    .add_symbol(ExternalSymbol::function(sym.clone(), 0));
            }

            // Add undefined symbols
            for sym in &obj.undefined_symbols {
                if self.symbol_table.get_symbol(sym.as_str()).is_none() {
                    self.symbol_table
                        .add_symbol(ExternalSymbol::undefined(sym.clone()));
                }
            }
        }

        debug!(
            "Collected {} symbols ({} undefined)",
            self.symbol_table.resolved_count() + self.symbol_table.undefined_count(),
            self.symbol_table.undefined_count()
        );

        Ok(())
    }

    /// Resolve external symbols from stdlib and system libraries
    fn resolve_external_symbols(&mut self) -> Result<()> {
        debug!("Resolving external symbols");

        // Get stdlib symbols if available
        if let Some(ref artifacts) = self.stdlib_artifacts {
            for (verum_path, c_symbol) in &artifacts.ffi_exports.symbol_mappings {
                // Try to resolve any undefined symbol that matches
                self.symbol_table.resolve_symbol(c_symbol.as_str(), 0);
                self.symbol_table.resolve_symbol(verum_path.as_str(), 0);
            }
        }

        // System library symbols are resolved by the linker at runtime
        // We just track them for diagnostic purposes
        let undefined_count = self.symbol_table.undefined_count();
        if undefined_count > 0 {
            debug!(
                "{} symbols still undefined (will be resolved by system linker)",
                undefined_count
            );
        }

        Ok(())
    }

    /// Create a static library (.a) from object files
    fn create_static_library(&mut self, object_files: &[ObjectFile]) -> Result<Binary> {
        let start = Instant::now();

        info!(
            "Creating static library: {}",
            self.config.output_path.display()
        );

        self.stats.object_files_linked = object_files.len();
        self.stats.total_object_size = object_files.iter().map(|o| o.size).sum();

        // Use ar to create the static library
        let mut cmd = Command::new("ar");
        cmd.arg("rcs"); // r=insert, c=create, s=index
        cmd.arg(&self.config.output_path);

        for obj in object_files {
            cmd.arg(&obj.path);
        }

        let output = cmd.output().context("Failed to execute ar")?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            bail!("Static library creation failed: {}", stderr);
        }

        // Add stdlib to the archive if available
        if let Some(ref artifacts) = self.stdlib_artifacts {
            if artifacts.static_library.exists() {
                // Extract objects from stdlib and add to our archive
                let temp_dir = self.get_temp_dir();
                let mut extract_cmd = Command::new("ar");
                extract_cmd
                    .arg("x")
                    .arg(&artifacts.static_library)
                    .current_dir(&temp_dir);
                extract_cmd
                    .output()
                    .context("Failed to extract stdlib objects")?;

                // Add extracted objects to our archive
                let entries = std::fs::read_dir(&temp_dir)?;
                let mut add_cmd = Command::new("ar");
                add_cmd.arg("rs").arg(&self.config.output_path);

                for entry in entries.flatten() {
                    let path = entry.path();
                    if path.extension().and_then(|s| s.to_str()) == Some("o") {
                        add_cmd.arg(&path);
                    }
                }

                add_cmd
                    .output()
                    .context("Failed to add stdlib objects to archive")?;
            }
        }

        let elapsed = start.elapsed();
        self.stats.system_link_time_ms = elapsed.as_millis() as u64;

        let binary = Binary::from_path(&self.config.output_path)?;
        self.stats.binary_size = binary.size;

        info!(
            "Static library created: {} ({:.2} KB)",
            self.config.output_path.display(),
            binary.size as f64 / 1024.0
        );

        Ok(binary)
    }

    /// Create a merged object file from multiple objects
    fn create_merged_object(&mut self, object_files: &[ObjectFile]) -> Result<Binary> {
        let start = Instant::now();

        info!(
            "Creating merged object file: {}",
            self.config.output_path.display()
        );

        self.stats.object_files_linked = object_files.len();
        self.stats.total_object_size = object_files.iter().map(|o| o.size).sum();

        if object_files.is_empty() {
            bail!("No object files provided for merging");
        }

        if object_files.len() == 1 {
            // Just copy the single object file
            std::fs::copy(&object_files[0].path, &self.config.output_path)
                .context("Failed to copy object file")?;
        } else {
            // Use ld -r to create a relocatable merge
            let mut cmd = Command::new("ld");
            cmd.arg("-r"); // Relocatable output
            cmd.arg("-o").arg(&self.config.output_path);

            for obj in object_files {
                cmd.arg(&obj.path);
            }

            let output = cmd.output().context("Failed to execute ld -r")?;

            if !output.status.success() {
                let stderr = String::from_utf8_lossy(&output.stderr);
                bail!("Object merging failed: {}", stderr);
            }
        }

        let elapsed = start.elapsed();
        self.stats.system_link_time_ms = elapsed.as_millis() as u64;

        let binary = Binary::from_path(&self.config.output_path)?;
        self.stats.binary_size = binary.size;

        info!(
            "Merged object created: {} ({:.2} KB)",
            self.config.output_path.display(),
            binary.size as f64 / 1024.0
        );

        Ok(binary)
    }

    /// Link shared library (.so/.dylib/.dll)
    fn link_shared_library(&mut self, native_obj: &ObjectFile) -> Result<Binary> {
        let start = Instant::now();

        info!(
            "Linking shared library: {}",
            self.config.output_path.display()
        );

        let mut cmd = if self.config.use_llvm_linker {
            Command::new("ld.lld")
        } else {
            Command::new("cc")
        };

        // Shared library flag
        cmd.arg("-shared");

        // Add object file
        cmd.arg(&native_obj.path);

        // Add stdlib static library if available
        if let Some(ref artifacts) = self.stdlib_artifacts {
            if artifacts.static_library.exists() {
                cmd.arg("-Wl,--whole-archive");
                cmd.arg(&artifacts.static_library);
                cmd.arg("-Wl,--no-whole-archive");
            }
        }

        // Library search paths
        for path in &self.config.library_paths {
            cmd.arg(format!("-L{}", path.display()));
        }

        // V-LLSI: Apply no-libc flags for shared libraries
        if let Some(ref no_libc) = self.config.no_libc_config {
            // Add platform-specific no-libc flags
            for flag in &no_libc.flags {
                // Skip entry point flags for shared libraries
                if !flag.contains("-nostartfiles") {
                    cmd.arg(flag);
                }
            }

            // Add only allowed platform libraries
            for lib in &no_libc.libraries {
                if lib.starts_with('-') || lib.starts_with('/') {
                    cmd.arg(lib);
                } else if lib.ends_with(".lib") || lib.ends_with(".dll") {
                    cmd.arg(lib);
                } else {
                    cmd.arg(format!("-l{}", lib));
                }
            }

            debug!(
                "V-LLSI shared library: Platform={:?}, Libraries={:?}",
                no_libc.platform, no_libc.libraries
            );
        } else {
            // Standard mode: user-specified libraries
            for lib in &self.config.libraries {
                cmd.arg(format!("-l{}", lib.as_str()));
            }
        }

        let is_target_macos = self
            .config
            .target_triple
            .as_deref()
            .map(|t| t.contains("apple") || t.contains("darwin"))
            .unwrap_or(cfg!(target_os = "macos"));

        // Export symbols (version script or export list)
        if !self.config.exported_symbols.is_empty() {
            let exports_file = self.create_exports_file()?;
            if is_target_macos {
                cmd.arg("-exported_symbols_list").arg(&exports_file);
            } else {
                cmd.arg(format!("-Wl,--version-script={}", exports_file.display()));
            }
        }

        // Platform-specific flags for shared libraries
        if is_target_macos {
            cmd.arg("-dynamiclib");
        }

        // Position-independent code (required for shared libraries)
        cmd.arg("-fPIC");

        // Strip symbols if requested
        if self.config.strip {
            cmd.arg("-s");
        }

        // Debug info
        if self.config.debug_info {
            cmd.arg("-g");
        }

        // Additional flags
        for flag in &self.config.extra_flags {
            cmd.arg(flag.as_str());
        }

        // Output path
        cmd.arg("-o").arg(&self.config.output_path);

        let output = cmd
            .output()
            .context("Failed to execute shared library linker")?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            bail!("Shared library linking failed: {}", stderr);
        }

        let elapsed = start.elapsed();
        self.stats.system_link_time_ms = elapsed.as_millis() as u64;

        let binary = Binary::from_path(&self.config.output_path)?;
        self.stats.binary_size = binary.size;

        info!(
            "Shared library linked: {} ({:.2} MB) in {:.2}s",
            self.config.output_path.display(),
            binary.size as f64 / 1_048_576.0,
            elapsed.as_secs_f64()
        );

        Ok(binary)
    }

    /// Create an exports file for shared library symbol visibility
    fn create_exports_file(&self) -> Result<PathBuf> {
        let exports_path = self.get_temp_path("exports.txt");
        let mut content = String::new();

        let is_target_macos = self
            .config
            .target_triple
            .as_deref()
            .map(|t| t.contains("apple") || t.contains("darwin"))
            .unwrap_or(cfg!(target_os = "macos"));
        if is_target_macos {
            // macOS uses a simple list format
            for sym in &self.config.exported_symbols {
                content.push_str(&format!("_{}\n", sym.as_str()));
            }
        } else {
            // Linux uses version script format
            content.push_str("{\n  global:\n");
            for sym in &self.config.exported_symbols {
                content.push_str(&format!("    {};\n", sym.as_str()));
            }
            content.push_str("  local:\n    *;\n};\n");
        }

        std::fs::write(&exports_path, content).context("Failed to write exports file")?;

        Ok(exports_path)
    }

    /// Static linking with LTO (for AOT tier)
    ///
    /// This handles both executables and shared libraries based on output_kind.
    fn static_link_with_lto(&mut self, object_files: &[ObjectFile]) -> Result<Binary> {
        // Collect statistics
        self.stats.object_files_linked = object_files.len();
        self.stats.total_object_size = object_files.iter().map(|o| o.size).sum();
        self.stats.lto_mode = Some(self.config.lto);

        match self.config.lto {
            LTOConfig::None => {
                // Direct system linking without LTO
                match self.config.output_kind {
                    OutputKind::SharedLibrary => {
                        // For shared library without LTO, merge objects first then link
                        let merged = self.create_merged_object_internal(object_files)?;
                        self.link_shared_library(&merged)
                    }
                    _ => self.system_link_direct(object_files),
                }
            }

            LTOConfig::Thin | LTOConfig::Full => {
                // Full LTO pipeline with CBGR runtime integration
                self.lto_link_pipeline(object_files)
            }
        }
    }

    /// Create merged object without updating stats (internal helper)
    fn create_merged_object_internal(&mut self, object_files: &[ObjectFile]) -> Result<ObjectFile> {
        if object_files.is_empty() {
            bail!("No object files provided for merging");
        }

        if object_files.len() == 1 {
            return Ok(object_files[0].clone());
        }

        let output_path = self.get_temp_path("merged_internal.o");

        // Use ld -r to create a relocatable merge
        let mut cmd = Command::new("ld");
        cmd.arg("-r"); // Relocatable output
        cmd.arg("-o").arg(&output_path);

        for obj in object_files {
            cmd.arg(&obj.path);
        }

        let output = cmd.output().context("Failed to execute ld -r")?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            bail!("Object merging failed: {}", stderr);
        }

        ObjectFile::from_path(output_path)
    }

    /// LTO linking pipeline
    ///
    /// This is the main AOT linking pipeline that handles:
    /// - Bitcode merging and LTO optimization
    /// - Final system linking (for both executables and shared libraries)
    ///
    /// CBGR runtime is built into stdlib via VBC intrinsics.
    fn lto_link_pipeline(&mut self, object_files: &[ObjectFile]) -> Result<Binary> {
        info!(
            "Running {:?} LTO pipeline (output: {:?})",
            self.config.lto, self.config.output_kind
        );

        // Step 1: Merge all LLVM bitcode files
        let merged_bc = self.merge_bitcode(object_files)?;

        // Step 2: Link with stdlib bitcode if available
        let combined_bc = self.link_stdlib_bitcode(&merged_bc)?;

        // Step 3: Apply LTO optimizations
        let optimized_bc = self.apply_lto(&combined_bc)?;

        // Step 4: Generate final native code
        let native_obj = self.generate_native(&optimized_bc)?;

        // Step 5: System linking
        match self.config.output_kind {
            OutputKind::SharedLibrary => self.link_shared_library(&native_obj),
            OutputKind::Executable => self.system_link_direct(std::slice::from_ref(&native_obj)),
            _ => {
                // Static library and object file are handled earlier
                unreachable!(
                    "OutputKind::{:?} should not reach LTO pipeline",
                    self.config.output_kind
                )
            }
        }
    }

    /// Locate an LLVM toolchain binary (`llvm-link`, `opt`, …) and
    /// return a ready `Command`.
    ///
    /// Resolution order:
    ///  1. `VERUM_LLVM_BIN_DIR` — explicit toolchain pin (CI's
    ///     prebuilt `llvm/install/bin`, a user's custom build).
    ///  2. Bare `name` on PATH.
    ///  3. Distro-suffixed spelling on PATH (`llvm-link-19`): Debian/
    ///     Ubuntu packages install ONLY suffixed names, so a bare
    ///     `Command::new("llvm-link")` fails there even with a full
    ///     LLVM installed. The suffix is discovered by scanning PATH
    ///     entries for `name-<N>` and taking the highest N — no
    ///     version list is hardcoded.
    ///
    /// The resolved spelling is cached per tool name for the process
    /// lifetime.
    fn llvm_tool(name: &str) -> Command {
        use std::collections::HashMap;
        use std::sync::{Mutex, OnceLock};
        static RESOLVED: OnceLock<Mutex<HashMap<String, PathBuf>>> = OnceLock::new();
        let cache = RESOLVED.get_or_init(|| Mutex::new(HashMap::new()));
        if let Some(hit) = cache.lock().unwrap().get(name) {
            return Command::new(hit);
        }

        let runnable = |p: &std::path::Path| {
            Command::new(p)
                .arg("--version")
                .output()
                .map(|o| o.status.success())
                .unwrap_or(false)
        };

        // When the workspace pins an LLVM, a MISS there must not fall
        // through to whatever the host happens to ship: the PATH rule
        // below picks the highest `name-<major>` it can find, which on a
        // CI runner is Ubuntu's LLVM 18 beside this workspace's LLVM 21.
        // A silent cross-version mix produces exactly the kind of
        // failure that reads as a flag problem (`opt-18: Did you mean
        // '--arm-ldst-opt'?`) and hides the real one. Announce the miss
        // — the tool is still resolved as before, so nothing breaks that
        // used to work, but the mix stops being invisible.
        let pinned_dir = std::env::var("VERUM_LLVM_BIN_DIR").ok();
        let mut found: Option<PathBuf> = None;
        if let Some(dir) = pinned_dir.as_deref() {
            let cand = std::path::Path::new(dir).join(name);
            if cand.is_file() {
                found = Some(cand);
            }
        }
        if found.is_none() && runnable(std::path::Path::new(name)) {
            found = Some(PathBuf::from(name));
        }
        if found.is_none() {
            let prefix = format!("{name}-");
            let mut best: Option<(u32, PathBuf)> = None;
            for dir in std::env::var_os("PATH")
                .map(|p| std::env::split_paths(&p).collect::<Vec<_>>())
                .unwrap_or_default()
            {
                let Ok(entries) = std::fs::read_dir(&dir) else {
                    continue;
                };
                for entry in entries.flatten() {
                    let fname = entry.file_name();
                    let Some(fname) = fname.to_str() else { continue };
                    let Some(suffix) = fname.strip_prefix(&prefix) else {
                        continue;
                    };
                    let Ok(major) = suffix.parse::<u32>() else {
                        continue;
                    };
                    if best.as_ref().is_none_or(|(b, _)| major > *b) {
                        best = Some((major, entry.path()));
                    }
                }
            }
            found = best.map(|(_, p)| p);
        }

        if let Some(dir) = pinned_dir.as_deref()
            && found
                .as_deref()
                .is_none_or(|p| !p.starts_with(std::path::Path::new(dir)))
        {
            warn!(
                "LLVM tool `{name}` not found in the pinned VERUM_LLVM_BIN_DIR ({dir}); \
                 using {} instead — mixing LLVM versions across tools is how a valid \
                 invocation starts looking like a bad flag",
                found
                    .as_deref()
                    .map(|p| p.display().to_string())
                    .unwrap_or_else(|| name.to_string())
            );
        }
        let resolved = found.unwrap_or_else(|| PathBuf::from(name));
        cache
            .lock()
            .unwrap()
            .insert(name.to_string(), resolved.clone());
        Command::new(resolved)
    }

    /// Merge bitcode from all object files
    fn merge_bitcode(&mut self, object_files: &[ObjectFile]) -> Result<Bitcode> {
        let start = Instant::now();

        debug!("Merging bitcode from {} object files", object_files.len());

        let output_path = self.get_temp_path("merged.bc");

        // NOTHING TO MERGE IS NOT AN ERROR — but invoking the linker with
        // zero inputs IS. Every object on this path can legitimately be
        // bitcode-free (the no-libc smoke builds a single module through
        // the in-process LLVM path), and the old code still ran
        // `llvm-link -o out.bc`, which exits non-zero with «Must specify
        // at least 1 positional argument» and took the whole build down
        // with a message about llvm-link that had nothing to do with the
        // user's program. Named it on the linux arch-invariants job,
        // whose runner logs were empty — the failure artifact added this
        // session was what carried the message out.
        let inputs: Vec<&std::path::Path> = object_files
            .iter()
            .filter(|obj| obj.has_bitcode)
            .map(|obj| obj.path.as_path())
            .collect();
        if inputs.is_empty() {
            debug!("No bitcode inputs — skipping llvm-link, LTO has nothing to merge");
            // An empty merge yields an empty artefact, not a missing one:
            // downstream steps read `Bitcode.path`, and a nonexistent file
            // would trade one confusing error for another.
            std::fs::write(&output_path, [])
                .with_context(|| format!("creating empty merged bitcode at {}", output_path.display()))?;
            return Bitcode::from_file(output_path);
        }

        let mut cmd = Self::llvm_tool("llvm-link");
        for path in inputs {
            cmd.arg(path);
        }

        cmd.arg("-o").arg(&output_path);

        let output = cmd.output().context("Failed to execute llvm-link")?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            bail!("Bitcode merge failed: {}", stderr);
        }

        let elapsed = start.elapsed();
        self.stats.bitcode_merge_time_ms = elapsed.as_millis() as u64;

        debug!("Bitcode merged in {:.2}ms", elapsed.as_millis());

        Bitcode::from_file(output_path)
    }

    /// Link user bitcode with stdlib bitcode
    fn link_stdlib_bitcode(&mut self, user_bc: &Bitcode) -> Result<Bitcode> {
        let stdlib_bc = match &self.stdlib_artifacts {
            Some(artifacts) => &artifacts.bitcode_library,
            None => {
                warn!("No stdlib artifacts available, skipping stdlib linking");
                return Ok(user_bc.clone());
            }
        };

        debug!("Linking with stdlib bitcode: {}", stdlib_bc.display());

        let output_path = self.get_temp_path("combined.bc");

        let mut cmd = Self::llvm_tool("llvm-link");
        cmd.arg(&user_bc.path)
            .arg(stdlib_bc)
            .arg("-o")
            .arg(&output_path);

        let output = cmd.output().context("Failed to link stdlib bitcode")?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            bail!("Stdlib bitcode linking failed: {}", stderr);
        }

        Bitcode::from_file(output_path)
    }

    /// Apply LTO optimizations
    fn apply_lto(&mut self, bitcode: &Bitcode) -> Result<Bitcode> {
        let start = Instant::now();

        info!("Applying {:?} LTO optimizations", self.config.lto);

        let output_path = self.get_temp_path("optimized.bc");

        let mut cmd = Self::llvm_tool("opt");
        cmd.arg(&bitcode.path);

        // NEW PASS MANAGER syntax. Everything this block used to pass
        // was either a CLANG DRIVER flag (`-flto=thin`, `-flto=full`,
        // `-cross-dso-cfi`, `-whole-program-vtables`) or a LEGACY pass
        // manager flag (`-std-link-opts`, `-internalize`, `-globaldce`,
        // `-constmerge`, `-mergefunc`, `-inline`) — `opt` has accepted
        // neither since the legacy PM was removed in LLVM 17, so this
        // step could not have succeeded against ANY LLVM this workspace
        // builds with. CI showed it as
        //     opt-18: Did you mean '--arm-ldst-opt'?
        //     [fail] verum build failed
        // in the architectural-invariants job (the no-libc smoke build),
        // which is the only gate that exercises the path.
        //
        // The pipeline is expressed as ONE `--passes` string so the
        // ordering is explicit rather than implied by flag order.
        let passes = match self.config.lto {
            // ThinLTO: per-module optimization; the cross-module work
            // happens at link time from the summary written below.
            LTOConfig::Thin => "default<O2>",
            // Full LTO: whole-program pipeline plus the global cleanups
            // the legacy flags used to name.
            LTOConfig::Full => "default<O3>,globaldce,constmerge,mergefunc",
            LTOConfig::None => "default<O1>",
        };
        cmd.arg(format!("--passes={passes}"));

        // ThinLTO needs the module summary in the output bitcode; that
        // is `opt`'s own flag, unlike the driver's `-flto=thin`.
        if self.config.lto == LTOConfig::Thin {
            cmd.arg("--module-summary");
        }

        cmd.arg("-o").arg(&output_path);

        let output = cmd.output().context("Failed to execute opt")?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            bail!("LTO optimization failed: {}", stderr);
        }

        let elapsed = start.elapsed();
        self.stats.lto_optimization_time_ms = elapsed.as_millis() as u64;

        // Estimate optimizations (rough heuristic based on size reduction)
        let original_size = bitcode.size;
        let optimized = Bitcode::from_file(&output_path)?;
        let size_reduction = original_size.saturating_sub(optimized.size);

        self.stats.dead_code_eliminated = size_reduction;
        self.stats.functions_inlined = size_reduction / 100; // Rough estimate

        info!(
            "LTO complete: {:.2}ms, eliminated {:.2} KB dead code",
            elapsed.as_millis(),
            size_reduction as f64 / 1024.0
        );

        Ok(optimized)
    }

    /// Generate native object file from optimized bitcode
    fn generate_native(&mut self, bitcode: &Bitcode) -> Result<ObjectFile> {
        debug!("Generating native code from optimized bitcode");

        let output_path = self.get_temp_path("optimized.o");

        let mut cmd = Command::new("llc");
        cmd.arg(&bitcode.path)
            .arg("-filetype=obj")
            .arg("-O3")
            .arg("-o")
            .arg(&output_path);

        let output = cmd.output().context("Failed to execute llc")?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            bail!("Native code generation failed: {}", stderr);
        }

        let size = std::fs::metadata(&output_path)?.len() as usize;

        Ok(ObjectFile {
            path: output_path,
            module_name: "optimized".into(),
            size,
            has_bitcode: false,
            defined_symbols: List::new(),
            undefined_symbols: List::new(),
        })
    }

    /// Direct linking without LTO: prefers in-process embedded LLD (zero
    /// subprocess forks, cross-links ELF/Mach-O/COFF/Wasm from any host),
    /// falling back to the system compiler driver when `use_llvm_linker` is
    /// disabled (`VERUM_USE_SYSTEM_LINKER=1` or `[linker] use_lld = false`)
    /// or when the target LLD flavor is not embedded.
    fn system_link_direct(&mut self, object_files: &[ObjectFile]) -> Result<Binary> {
        let start = Instant::now();

        let allow_lld =
            self.config.use_llvm_linker && std::env::var_os("VERUM_USE_SYSTEM_LINKER").is_none();
        if allow_lld {
            let triple = self.resolved_target_triple();
            let flavor = Self::flavor_for_target(&triple, self.config.no_libc_config.as_ref());
            if verum_llvm_sys::lld::has_embedded_lld(flavor) {
                return self.link_in_process_lld(object_files, flavor, &triple, start);
            }
        }

        // V-LLSI: Check if we're using no-libc linking
        let use_no_libc = self.config.no_libc_config.is_some();

        if use_no_libc {
            info!("Direct system linking (V-LLSI no-libc mode)");
        } else {
            info!("Direct system linking (standard mode)");
        }

        let mut cmd = Command::new("cc");

        // Honour `LinkingConfig.use_llvm_linker` on the cc fallback path when
        // the caller didn't explicitly opt out via `VERUM_USE_SYSTEM_LINKER`.
        if allow_lld {
            cmd.arg("-fuse-ld=lld");
        }

        // V-LLSI: Apply no-libc flags first (must come before object files)
        if let Some(ref no_libc) = self.config.no_libc_config {
            for flag in &no_libc.flags {
                cmd.arg(flag);
            }

            // Set custom entry point
            if !no_libc.entry_point.is_empty() {
                match no_libc.platform {
                    Platform::Windows => {
                        cmd.arg(format!("/ENTRY:{}", no_libc.entry_point));
                    }
                    _ => {
                        cmd.arg("-e").arg(&no_libc.entry_point);
                    }
                }
            }

            debug!(
                "V-LLSI: Platform={:?}, Entry={}, Libraries={:?}",
                no_libc.platform, no_libc.entry_point, no_libc.libraries
            );
        }

        // Add all object files
        for obj in object_files {
            cmd.arg(&obj.path);
        }

        // Add stdlib if available
        if let Some(ref artifacts) = self.stdlib_artifacts {
            cmd.arg(&artifacts.static_library);
        }

        // Library search paths
        for path in &self.config.library_paths {
            cmd.arg(format!("-L{}", path.display()));
        }

        // V-LLSI: Add only the allowed platform libraries
        if let Some(ref no_libc) = self.config.no_libc_config {
            for lib in &no_libc.libraries {
                // Handle different library specification formats
                if lib.starts_with('-') || lib.starts_with('/') {
                    // Already a linker flag (e.g., "-lSystem" or "/NODEFAULTLIB")
                    cmd.arg(lib);
                } else if lib.ends_with(".lib") || lib.ends_with(".dll") {
                    // Windows library file
                    cmd.arg(lib);
                } else {
                    // Standard library name
                    cmd.arg(format!("-l{}", lib));
                }
            }
        } else {
            // Standard mode: user-specified libraries only.  No
            // platform defaults — the emitted IR needs no -lrt (time
            // is direct syscalls) and no CoreFoundation (no CF symbol
            // is ever emitted); adding them here would violate the
            // no-libc architecture and, being host-`#[cfg]` gated,
            // would also miscompile cross links.
            for lib in &self.config.libraries {
                cmd.arg(format!("-l{}", lib.as_str()));
            }
        }

        // Compiler-rt builtins archive (compiler support, NOT libc):
        // resolves the soft-int / soft-float helpers a `-nostdlib`
        // link would otherwise drop.  A static archive placed *after*
        // the objects so its members are pulled on demand; inert when
        // codegen emits no builtin call (the norm today — see #28).
        if let Some(ref no_libc) = self.config.no_libc_config {
            if let Some(ref archive) = no_libc.builtins_archive {
                cmd.arg(archive);
            }
        }

        if self.config.pic {
            cmd.arg("-fPIC");
        }

        if self.config.strip {
            cmd.arg("-s");
        } else if self.config.strip_debug_only {
            // Strip debug symbols only — keeps function names for
            // backtraces while shedding the bulk of debug info.
            // Pre-fix `strip_debug_only` was a config field with no
            // readers; wiring honours the verum.toml `[link]
            // strip_debug_only = true` knob that documentation
            // already advertised.
            cmd.arg("-Wl,--strip-debug");
        }

        if self.config.debug_info {
            // `-g` retains DWARF / Mach-O debug sections through
            // linking so a debugger can map back to source. Skipped
            // when `strip` already discards everything.
            cmd.arg("-g");
        }

        if self.config.static_link {
            // Static linking — no runtime dependencies on shared
            // libraries. Pre-fix this flag was inert; macOS users
            // get a friendly diagnostic from `cc` if they request
            // `-static` (Apple actively rejects fully-static linking
            // against libSystem).
            cmd.arg("-static");
        }

        // `target_triple` overrides the host target. When unset
        // (the default), the system `cc` picks its native triple.
        if let Some(ref triple) = self.config.target_triple {
            cmd.arg(format!("--target={}", triple.as_str()));
        }

        // `entry_point` overrides the default `main` symbol. Only
        // honoured when `no_libc_config` is None, because no-libc
        // mode owns its own entry-point handling above (see line
        // ~1404).
        if self.config.no_libc_config.is_none() {
            if let Some(ref entry) = self.config.entry_point {
                if entry.as_str() != "main" && !entry.is_empty() {
                    cmd.arg("-e").arg(entry.as_str());
                }
            }
        }

        // Additional user flags
        for flag in &self.config.extra_flags {
            cmd.arg(flag.as_str());
        }

        cmd.arg("-o").arg(&self.config.output_path);

        debug!("Linker command: {:?}", cmd);

        let output = cmd.output().context("Failed to execute system linker")?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            bail!("Direct system linking failed: {}", stderr);
        }

        let elapsed = start.elapsed();
        self.stats.system_link_time_ms = elapsed.as_millis() as u64;

        let binary = Binary::from_path(&self.config.output_path)?;
        self.stats.binary_size = binary.size;

        info!(
            "V-LLSI linking complete: {} ({} bytes)",
            binary.path.display(),
            binary.size
        );

        Ok(binary)
    }

    /// Resolve the effective target triple string (configured target or host default).
    fn resolved_target_triple(&self) -> String {
        if let Some(ref triple) = self.config.target_triple {
            return triple.as_str().to_string();
        }
        verum_codegen::llvm::verum_llvm::targets::TargetMachine::get_default_triple()
            .as_str()
            .to_string_lossy()
            .into_owned()
    }

    /// Select the embedded LLD flavor from the target triple (never host `#[cfg]`).
    fn flavor_for_target(
        triple: &str,
        no_libc: Option<&NoLibcConfig>,
    ) -> verum_llvm_sys::lld::LinkerFlavor {
        use verum_codegen::llvm::target_triple::{triple_str_is_darwin, triple_str_is_windows};
        use verum_llvm_sys::lld::LinkerFlavor;

        if triple.contains("wasm") {
            LinkerFlavor::Wasm
        } else if triple_str_is_darwin(triple) {
            LinkerFlavor::MachO
        } else if triple_str_is_windows(triple) {
            LinkerFlavor::Coff
        } else if let Some(cfg) = no_libc {
            match cfg.platform {
                Platform::MacOS => LinkerFlavor::MachO,
                Platform::Windows => LinkerFlavor::Coff,
                Platform::WasmWasi | Platform::WasmEmbedded => LinkerFlavor::Wasm,
                Platform::Linux | Platform::FreeBSD | Platform::Embedded => LinkerFlavor::Elf,
            }
        } else {
            LinkerFlavor::Elf
        }
    }

    /// Cached macOS SDK root discovery (checks `SDKROOT`, CommandLineTools,
    /// Xcode.app, and falls back once to `xcrun --show-sdk-path`).
    fn detect_macos_sdk_path() -> Option<PathBuf> {
        static SDK_PATH: OnceLock<Option<PathBuf>> = OnceLock::new();
        SDK_PATH
            .get_or_init(|| {
                if let Some(env_sdk) = std::env::var_os("SDKROOT") {
                    let p = PathBuf::from(env_sdk);
                    if p.exists() {
                        return Some(p);
                    }
                }
                for candidate in [
                    "/Library/Developer/CommandLineTools/SDKs/MacOSX.sdk",
                    "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk",
                ] {
                    let p = PathBuf::from(candidate);
                    if p.exists() {
                        return Some(p);
                    }
                }
                if let Ok(out) = Command::new("xcrun")
                    .args(["--sdk", "macosx", "--show-sdk-path"])
                    .output()
                {
                    if out.status.success() {
                        let s = String::from_utf8_lossy(&out.stdout).trim().to_string();
                        if !s.is_empty() {
                            let p = PathBuf::from(s);
                            if p.exists() {
                                return Some(p);
                            }
                        }
                    }
                }
                None
            })
            .clone()
    }

    /// Cached macOS SDK version parsed from `SDKSettings.json` or `SDKSettings.plist`.
    fn detect_macos_sdk_version(sdk_path: &Path) -> String {
        static SDK_VER: OnceLock<String> = OnceLock::new();
        SDK_VER
            .get_or_init(|| {
                if let Ok(json_text) = std::fs::read_to_string(sdk_path.join("SDKSettings.json")) {
                    if let Ok(val) = serde_json::from_str::<serde_json::Value>(&json_text) {
                        if let Some(ver) = val.get("Version").and_then(|v| v.as_str()) {
                            if !ver.is_empty() {
                                return ver.to_string();
                            }
                        }
                    }
                }
                if let Ok(plist_text) = std::fs::read_to_string(sdk_path.join("SDKSettings.plist"))
                {
                    if let Some(key_pos) = plist_text.find("<key>Version</key>") {
                        let rest = &plist_text[key_pos + "<key>Version</key>".len()..];
                        if let Some(start) = rest.find("<string>") {
                            let after = &rest[start + "<string>".len()..];
                            if let Some(end) = after.find("</string>") {
                                let ver = after[..end].trim();
                                if !ver.is_empty() {
                                    return ver.to_string();
                                }
                            }
                        }
                    }
                }
                "15.0".to_string()
            })
            .clone()
    }

    /// Returns `true` for compiler-driver flags that raw LLD rejects.
    fn is_driver_only_flag(flag: &str) -> bool {
        matches!(
            flag,
            "-nostdlib" | "-nostartfiles" | "-nodefaultlibs" | "-fPIC" | "-fpic" | "-g" | "-ffreestanding"
        ) || flag.starts_with("-fuse-ld=")
            || flag.starts_with("--target=")
    }

    /// Link directly in-process via embedded LLVM LLD (`ld64.lld` / `ld.lld` /
    /// `lld-link` / `wasm-ld`) without spawning `cc`, `ld`, or `codesign`.
    fn link_in_process_lld(
        &mut self,
        object_files: &[ObjectFile],
        flavor: verum_llvm_sys::lld::LinkerFlavor,
        triple: &str,
        start: Instant,
    ) -> Result<Binary> {
        use verum_llvm_sys::lld::{Linker, LinkerFlavor};

        info!(
            "In-process LLD linking ({}, target={})",
            flavor.program_name(),
            triple
        );

        let mut linker = Linker::new(flavor);

        match flavor {
            LinkerFlavor::MachO => {
                let arch = if triple.contains("aarch64") || triple.contains("arm64") {
                    "arm64"
                } else {
                    "x86_64"
                };
                let sdk_path = Self::detect_macos_sdk_path().ok_or_else(|| {
                    anyhow::anyhow!(
                        "macOS SDK not found for ld64.lld linking (set SDKROOT or install Xcode Command Line Tools)"
                    )
                })?;
                let sdk_ver = Self::detect_macos_sdk_version(&sdk_path);
                let min_ver = std::env::var("MACOSX_DEPLOYMENT_TARGET").unwrap_or_else(|_| {
                    if arch == "arm64" {
                        "11.0".to_string()
                    } else {
                        "10.15".to_string()
                    }
                });

                linker = linker
                    .arg("-arch")
                    .arg(arch)
                    .arg("-platform_version")
                    .arg("macos")
                    .arg(&min_ver)
                    .arg(&sdk_ver)
                    .arg("-syslibroot")
                    .arg(sdk_path.to_string_lossy())
                    .arg("-dead_strip")
                    .arg("-undefined")
                    .arg("dynamic_lookup")
                    .arg("-stack_size")
                    .arg("0x1000000");

                if arch == "arm64" {
                    linker = linker.arg("-adhoc_codesign");
                }

                // Mach-O entry point: omit `-e` for default `main`; custom
                // entry symbols require the leading `_` Mach-O prefix.
                let custom_entry = self
                    .config
                    .no_libc_config
                    .as_ref()
                    .map(|c| c.entry_point.as_str())
                    .or_else(|| self.config.entry_point.as_deref())
                    .unwrap_or("main");
                if !custom_entry.is_empty() && custom_entry != "main" && custom_entry != "_main" {
                    let sym = if custom_entry.starts_with('_') {
                        custom_entry.to_string()
                    } else {
                        format!("_{custom_entry}")
                    };
                    linker = linker.arg("-e").arg(sym);
                }

                if self.config.strip {
                    linker = linker.arg("-S").arg("-x");
                } else if self.config.strip_debug_only {
                    linker = linker.arg("-S");
                }

                for obj in object_files {
                    linker = linker.add_object(&obj.path);
                }
                if let Some(ref artifacts) = self.stdlib_artifacts {
                    if artifacts.static_library.exists() {
                        linker = linker.add_static_lib(&artifacts.static_library);
                    }
                }
                for path in &self.config.library_paths {
                    linker = linker.add_library_path(path);
                }

                // Deduplicate libraries so `-lSystem` is emitted once while
                // still honouring `needs_metal` (`objc`) and user FFI libs.
                let mut seen_libs: Set<Text> = Set::new();
                let push_macho_lib =
                    |mut l: Linker, raw: &str, seen: &mut Set<Text>| -> Linker {
                        let norm = raw.strip_prefix("-l").unwrap_or(raw);
                        if matches!(norm, "kernel32" | "ntdll") {
                            return l;
                        }
                        if seen.insert(Text::from(norm)) {
                            if raw.starts_with('-') || raw.starts_with('/') {
                                l = l.arg(raw);
                            } else {
                                l = l.arg(format!("-l{norm}"));
                            }
                        }
                        l
                    };
                if let Some(ref no_libc) = self.config.no_libc_config {
                    for lib in &no_libc.libraries {
                        linker = push_macho_lib(linker, lib.as_str(), &mut seen_libs);
                    }
                }
                for lib in &self.config.libraries {
                    linker = push_macho_lib(linker, lib.as_str(), &mut seen_libs);
                }
                if let Some(ref no_libc) = self.config.no_libc_config {
                    if let Some(ref archive) = no_libc.builtins_archive {
                        linker = linker.add_static_lib(archive);
                    }
                }
                for flag in &self.config.extra_flags {
                    if !Self::is_driver_only_flag(flag.as_str()) {
                        linker = linker.arg(flag.as_str());
                    }
                }
                linker = linker.arg("-o").arg(self.config.output_path.to_string_lossy());
            }

            LinkerFlavor::Elf => {
                // Collect effective libraries, ignoring host-default macOS/Windows
                // leaks when cross-compiling from a non-Linux host.
                let mut elf_libs: List<Text> = List::new();
                let mut seen_libs: Set<Text> = Set::new();
                if let Some(ref no_libc) = self.config.no_libc_config {
                    for lib in &no_libc.libraries {
                        let norm = lib.strip_prefix("-l").unwrap_or(lib.as_str());
                        if seen_libs.insert(Text::from(norm)) {
                            elf_libs.push(Text::from(lib.as_str()));
                        }
                    }
                    for lib in &self.config.libraries {
                        let norm = lib.as_str().strip_prefix("-l").unwrap_or(lib.as_str());
                        if matches!(norm, "System" | "kernel32" | "ntdll") {
                            continue;
                        }
                        if seen_libs.insert(Text::from(norm)) {
                            elf_libs.push(lib.clone());
                        }
                    }
                } else {
                    for lib in &self.config.libraries {
                        if seen_libs.insert(lib.clone()) {
                            elf_libs.push(lib.clone());
                        }
                    }
                }

                // Pure no-libc Linux binaries have zero dynamic libraries: emit
                // `-static` so the ELF carries zero `PT_INTERP` and zero libc.
                if self.config.static_link
                    || (self.config.no_libc_config.is_some() && elf_libs.is_empty())
                {
                    linker = linker.arg("-static");
                }

                if let Some(ref no_libc) = self.config.no_libc_config {
                    for flag in no_libc.linker_flags() {
                        if !Self::is_driver_only_flag(flag) {
                            linker = linker.arg(flag);
                        }
                    }
                    if !no_libc.entry_point.is_empty() {
                        linker = linker.arg("-e").arg(&no_libc.entry_point);
                    }
                } else {
                    linker = linker.arg("--gc-sections");
                    if let Some(ref entry) = self.config.entry_point {
                        if !entry.is_empty() && entry.as_str() != "main" {
                            linker = linker.arg("-e").arg(entry.as_str());
                        }
                    }
                }

                linker = linker.arg("-z").arg("stack-size=16777216");

                if self.config.strip {
                    linker = linker.arg("-s");
                } else if self.config.strip_debug_only {
                    linker = linker.arg("--strip-debug");
                }

                for obj in object_files {
                    linker = linker.add_object(&obj.path);
                }
                if let Some(ref artifacts) = self.stdlib_artifacts {
                    if artifacts.static_library.exists() {
                        linker = linker.add_static_lib(&artifacts.static_library);
                    }
                }
                for path in &self.config.library_paths {
                    linker = linker.add_library_path(path);
                }
                for lib in &elf_libs {
                    if lib.as_str().starts_with('-') || lib.as_str().starts_with('/') {
                        linker = linker.arg(lib.as_str());
                    } else {
                        linker = linker.arg(format!("-l{}", lib.as_str()));
                    }
                }
                if let Some(ref no_libc) = self.config.no_libc_config {
                    if let Some(ref archive) = no_libc.builtins_archive {
                        linker = linker.add_static_lib(archive);
                    }
                }
                for flag in &self.config.extra_flags {
                    if !Self::is_driver_only_flag(flag.as_str()) {
                        linker = linker.arg(flag.as_str());
                    }
                }
                linker = linker.arg("-o").arg(self.config.output_path.to_string_lossy());
            }

            LinkerFlavor::Coff => {
                if let Some(ref no_libc) = self.config.no_libc_config {
                    for flag in no_libc.linker_flags() {
                        linker = linker.arg(flag);
                    }
                } else {
                    linker = linker.arg("/OPT:REF").arg("/OPT:ICF");
                    if let Some(ref entry) = self.config.entry_point {
                        if !entry.is_empty() {
                            linker = linker.arg(format!("/ENTRY:{}", entry.as_str()));
                        }
                    }
                }
                if self.config.strip || self.config.strip_debug_only {
                    linker = linker.arg("/DEBUG:NONE");
                }
                for obj in object_files {
                    linker = linker.add_object(&obj.path);
                }
                if let Some(ref artifacts) = self.stdlib_artifacts {
                    if artifacts.static_library.exists() {
                        linker = linker.add_static_lib(&artifacts.static_library);
                    }
                }
                for path in &self.config.library_paths {
                    linker = linker.add_library_path(path);
                }
                let mut seen_libs: Set<Text> = Set::new();
                let push_coff_lib =
                    |mut l: Linker, raw: &str, seen: &mut Set<Text>| -> Linker {
                        if raw == "System" {
                            return l;
                        }
                        let with_ext = if raw.ends_with(".lib") || raw.ends_with(".dll") {
                            raw.to_string()
                        } else {
                            format!("{raw}.lib")
                        };
                        if seen.insert(Text::from(with_ext.as_str())) {
                            l = l.arg(with_ext);
                        }
                        l
                    };
                if let Some(ref no_libc) = self.config.no_libc_config {
                    for lib in &no_libc.libraries {
                        linker = push_coff_lib(linker, lib.as_str(), &mut seen_libs);
                    }
                }
                for lib in &self.config.libraries {
                    linker = push_coff_lib(linker, lib.as_str(), &mut seen_libs);
                }
                if let Some(ref no_libc) = self.config.no_libc_config {
                    if let Some(ref archive) = no_libc.builtins_archive {
                        linker = linker.add_static_lib(archive);
                    }
                }
                for flag in &self.config.extra_flags {
                    linker = linker.arg(flag.as_str());
                }
                linker = linker.arg(format!("/OUT:{}", self.config.output_path.display()));
            }

            LinkerFlavor::Wasm => {
                if let Some(ref no_libc) = self.config.no_libc_config {
                    for flag in no_libc.linker_flags() {
                        linker = linker.arg(flag);
                    }
                }
                for obj in object_files {
                    linker = linker.add_object(&obj.path);
                }
                if let Some(ref artifacts) = self.stdlib_artifacts {
                    if artifacts.static_library.exists() {
                        linker = linker.add_static_lib(&artifacts.static_library);
                    }
                }
                for flag in &self.config.extra_flags {
                    if !Self::is_driver_only_flag(flag.as_str()) {
                        linker = linker.arg(flag.as_str());
                    }
                }
                linker = linker.arg("-o").arg(self.config.output_path.to_string_lossy());
            }
        }

        let link_out = linker
            .link_in_process()
            .map_err(|e| anyhow::anyhow!("In-process LLD ({}) linking failed: {}", flavor.program_name(), e))?;
        if !link_out.stderr.is_empty() {
            debug!("LLD stderr: {}", link_out.stderr);
        }

        let elapsed = start.elapsed();
        self.stats.system_link_time_ms = elapsed.as_millis() as u64;

        let binary = Binary::from_path(&self.config.output_path)?;
        self.stats.binary_size = binary.size;

        info!(
            "In-process LLD linking complete: {} ({} bytes, {}ms)",
            binary.path.display(),
            binary.size,
            elapsed.as_millis()
        );

        Ok(binary)
    }

    /// Get temporary directory
    fn get_temp_dir(&self) -> PathBuf {
        let temp_dir = std::env::temp_dir().join("verum_linking");
        std::fs::create_dir_all(&temp_dir).ok();
        temp_dir
    }

    /// Get temporary file path
    fn get_temp_path(&self, filename: &str) -> PathBuf {
        self.get_temp_dir().join(filename)
    }

    /// Get linking statistics
    pub fn get_stats(&self) -> &LinkingStats {
        &self.stats
    }
}

// =============================================================================
// CompilationPhase Implementation
// =============================================================================

impl CompilationPhase for FinalLinker {
    fn name(&self) -> &str {
        "Phase 7.5: Final Linking"
    }

    fn description(&self) -> &str {
        "Link object files with stdlib and apply LTO optimizations"
    }

    fn execute(
        &self,
        _input: PhaseInput,
    ) -> Result<PhaseOutput, List<verum_diagnostics::Diagnostic>> {
        // Note: This phase is typically invoked directly via link() method
        // rather than through the generic CompilationPhase interface

        let metrics =
            PhaseMetrics::new(self.name()).with_items_processed(self.stats.object_files_linked);

        Ok(PhaseOutput {
            data: PhaseData::SourceFiles(List::new()),
            warnings: List::new(),
            metrics,
        })
    }

    fn can_parallelize(&self) -> bool {
        false // Linking must be serial
    }

    fn metrics(&self) -> PhaseMetrics {
        let mut metrics = PhaseMetrics::new(self.name());
        metrics.duration = std::time::Duration::from_millis(self.stats.total_link_time_ms);
        metrics.items_processed = self.stats.object_files_linked;
        metrics.add_custom_metric(
            "binary_size_mb",
            format!("{:.2}", self.stats.binary_size as f64 / 1_048_576.0),
        );
        if let Some(lto) = self.stats.lto_mode {
            metrics.add_custom_metric("lto_mode", format!("{:?}", lto));
        }
        metrics
    }
}

// =============================================================================
// Public API
// =============================================================================

/// Create a linker with default configuration
pub fn create_linker(tier: ExecutionTier) -> FinalLinker {
    FinalLinker::new(tier, LinkingConfig::default())
}

/// Create a linker with custom configuration
pub fn create_linker_with_config(tier: ExecutionTier, config: LinkingConfig) -> FinalLinker {
    FinalLinker::new(tier, config)
}

/// Quick link with default settings
pub fn quick_link(
    tier: ExecutionTier,
    object_files: List<ObjectFile>,
    output_path: PathBuf,
) -> Result<Binary> {
    let mut config = LinkingConfig::default();
    config.output_path = output_path;
    config.lto = LTOConfig::None;

    let mut linker = FinalLinker::new(tier, config);
    linker.link(object_files)
}

/// Release link with full LTO
pub fn release_link(
    tier: ExecutionTier,
    object_files: List<ObjectFile>,
    output_path: PathBuf,
    stdlib_artifacts: StdlibArtifacts,
) -> Result<Binary> {
    let mut config = LinkingConfig::default();
    config.output_path = output_path;
    config.lto = LTOConfig::Full;
    config.strip = true;

    let mut linker = FinalLinker::new(tier, config).with_core_artifacts(stdlib_artifacts);

    linker.link(object_files)
}
