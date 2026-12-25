//! Linking Infrastructure for Verum
//!
//! This module provides a unified API for linking Verum programs,
//! supporting multiple output formats and link-time optimization.
//!
//! # Architecture
//!
//! ```text
//! ┌─────────────────────────────────────────────────────────────┐
//! │ verum_codegen::link │
//! │ ┌──────────────┐ ┌─────────────┐ ┌──────────────────┐ │
//! │ │ LinkSession │──│ LtoEngine │──│ LinkerBackend │ │
//! │ │ │ │ │ │ (LLD/System) │ │
//! │ └──────────────┘ └─────────────┘ └──────────────────┘ │
//! └─────────────────────────────────────────────────────────────┘
//!  │ │ │
//!  ▼ ▼ ▼
//!  Object Files LLVM Bitcode Native Binary
//! ```
//!
//! # Example
//!
//! ```no_run
//! use verum_codegen::link::{LinkSession, OutputFormat};
//!
//! let session = LinkSession::new()
//!  .output_format(OutputFormat::Executable)
//!  .output("program")
//!  .add_object("main.o")
//!  .add_object("lib.o")
//!  .enable_lto()
//!  .strip_symbols()
//!  .build()?
//!  .link()?;
//! # Ok::<(), verum_codegen::link::LinkError>(())
//! ```

use std::path::{Path, PathBuf};

use thiserror::Error;
use tracing::{info, warn};

pub use verum_llvm::lto::{LtoConfig, LtoMode, ThinLtoCache};
pub use verum_llvm_sys::lld::{LinkerFlavor, LinkerResult};

mod embedded;
pub use embedded::{validate_board, validate_embedded_object};

/// Link errors
#[derive(Debug, Error)]
pub enum LinkError {
    #[error("Linking failed: {message}")]
    LinkFailed { message: String },

    #[error("LTO failed: {message}")]
    LtoFailed { message: String },

    #[error("IO error: {0}")]
    Io(#[from] std::io::Error),

    #[error("Invalid configuration: {0}")]
    InvalidConfig(String),

    #[error("Missing input: no object files provided")]
    NoInputs,

    #[error("Missing output: output path not specified")]
    NoOutput,

    #[error("Backend error: {0}")]
    Backend(String),

    #[error("LLD error: {0}")]
    Lld(#[from] verum_llvm_sys::lld::LinkerError),

    #[error("LLVM error: {0}")]
    Llvm(#[from] verum_llvm::error::LlvmError),
}

/// Result type for link operations
pub type LinkResult<T> = Result<T, LinkError>;

// =============================================================================
// Target Platform for No-Libc Linking
// =============================================================================

/// Target platform for linking.
///
/// Verum uses platform-specific no-libc linking:
/// - **Linux**: Direct syscalls (stable ABI) - no libraries
/// - **macOS**: libSystem.B.dylib only (Apple requirement)
/// - **Windows**: ntdll.dll + kernel32.dll only (no MSVC CRT)
/// - **FreeBSD**: Direct syscalls (stable ABI) - no libraries
/// - **Embedded**: Bare-metal, no OS
///
/// V-LLSI (Verum Low-Level System Interface) Architecture:
/// Verum uses a self-hosted, no-libc runtime architecture with platform-specific
/// system call layers. Each platform has its own syscall/library strategy:
/// - Linux: Direct syscalls via stable ABI (no libraries needed)
/// - macOS: libSystem.B.dylib only (Apple prohibits direct syscalls)
/// - Windows: ntdll.dll + kernel32.dll only (no MSVC/UCRT dependency)
/// - FreeBSD: Direct syscalls via stable ABI
/// - Embedded: Bare-metal, no OS or system libraries
/// All runtime functionality is provided by LLVM intrinsics, core/ stdlib,
/// and platform-specific sys/ modules instead of libc.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub enum Platform {
    /// Linux (direct syscalls via stable ABI)
    #[default]
    Linux,
    /// macOS (libSystem.B.dylib only - Apple prohibits direct syscalls)
    MacOS,
    /// Windows (ntdll.dll + kernel32.dll only, no MSVC/UCRT)
    Windows,
    /// FreeBSD (direct syscalls)
    FreeBSD,
    /// WebAssembly with WASI (WebAssembly System Interface)
    /// Selects the WebAssembly linker. Process services need WASI imports.
    WasmWasi,
    /// WebAssembly without WASI (pure embedded/browser)
    /// No system interface — host provides functionality via @wasm_import.
    WasmEmbedded,
    /// Embedded/bare-metal (no OS, no system libraries)
    Embedded,
}

/// Per-variant projection for [`Platform`].
///
/// `name` is the canonical kebab-case identifier returned by `name()`
/// and accepted by `from_str` (round-trip). `is_unix` flags Linux /
/// macOS / FreeBSD (POSIX-syscall family). `is_wasm` flags both WASM
/// variants. `is_embedded_or_freestanding` flags targets without an
/// OS substrate (Embedded + WasmEmbedded — the bare-metal tier where
/// the runtime cannot rely on dynamic library loading).
#[derive(Debug, Clone, Copy)]
pub struct PlatformMeta {
    pub name: &'static str,
    pub is_unix: bool,
    pub is_wasm: bool,
    pub is_embedded_or_freestanding: bool,
}

impl Platform {
    pub const ALL: &'static [Self] = &[
        Self::Linux,
        Self::MacOS,
        Self::Windows,
        Self::FreeBSD,
        Self::WasmWasi,
        Self::WasmEmbedded,
        Self::Embedded,
    ];

    pub const fn meta(self) -> PlatformMeta {
        match self {
            Self::Linux => PlatformMeta {
                name: "linux",
                is_unix: true,
                is_wasm: false,
                is_embedded_or_freestanding: false,
            },
            Self::MacOS => PlatformMeta {
                name: "macos",
                is_unix: true,
                is_wasm: false,
                is_embedded_or_freestanding: false,
            },
            Self::Windows => PlatformMeta {
                name: "windows",
                is_unix: false,
                is_wasm: false,
                is_embedded_or_freestanding: false,
            },
            Self::FreeBSD => PlatformMeta {
                name: "freebsd",
                is_unix: true,
                is_wasm: false,
                is_embedded_or_freestanding: false,
            },
            Self::WasmWasi => PlatformMeta {
                name: "wasm-wasi",
                is_unix: false,
                is_wasm: true,
                is_embedded_or_freestanding: false,
            },
            Self::WasmEmbedded => PlatformMeta {
                name: "wasm",
                is_unix: false,
                is_wasm: true,
                is_embedded_or_freestanding: true,
            },
            Self::Embedded => PlatformMeta {
                name: "embedded",
                is_unix: false,
                is_wasm: false,
                is_embedded_or_freestanding: true,
            },
        }
    }

    /// Known no-libc ABI, if this compiler can resolve the target.
    pub fn from_triple(triple: &str) -> Option<Self> {
        Self::for_target(triple).ok()
    }

    /// Explicit targets must never inherit the host's libraries or entry point.
    pub fn for_target(triple: &str) -> LinkResult<Self> {
        target_linkage(triple)?.1.ok_or_else(|| {
            LinkError::InvalidConfig(format!("no supported no-libc ABI for target {triple:?}"))
        })
    }

    /// Parse a platform name (kebab-case form returned by `name()`)
    /// back to the typed enum. Closes a drift defect: previously
    /// `name` was present but no inverse mapping existed, so callers
    /// receiving a serialised platform identifier (e.g. from a
    /// build-cache key or audit report) had no symmetric way to
    /// recover the typed form.
    pub fn from_str(s: &str) -> Option<Self> {
        for v in Self::ALL {
            if v.meta().name == s {
                return Some(*v);
            }
        }
        None
    }

    /// Get platform name.
    #[inline]
    pub const fn name(&self) -> &'static str {
        self.meta().name
    }

    /// True for POSIX-syscall family targets (Linux / macOS /
    /// FreeBSD).
    #[inline]
    pub const fn is_unix(&self) -> bool {
        self.meta().is_unix
    }

    /// True for WebAssembly targets (WasmWasi / WasmEmbedded).
    #[inline]
    pub const fn is_wasm(&self) -> bool {
        self.meta().is_wasm
    }

    /// True for targets without an OS substrate (Embedded /
    /// WasmEmbedded — the bare-metal tier where the runtime cannot
    /// rely on dynamic library loading).
    #[inline]
    pub const fn is_embedded_or_freestanding(&self) -> bool {
        self.meta().is_embedded_or_freestanding
    }

    /// Whether PlatformIR implements a process entry for this platform.
    /// A linker for Wasm does not supply a WASI syscall implementation.
    pub const fn has_process_runtime(&self) -> bool {
        match self {
            Self::Linux | Self::MacOS | Self::FreeBSD | Self::Windows => true,
            Self::Embedded | Self::WasmEmbedded | Self::WasmWasi => false,
        }
    }

    /// Detect platform from host.
    pub fn host() -> Self {
        #[cfg(target_os = "linux")]
        {
            Platform::Linux
        }
        #[cfg(target_os = "macos")]
        {
            Platform::MacOS
        }
        #[cfg(target_os = "windows")]
        {
            Platform::Windows
        }
        #[cfg(target_os = "freebsd")]
        {
            Platform::FreeBSD
        }
        #[cfg(not(any(
            target_os = "linux",
            target_os = "macos",
            target_os = "windows",
            target_os = "freebsd"
        )))]
        {
            Platform::Linux
        } // Default to Linux for unknown platforms
    }
}

/// Resolve the driver and ABI together. Some object formats can be linked
/// without providing a Verum runtime for that operating system.
fn target_linkage(triple: &str) -> LinkResult<(LinkerFlavor, Option<Platform>)> {
    use verum_llvm::targets::{Target, TargetMachine, TargetTriple};

    let invalid = || LinkError::InvalidConfig(format!("unsupported linker target {triple:?}"));
    if triple.is_empty()
        || triple
            .bytes()
            .any(|c| !c.is_ascii_alphanumeric() && !b"-_.".contains(&c))
    {
        return Err(invalid());
    }
    crate::llvm::target_triple::initialize_targets();
    let normalized = TargetMachine::normalize_triple(&TargetTriple::create(triple));
    Target::from_triple(&normalized).map_err(|e| {
        LinkError::InvalidConfig(format!("unsupported linker target {triple:?}: {e}"))
    })?;
    let canonical = normalized.as_str().to_str().map_err(|_| invalid())?;
    let mut parts = canonical.splitn(4, '-');
    let arch = parts.next().unwrap_or_default();
    let vendor = parts.next().unwrap_or_default();
    let os = parts.next().unwrap_or_default();
    let env = parts.next().unwrap_or_default();
    // Darwin and BSD frequently include the deployment version in the OS field.
    let base = os.trim_end_matches(|c: char| c.is_ascii_digit() || c == '.');
    let version = &os[base.len()..];
    if !version.is_empty() && version.split('.').any(str::is_empty) {
        return Err(invalid());
    }
    use LinkerFlavor::{Coff, Elf, MachO, Wasm};
    let (driver, platform) = match (arch, base) {
        ("wasm32" | "wasm64", "wasi" | "wasip") => (Wasm, Some(Platform::WasmWasi)),
        ("wasm32" | "wasm64", "" | "unknown" | "none") => (Wasm, Some(Platform::WasmEmbedded)),
        ("wasm32" | "wasm64", _) => return Err(invalid()),
        (_, "windows") => (Coff, Some(Platform::Windows)),
        (_, "macos" | "macosx" | "darwin") => (MachO, Some(Platform::MacOS)),
        (_, "ios" | "tvos" | "watchos" | "xros") => (MachO, None),
        (_, "linux") => (Elf, Some(Platform::Linux)),
        (_, "freebsd") => (Elf, Some(Platform::FreeBSD)),
        (_, "openbsd" | "netbsd" | "dragonfly") => (Elf, None),
        (_, "none") if version.is_empty() && matches!(env, "" | "elf" | "eabi" | "eabihf") => {
            (Elf, Some(Platform::Embedded))
        }
        (_, "unknown") if matches!(env, "elf" | "eabi" | "eabihf") => {
            (Elf, Some(Platform::Embedded))
        }
        (_, "") if vendor == "none" || matches!(arch, "bpf" | "bpfel" | "bpfeb") => {
            (Elf, Some(Platform::Embedded))
        }
        _ => return Err(invalid()),
    };
    // Explicit object format suffixes take precedence in LLVM. Never send
    // objects of a different format to the platform's default driver.
    match env.rsplit('-').next().unwrap_or_default() {
        "coff" | "msvc" if driver != Coff => Err(invalid()),
        "macho" if driver != MachO => Err(invalid()),
        "elf" if driver != Elf => Err(invalid()),
        "wasm" if driver != Wasm => Err(invalid()),
        "xcoff" | "goff" | "spirv" | "dxcontainer" => Err(invalid()),
        _ => Ok((driver, platform)),
    }
}

/// Resolve an explicit target before opening inputs or invoking the linker.
pub fn linker_flavor_for_target(
    triple: &str,
    runtime: Option<Platform>,
) -> LinkResult<LinkerFlavor> {
    let (driver, platform) = target_linkage(triple)?;
    if let Some(runtime) = runtime
        && platform != Some(runtime)
    {
        return Err(LinkError::InvalidConfig(format!(
            "target {triple:?} is incompatible with the {} runtime",
            runtime.name()
        )));
    }
    Ok(driver)
}

// =============================================================================
// No-Libc Linking Configuration (V-LLSI Architecture)
// =============================================================================

/// Platform-specific linking configuration for no-libc builds.
///
/// Verum uses a fully self-contained runtime without libc dependency.
/// All runtime functionality is provided by:
/// - LLVM intrinsics for math (llvm.sin.f32, llvm.sqrt.f64, etc.)
/// - /core/ for runtime (threads, memory, I/O)
/// - /core/sys/ for platform-specific syscalls
///
/// V-LLSI Architecture - No-libc linking:
/// Verum compiles with a fully self-contained runtime. System functionality
/// comes from LLVM intrinsics (math ops), core/ stdlib (threads, memory, I/O),
/// and core/sys/ platform-specific syscall wrappers. No libc or C runtime
/// is linked. Platform-specific libraries are minimal:
/// - Linux: none (raw syscalls)
/// - macOS: libSystem.B.dylib (Apple requirement)
/// - Windows: ntdll.dll + kernel32.dll
/// - Embedded: none (bare-metal)
#[derive(Debug, Clone)]
pub struct NoLibcConfig {
    /// Target platform
    pub platform: Platform,
    /// Entry point symbol
    pub entry_point: String,
    /// Libraries to link (only system libraries, not libc)
    pub libraries: Vec<String>,
    /// Linker flags
    pub flags: Vec<String>,
    /// Optional compiler-rt **builtins** archive to link as a
    /// compiler-support fallback (NOT libc).
    ///
    /// The builtins archive (`libclang_rt.osx.a` on Darwin,
    /// `libclang_rt.builtins-<arch>.a` on Linux) implements the
    /// soft-int / soft-float helpers LLVM lowers certain operations to
    /// (`__divti3`, `__floattidf`, `__fixdfti`, …).  It is *compiler
    /// support*, not the C library: it declares no libc symbols and
    /// pulls no libc dependency.  As a static archive its members are
    /// resolved on demand, so linking it is inert unless codegen
    /// actually emits a builtin call — which, per the #28 audit, no
    /// Verum program does on Darwin today (the register model is
    /// uniform-i64, so `Int128` division never reaches native
    /// `__divti3`).  Kept as an opt-in fallback so the moment codegen
    /// *does* emit an i128 libcall (or a backend lowers one at some
    /// optimisation level) the symbol resolves structurally rather
    /// than failing the `-nostdlib` link.  `None` = don't link it.
    pub builtins_archive: Option<PathBuf>,
}

impl NoLibcConfig {
    /// Flags understood by a linker acting directly on object files. Compiler
    /// drivers alone inject startup objects and implicit libraries.
    pub fn linker_flags(&self) -> impl Iterator<Item = &str> {
        self.flags.iter().map(String::as_str)
            .filter(|flag| !matches!(*flag, "-nostartfiles" | "-nostdlib" | "-nodefaultlibs"))
    }

    /// Create Linux no-libc linking configuration.
    ///
    /// Linux uses direct syscalls via the stable kernel ABI.
    /// Entry point: _start (from /core/sys/init.vr)
    /// No external libraries required.
    pub fn linux() -> Self {
        Self {
            platform: Platform::Linux,
            builtins_archive: None,
            entry_point: "_start".to_string(),
            libraries: vec![
                // NO libc, NO libm, NO pthread
                // All functionality via direct syscalls
            ],
            flags: vec![
                "-nostdlib".to_string(),
                "-nostartfiles".to_string(),
                "--gc-sections".to_string(),
                // Keep differently protected PT_LOADs on disjoint file pages.
                // In particular a BSS-only segment must be writable after RELRO.
                "-z".to_string(),
                "separate-loadable-segments".to_string(),
            ],
        }
    }

    /// Create macOS no-libc linking configuration.
    ///
    /// macOS prohibits direct syscalls - must use libSystem.B.dylib.
    /// This is the minimal system library on macOS.
    /// Entry point: main (via dyld)
    pub fn macos() -> Self {
        Self {
            platform: Platform::MacOS,
            builtins_archive: None,
            entry_point: "main".to_string(),
            libraries: vec![
                // Only libSystem - minimal system library
                "System".to_string(), // libSystem.B.dylib
            ],
            flags: vec![
                "-nostdlib".to_string(),
                // Link only with libSystem
                "-lSystem".to_string(),
                // NO unconditional Metal/Foundation/objc here: GPU
                // framework links are gated by the post-globaldce
                // `needs_metal` probe (#100) and flow through
                // `LinkingConfig.extra_flags` — an unconditional
                // preset re-bloated LC_LOAD_DYLIB for every binary.
            ],
        }
    }

    /// Create Windows no-libc linking configuration.
    ///
    /// Windows uses IAT imports from ntdll.dll and kernel32.dll only.
    /// Entry point: mainCRTStartup
    /// NO MSVC CRT, NO UCRT.
    pub fn windows() -> Self {
        Self {
            platform: Platform::Windows,
            builtins_archive: None,
            entry_point: "mainCRTStartup".to_string(),
            libraries: vec![
                // NT Native API and basic kernel functions
                "ntdll".to_string(),
                "kernel32".to_string(),
                // NO msvcrt, NO ucrt, NO other CRT
            ],
            flags: vec![
                "/NODEFAULTLIB".to_string(),
                "/ENTRY:mainCRTStartup".to_string(),
                "/SUBSYSTEM:CONSOLE".to_string(),
                // Dead-code elimination for smaller binaries
                "/OPT:REF".to_string(),
                "/OPT:ICF".to_string(),
            ],
        }
    }

    /// Create Windows linking configuration for GUI (no console window).
    ///
    /// Used when the binary is a Win32 GUI application — `/SUBSYSTEM:WINDOWS`
    /// tells the loader to skip console allocation, so launching the
    /// .exe by double-clicking or via `CreateProcess` does not flash
    /// a console window. The runtime's `print()` / stdout helpers
    /// gracefully degrade in this mode (see `verum_os_write` IR in
    /// `platform_ir.rs::emit_verum_os_write` — null/invalid stdout
    /// handle short-circuits to a no-op rather than blocking).
    pub fn windows_gui() -> Self {
        let mut cfg = Self::windows();
        cfg.flags.retain(|f| !f.starts_with("/SUBSYSTEM:"));
        cfg.flags.push("/SUBSYSTEM:WINDOWS".to_string());
        cfg
    }

    /// Create a Windows linking configuration with an explicit
    /// subsystem flag.
    ///
    /// `subsystem_flag` must be either `"CONSOLE"` or `"WINDOWS"` (the
    /// literals accepted by `link.exe` / `lld-link`'s `/SUBSYSTEM:`
    /// argument). Other values are passed through verbatim — keep
    /// the manifest / CLI parser tight upstream so this stays a
    /// closed enum in practice.
    ///
    /// The CLI's `WindowsSubsystem` enum (`verum_cli::config`)
    /// produces these flags via `WindowsSubsystem::as_link_flag`;
    /// see #29 for the end-to-end manifest-knob + CLI-flag wiring.
    pub fn windows_with_subsystem(subsystem_flag: &str) -> Self {
        let mut cfg = Self::windows();
        cfg.flags.retain(|f| !f.starts_with("/SUBSYSTEM:"));
        cfg.flags.push(format!("/SUBSYSTEM:{}", subsystem_flag));
        cfg
    }

    /// Create FreeBSD no-libc linking configuration.
    ///
    /// FreeBSD uses direct syscalls similar to Linux.
    pub fn freebsd() -> Self {
        Self {
            platform: Platform::FreeBSD,
            builtins_archive: None,
            entry_point: "_start".to_string(),
            libraries: vec![],
            flags: vec![
                "-nostdlib".to_string(),
                "-nostartfiles".to_string(),
                "--gc-sections".to_string(),
            ],
        }
    }

    /// Create embedded/bare-metal linking configuration.
    ///
    /// Embedded targets have no OS and no system libraries.
    /// The board owns startup and the entry point. No CPU-specific default
    /// and no C driver arguments are valid for a raw LLD invocation.
    pub fn embedded() -> Self {
        Self {
            platform: Platform::Embedded,
            builtins_archive: None,
            entry_point: Default::default(),
            libraries: vec![],
            flags: vec![],
        }
    }

    /// Create WASM-WASI linking configuration.
    ///
    /// Uses WASI (WebAssembly System Interface) for I/O, filesystem, clocks.
    /// Entry point: _start (WASI convention).
    /// Linked with wasm-ld (LLVM LLD WASM flavor).
    pub fn wasm_wasi() -> Self {
        Self {
            platform: Platform::WasmWasi,
            builtins_archive: None,
            entry_point: "_start".to_string(),
            libraries: vec![
                // No libraries — WASI imports are resolved by the runtime
            ],
            flags: vec![
                "--no-entry".to_string(), // For library modules; removed for executables
                "--export-all".to_string(),
                "--allow-undefined".to_string(), // WASI imports resolved at runtime
                "--gc-sections".to_string(),
            ],
        }
    }

    /// Create WASM embedded linking configuration.
    ///
    /// No WASI — pure WASM module for browser or custom host.
    /// Host provides functionality via @wasm_import.
    pub fn wasm_embedded() -> Self {
        Self {
            platform: Platform::WasmEmbedded,
            builtins_archive: None,
            entry_point: "main".to_string(),
            libraries: vec![],
            flags: vec![
                "--no-entry".to_string(),
                "--export-all".to_string(),
                "--allow-undefined".to_string(),
                "--gc-sections".to_string(),
            ],
        }
    }

    /// Get no-libc configuration for the given platform.
    pub fn for_platform(platform: Platform) -> Self {
        match platform {
            Platform::Linux => Self::linux(),
            Platform::MacOS => Self::macos(),
            Platform::Windows => Self::windows(),
            Platform::FreeBSD => Self::freebsd(),
            Platform::WasmWasi => Self::wasm_wasi(),
            Platform::WasmEmbedded => Self::wasm_embedded(),
            Platform::Embedded => Self::embedded(),
        }
    }

    /// Get no-libc configuration for the host platform.
    pub fn for_host() -> Self {
        Self::for_platform(Platform::host())
    }

    /// Attach a compiler-rt builtins archive to this config (builder
    /// form).  See [`NoLibcConfig::builtins_archive`].
    pub fn with_builtins_archive(mut self, archive: Option<PathBuf>) -> Self {
        self.builtins_archive = archive;
        self
    }

    /// Gate for the full `-nostdlib` cc-driver path (#28
    /// NOSTDLIB-CC-DRIVER-1).
    ///
    /// The canonical no-libc flag authority is `NoLibcConfig`, but the
    /// cc-driver fallback (and the primary macOS link path) still lets
    /// the driver add its default crt/libc.  Flipping that on by
    /// default is the *closing* item of the no-libc punch list; until
    /// the remaining blockers land (Linux `strtod` / `setjmp` bodies,
    /// native DNS resolver) it is opt-in via `VERUM_NOSTDLIB_CC_DRIVER`.
    ///
    /// Audited-clear as of #28 on Darwin: `-nostdlib -lSystem` links a
    /// correct, libSystem-only binary today because codegen emits zero
    /// compiler-rt builtins (uniform-i64 register model — `Int128`
    /// division never reaches native `__divti3`) and every other
    /// undefined symbol (`memcpy`, `sin`, `pthread_*`, the syscall
    /// wrappers) lives in libSystem, which `-lSystem` re-provides.
    pub fn nostdlib_cc_driver_enabled() -> bool {
        std::env::var("VERUM_NOSTDLIB_CC_DRIVER")
            .map(|v| v != "0" && !v.is_empty())
            .unwrap_or(false)
    }

    /// Locate target compiler support for operations such as 128-bit division.
    /// An explicit SDK is authoritative. Never combine a stale resource
    /// directory with a different LLVM, or a Linux archive with FreeBSD.
    pub fn compiler_rt_builtins_archive(triple: &str) -> Option<PathBuf> {
        // Target names also become path components in the per-target layout.
        if !triple
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"-_.".contains(&b))
        {
            return None;
        }
        let platform = Platform::from_triple(triple)?;
        if !matches!(
            platform,
            Platform::MacOS | Platform::Linux | Platform::FreeBSD
        ) {
            return None;
        }
        let arch = triple.split('-').next().filter(|arch| !arch.is_empty())?;
        let resource = match std::env::var_os("VERUM_LLVM_DIR") {
            Some(prefix) => {
                let prefix = PathBuf::from(prefix);
                if !prefix.is_absolute() {
                    return None;
                }
                let (major, _) = verum_llvm::LLVM_VERSION.split_once('.')?;
                prefix.join("lib/clang").join(major)
            }
            None => {
                // Ask the active compiler for its own resource directory. Apple
                // ships compiler-rt with the selected system developer tools.
                let clang = std::process::Command::new("clang")
                    .arg("-print-resource-dir")
                    .output()
                    .ok()?;
                if !clang.status.success() {
                    return None;
                }
                let root = PathBuf::from(std::str::from_utf8(&clang.stdout).ok()?.trim());
                if !root.is_absolute() {
                    return None;
                }
                root
            }
        };
        let lib = resource.join("lib");
        let archive = match platform {
            Platform::MacOS => lib.join("darwin/libclang_rt.osx.a"),
            Platform::Linux | Platform::FreeBSD => {
                // LLVM can be installed with per-target runtime directories.
                let exact = lib.join(triple).join("libclang_rt.builtins.a");
                if exact.is_file() {
                    return Some(exact);
                }
                let os = if platform == Platform::FreeBSD {
                    "freebsd"
                } else {
                    "linux"
                };
                lib.join(os).join(format!("libclang_rt.builtins-{arch}.a"))
            }
            _ => return None,
        };
        archive.is_file().then_some(archive)
    }
}

// =============================================================================
// Output Formats
// =============================================================================

/// Output format
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum OutputFormat {
    /// Executable binary
    #[default]
    Executable,
    /// Shared library (.so, .dylib, .dll)
    SharedLibrary,
    /// Static library (.a, .lib)
    StaticLibrary,
    /// Relocatable object file (.o)
    Object,
    /// WebAssembly module (.wasm)
    Wasm,
}

/// Per-variant projection for [`OutputFormat`].
///
/// `name` is the canonical kebab-case identifier; `is_linkable` flags
/// formats that downstream link steps can consume as input
/// (Object, StaticLibrary). `unix_extension` is the platform-
/// independent extension (without the leading dot); for executables
/// it's empty (the binary extension is platform-derived). For
/// SharedLibrary the extension also varies per-platform — `"so"` is
/// the Linux/Unix default; macOS uses `"dylib"`, Windows `"dll"`.
#[derive(Debug, Clone, Copy)]
pub struct OutputFormatMeta {
    pub name: &'static str,
    pub unix_extension: &'static str,
    pub is_linkable: bool,
}

impl OutputFormat {
    pub const ALL: &'static [Self] = &[
        Self::Executable,
        Self::SharedLibrary,
        Self::StaticLibrary,
        Self::Object,
        Self::Wasm,
    ];

    pub const fn meta(self) -> OutputFormatMeta {
        match self {
            Self::Executable => OutputFormatMeta {
                name: "executable",
                unix_extension: "",
                is_linkable: false,
            },
            Self::SharedLibrary => OutputFormatMeta {
                name: "shared-library",
                unix_extension: "so",
                is_linkable: false,
            },
            Self::StaticLibrary => OutputFormatMeta {
                name: "static-library",
                unix_extension: "a",
                is_linkable: true,
            },
            Self::Object => OutputFormatMeta {
                name: "object",
                unix_extension: "o",
                is_linkable: true,
            },
            Self::Wasm => OutputFormatMeta {
                name: "wasm",
                unix_extension: "wasm",
                is_linkable: false,
            },
        }
    }

    pub fn from_str(s: &str) -> Option<Self> {
        for v in Self::ALL {
            if v.meta().name == s {
                return Some(*v);
            }
        }
        None
    }

    #[inline]
    pub const fn as_str(&self) -> &'static str {
        self.meta().name
    }

    /// Default Unix file extension (without the leading dot).
    /// Empty for `Executable` since the binary extension is
    /// platform-derived (`""` on Unix, `"exe"` on Windows). For
    /// `SharedLibrary` this returns `"so"` — callers wanting
    /// macOS `"dylib"` or Windows `"dll"` must consult the
    /// `Platform`.
    #[inline]
    pub const fn unix_extension(&self) -> &'static str {
        self.meta().unix_extension
    }

    /// True for output formats that downstream link steps can
    /// consume as input (`Object`, `StaticLibrary`).
    #[inline]
    pub const fn is_linkable(&self) -> bool {
        self.meta().is_linkable
    }
}

/// Input file type
#[derive(Debug, Clone)]
pub enum InputFile {
    /// Native object file (.o)
    Object(PathBuf),
    /// Static library (.a)
    Archive(PathBuf),
    /// LLVM bitcode (.bc) for LTO
    Bitcode(PathBuf),
    /// LLVM IR text (.ll)
    LlvmIr(PathBuf),
    /// Library by name (resolved via search paths)
    Library(String),
}

/// Discriminator-only kind for [`InputFile`].
///
/// `Object` / `Archive` / `Bitcode` / `LlvmIr` carry `PathBuf`
/// payloads (a fully-qualified path the linker reads from disk);
/// `Library` carries a `String` (a library *name* the linker
/// resolves through `-L` search paths). The kind enum is zero-
/// sized so callers iterating the link-input surface (for telemetry
/// / docs / dispatch) don't supply path / name data.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum InputFileKind {
    Object,
    Archive,
    Bitcode,
    LlvmIr,
    Library,
}

/// Per-kind projection for [`InputFileKind`].
///
/// `name` is the canonical short identifier; `extension` is the
/// conventional file-suffix the input typically carries (without
/// the leading dot — empty for `Library` which is name-resolved
/// rather than path-resolved). `is_path_based` flags the four
/// path-carrying kinds (Object/Archive/Bitcode/LlvmIr); `Library`
/// is the unique name-based variant. `is_lto_input` flags
/// `Bitcode` and `LlvmIr` — both LLVM intermediate representations
/// the LTO pipeline can re-codegen from.
#[derive(Debug, Clone, Copy)]
pub struct InputFileKindMeta {
    pub name: &'static str,
    pub extension: &'static str,
    pub is_path_based: bool,
    pub is_lto_input: bool,
}

impl InputFileKind {
    pub const ALL: &'static [Self] = &[
        Self::Object,
        Self::Archive,
        Self::Bitcode,
        Self::LlvmIr,
        Self::Library,
    ];

    pub const fn meta(self) -> InputFileKindMeta {
        match self {
            Self::Object => InputFileKindMeta {
                name: "object",
                extension: "o",
                is_path_based: true,
                is_lto_input: false,
            },
            Self::Archive => InputFileKindMeta {
                name: "archive",
                extension: "a",
                is_path_based: true,
                is_lto_input: false,
            },
            Self::Bitcode => InputFileKindMeta {
                name: "bitcode",
                extension: "bc",
                is_path_based: true,
                is_lto_input: true,
            },
            Self::LlvmIr => InputFileKindMeta {
                name: "llvm-ir",
                extension: "ll",
                is_path_based: true,
                is_lto_input: true,
            },
            Self::Library => InputFileKindMeta {
                name: "library",
                extension: "",
                is_path_based: false,
                is_lto_input: false,
            },
        }
    }

    #[inline]
    pub const fn name(&self) -> &'static str {
        self.meta().name
    }

    pub fn from_str(s: &str) -> Option<Self> {
        for k in Self::ALL {
            if k.meta().name == s {
                return Some(*k);
            }
        }
        None
    }

    /// Conventional file extension (without leading dot). Empty
    /// for `Library` — that variant carries a name, not a path.
    #[inline]
    pub const fn extension(&self) -> &'static str {
        self.meta().extension
    }

    /// True for the four path-carrying kinds (Object / Archive /
    /// Bitcode / LlvmIr). `Library` is the unique name-based
    /// variant — exact complement.
    #[inline]
    pub const fn is_path_based(&self) -> bool {
        self.meta().is_path_based
    }

    /// True for `Bitcode` and `LlvmIr` — the two LLVM intermediate
    /// representations the LTO pipeline can re-codegen from.
    #[inline]
    pub const fn is_lto_input(&self) -> bool {
        self.meta().is_lto_input
    }
}

impl InputFile {
    /// Discriminator-only kind for telemetry / dispatch.
    pub fn kind(&self) -> InputFileKind {
        match self {
            Self::Object(_) => InputFileKind::Object,
            Self::Archive(_) => InputFileKind::Archive,
            Self::Bitcode(_) => InputFileKind::Bitcode,
            Self::LlvmIr(_) => InputFileKind::LlvmIr,
            Self::Library(_) => InputFileKind::Library,
        }
    }
}

impl InputFile {
    pub fn object(path: impl AsRef<Path>) -> Self {
        Self::Object(path.as_ref().to_path_buf())
    }

    pub fn archive(path: impl AsRef<Path>) -> Self {
        Self::Archive(path.as_ref().to_path_buf())
    }

    pub fn bitcode(path: impl AsRef<Path>) -> Self {
        Self::Bitcode(path.as_ref().to_path_buf())
    }

    pub fn library(name: impl AsRef<str>) -> Self {
        Self::Library(name.as_ref().to_string())
    }
}

/// Link configuration
#[derive(Debug, Clone)]
pub struct LinkConfig {
    /// Output format
    pub output_format: OutputFormat,
    /// Output file path
    pub output: PathBuf,
    /// Input files
    pub inputs: Vec<InputFile>,
    /// Library search paths
    pub library_paths: Vec<PathBuf>,
    /// Entry point symbol (for executables)
    pub entry_point: Option<String>,
    /// Exported symbols
    pub exports: Vec<String>,
    /// Shared library soname
    pub soname: Option<String>,
    /// Strip symbols
    pub strip: bool,
    /// Strip debug info only
    pub strip_debug: bool,
    /// Position-independent executable
    pub pie: bool,
    /// Static linking
    pub static_link: bool,
    /// GC unused sections
    pub gc_sections: bool,
    /// Enable LTO
    pub lto: Option<LtoConfig>,
    /// Target triple
    pub target_triple: Option<String>,
    /// Linker script
    pub linker_script: Option<PathBuf>,
    /// Board startup containing the reset entry and a reference to verum_main.
    pub startup_object: Option<PathBuf>,
    /// rpaths
    pub rpaths: Vec<PathBuf>,
    /// Extra linker arguments
    pub extra_args: Vec<String>,
    /// Verbose output
    pub verbose: bool,
}

impl Default for LinkConfig {
    fn default() -> Self {
        Self {
            output_format: OutputFormat::Executable,
            output: PathBuf::new(),
            inputs: Vec::new(),
            library_paths: Vec::new(),
            entry_point: None,
            exports: Vec::new(),
            soname: None,
            strip: false,
            strip_debug: false,
            pie: false,
            static_link: false,
            gc_sections: true,
            lto: None,
            target_triple: None,
            linker_script: None,
            startup_object: None,
            rpaths: Vec::new(),
            extra_args: Vec::new(),
            verbose: false,
        }
    }
}

/// Link session builder
#[derive(Default)]
pub struct LinkSession {
    config: LinkConfig,
    runtime: Option<Platform>,
}

impl LinkSession {
    /// Create new link session
    pub fn new() -> Self {
        Self::default()
    }

    /// Set output format
    pub fn output_format(mut self, format: OutputFormat) -> Self {
        self.config.output_format = format;
        self
    }

    /// Set output path
    pub fn output(mut self, path: impl AsRef<Path>) -> Self {
        self.config.output = path.as_ref().to_path_buf();
        self
    }

    /// Add object file
    pub fn add_object(mut self, path: impl AsRef<Path>) -> Self {
        self.config
            .inputs
            .push(InputFile::Object(path.as_ref().to_path_buf()));
        self
    }

    /// Add multiple object files
    pub fn add_objects<I, P>(mut self, paths: I) -> Self
    where
        I: IntoIterator<Item = P>,
        P: AsRef<Path>,
    {
        for path in paths {
            self.config
                .inputs
                .push(InputFile::Object(path.as_ref().to_path_buf()));
        }
        self
    }

    /// Add static library archive
    pub fn add_archive(mut self, path: impl AsRef<Path>) -> Self {
        self.config
            .inputs
            .push(InputFile::Archive(path.as_ref().to_path_buf()));
        self
    }

    /// Add bitcode file for LTO
    pub fn add_bitcode(mut self, path: impl AsRef<Path>) -> Self {
        self.config
            .inputs
            .push(InputFile::Bitcode(path.as_ref().to_path_buf()));
        self
    }

    /// Add library by name
    pub fn add_library(mut self, name: impl AsRef<str>) -> Self {
        self.config
            .inputs
            .push(InputFile::Library(name.as_ref().to_string()));
        self
    }

    /// Add multiple libraries
    pub fn add_libraries<I, S>(mut self, names: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        for name in names {
            self.config
                .inputs
                .push(InputFile::Library(name.as_ref().to_string()));
        }
        self
    }

    /// Add library search path
    pub fn add_library_path(mut self, path: impl AsRef<Path>) -> Self {
        self.config.library_paths.push(path.as_ref().to_path_buf());
        self
    }

    /// Add multiple library search paths
    pub fn add_library_paths<I, P>(mut self, paths: I) -> Self
    where
        I: IntoIterator<Item = P>,
        P: AsRef<Path>,
    {
        for path in paths {
            self.config.library_paths.push(path.as_ref().to_path_buf());
        }
        self
    }

    /// Set entry point
    pub fn entry_point(mut self, symbol: impl AsRef<str>) -> Self {
        self.config.entry_point = Some(symbol.as_ref().to_string());
        self
    }

    /// Add exported symbol
    pub fn export_symbol(mut self, symbol: impl AsRef<str>) -> Self {
        self.config.exports.push(symbol.as_ref().to_string());
        self
    }

    /// Set soname for shared library
    pub fn soname(mut self, name: impl AsRef<str>) -> Self {
        self.config.soname = Some(name.as_ref().to_string());
        self
    }

    /// Enable symbol stripping
    pub fn strip_symbols(mut self) -> Self {
        self.config.strip = true;
        self
    }

    /// Strip debug info only
    pub fn strip_debug_info(mut self) -> Self {
        self.config.strip_debug = true;
        self
    }

    /// Enable position-independent executable
    pub fn pie(mut self) -> Self {
        self.config.pie = true;
        self
    }

    /// Enable static linking
    pub fn static_link(mut self) -> Self {
        self.config.static_link = true;
        self
    }

    /// Disable GC of unused sections
    pub fn no_gc_sections(mut self) -> Self {
        self.config.gc_sections = false;
        self
    }

    /// Enable LTO with default configuration
    pub fn enable_lto(mut self) -> Self {
        self.config.lto = Some(LtoConfig::default());
        self
    }

    /// Enable ThinLTO
    pub fn enable_thin_lto(mut self) -> Self {
        self.config.lto = Some(LtoConfig::new(LtoMode::Thin));
        self
    }

    /// Enable ThinLTO with cache
    pub fn enable_thin_lto_with_cache(mut self, cache_dir: impl AsRef<Path>) -> Self {
        self.config.lto = Some(LtoConfig::thin_with_cache(cache_dir));
        self
    }

    /// Enable Full LTO
    pub fn enable_full_lto(mut self) -> Self {
        self.config.lto = Some(LtoConfig::new(LtoMode::Full));
        self
    }

    /// Set LTO configuration
    pub fn lto_config(mut self, config: LtoConfig) -> Self {
        self.config.lto = Some(config);
        self
    }

    /// Set target triple
    pub fn target(mut self, triple: impl AsRef<str>) -> Self {
        self.config.target_triple = Some(triple.as_ref().to_string());
        self
    }

    /// Set linker script
    pub fn linker_script(mut self, path: impl AsRef<Path>) -> Self {
        self.config.linker_script = Some(path.as_ref().to_path_buf());
        self
    }

    /// Supply board startup separately from the compiler-generated objects.
    pub fn startup_object(mut self, path: impl AsRef<Path>) -> Self {
        self.config.startup_object = Some(path.as_ref().to_path_buf());
        self
    }

    /// Add rpath
    pub fn rpath(mut self, path: impl AsRef<Path>) -> Self {
        self.config.rpaths.push(path.as_ref().to_path_buf());
        self
    }

    /// Add extra linker argument
    pub fn extra_arg(mut self, arg: impl AsRef<str>) -> Self {
        self.config.extra_args.push(arg.as_ref().to_string());
        self
    }

    /// Enable verbose output
    pub fn verbose(mut self) -> Self {
        self.config.verbose = true;
        self
    }

    // =========================================================================
    // No-Libc Configuration (V-LLSI Architecture)
    // =========================================================================

    /// Apply no-libc linking configuration for the target platform.
    ///
    /// This configures the linker to produce a self-contained binary without
    /// libc dependency. Platform-specific behavior:
    ///
    /// - **Linux**: Direct syscalls, no libraries
    /// - **macOS**: libSystem.B.dylib only (Apple requirement)
    /// - **Windows**: ntdll.dll + kernel32.dll only (no CRT)
    /// - **FreeBSD**: Direct syscalls, no libraries
    /// - **Embedded**: Bare-metal, no OS
    ///
    /// # Example
    ///
    /// ```no_run
    /// use verum_codegen::link::{LinkSession, Platform, OutputFormat};
    ///
    /// let session = LinkSession::new()
    ///  .output_format(OutputFormat::Executable)
    ///  .output("program")
    ///  .add_object("main.o")
    ///  .with_no_libc(Platform::Linux)
    ///  .build()?
    ///  .link()?;
    /// # Ok::<(), verum_codegen::link::LinkError>(())
    /// ```
    pub fn with_no_libc(self, platform: Platform) -> Self {
        self.apply_no_libc_config(NoLibcConfig::for_platform(platform))
    }

    /// Apply no-libc configuration for the host platform.
    pub fn with_no_libc_host(self) -> Self {
        self.apply_no_libc_config(NoLibcConfig::for_host())
    }

    /// Apply no-libc configuration with an explicit Windows subsystem
    /// flag. On non-Windows platforms `subsystem_flag` is ignored
    /// (the same `for_platform` config applies). On Windows the
    /// flag selects between `/SUBSYSTEM:CONSOLE` (default,
    /// `subsystem_flag = "CONSOLE"`) and `/SUBSYSTEM:WINDOWS`
    /// (`subsystem_flag = "WINDOWS"`).
    ///
    /// The CLI / manifest pipeline routes through this entry point
    /// so a single `verum build` invocation produces the correct
    /// `.exe` for either subsystem without further branching.
    pub fn with_no_libc_subsystem(self, platform: Platform, subsystem_flag: &str) -> Self {
        let cfg = if matches!(platform, Platform::Windows) {
            NoLibcConfig::windows_with_subsystem(subsystem_flag)
        } else {
            NoLibcConfig::for_platform(platform)
        };
        self.apply_no_libc_config(cfg)
    }

    /// Apply a custom no-libc configuration.
    pub fn apply_no_libc_config(mut self, config: NoLibcConfig) -> Self {
        self.runtime = Some(config.platform);
        if !config.entry_point.is_empty() && self.config.entry_point.is_none() {
            self.config.entry_point = Some(config.entry_point);
        }

        // Enable static linking (no runtime library resolution)
        self.config.static_link = true;

        // Add system libraries (minimal set per platform)
        for lib in config.libraries {
            self.config.inputs.push(InputFile::Library(lib));
        }

        self.config.extra_args.extend(config.flags);

        // Store target info if not already set
        if self.config.target_triple.is_none() {
            self.config.target_triple = Some(match config.platform {
                Platform::Linux => "x86_64-unknown-linux-gnu".to_string(),
                Platform::MacOS => "x86_64-apple-darwin".to_string(),
                Platform::Windows => "x86_64-pc-windows-msvc".to_string(),
                Platform::FreeBSD => "x86_64-unknown-freebsd".to_string(),
                Platform::WasmWasi => "wasm32-wasi".to_string(),
                Platform::WasmEmbedded => "wasm32-unknown-unknown".to_string(),
                Platform::Embedded => return self, // Board targets are never inferred.
            });
        }

        self
    }

    /// Build and validate the link session
    pub fn build(self) -> LinkResult<PreparedLink> {
        if self.config.inputs.is_empty() {
            return Err(LinkError::NoInputs);
        }

        if self.config.output.as_os_str().is_empty() {
            return Err(LinkError::NoOutput);
        }

        let flavor = match self.config.target_triple.as_deref() {
            Some(triple) => linker_flavor_for_target(triple, self.runtime)?,
            None if self.runtime == Some(Platform::Embedded) => {
                return Err(LinkError::InvalidConfig(
                    "bare-metal linking requires an explicit target triple".into(),
                ));
            }
            None if self.config.output_format == OutputFormat::Wasm => LinkerFlavor::Wasm,
            None => LinkerFlavor::native(),
        };
        if self.config.output_format == OutputFormat::Wasm && flavor != LinkerFlavor::Wasm {
            return Err(LinkError::InvalidConfig(
                "Wasm output requires a WebAssembly target".into(),
            ));
        }

        Ok(PreparedLink {
            flavor,
            config: self.config,
        })
    }
}

/// Prepared link session ready for execution
pub struct PreparedLink {
    flavor: LinkerFlavor,
    config: LinkConfig,
}

impl PreparedLink {
    /// The driver selected during validation, shared by direct and LTO links.
    pub fn linker_flavor(&self) -> LinkerFlavor {
        self.flavor
    }

    /// Get the configuration
    pub fn config(&self) -> &LinkConfig {
        &self.config
    }

    /// Perform the link
    pub fn link(self) -> LinkResult<LinkOutput> {
        info!(
            "Starting link: {} inputs -> {}",
            self.config.inputs.len(),
            self.config.output.display()
        );

        if let Some(triple) = self.config.target_triple.as_deref()
            && Platform::from_triple(triple) == Some(Platform::Embedded)
        {
            return embedded::link(&self.config, triple);
        }
        if self.config.startup_object.is_some() {
            return Err(LinkError::InvalidConfig(
                "a board startup object requires an explicit bare-metal target".into(),
            ));
        }

        if self.config.lto.is_some() {
            return self.link_with_lto();
        }

        self.link_with_lld()
    }

    /// Link using LLD
    fn link_with_lld(self) -> LinkResult<LinkOutput> {
        use verum_llvm_sys::lld::Linker;

        let flavor = self.flavor;
        let mut linker = Linker::new(flavor);

        // Set output
        linker = linker.output(&self.config.output);

        // Output format
        match self.config.output_format {
            OutputFormat::SharedLibrary => {
                linker = linker.shared();
                if let Some(ref name) = self.config.soname {
                    linker = linker.soname(name);
                }
            }
            OutputFormat::Executable if self.config.pie => {
                linker = linker.pie();
            }
            _ => {}
        }

        // Static linking
        if self.config.static_link {
            linker = linker.static_link();
        }

        // GC sections
        if self.config.gc_sections {
            linker = linker.gc_sections();
        }

        // Strip
        if self.config.strip {
            linker = linker.strip();
        } else if self.config.strip_debug {
            linker = linker.strip_debug();
        }

        // Entry point
        if let Some(ref entry) = self.config.entry_point {
            linker = linker.entry(entry);
        }

        // Library paths
        for path in &self.config.library_paths {
            linker = linker.add_library_path(path);
        }

        // rpaths
        for path in &self.config.rpaths {
            linker = linker.rpath(path);
        }

        // Linker script
        if let Some(ref script) = self.config.linker_script {
            linker = linker.linker_script(script);
        }

        // Exports
        for symbol in &self.config.exports {
            linker = linker.export_symbol(symbol);
        }

        // Input files
        for input in &self.config.inputs {
            match input {
                InputFile::Object(path) | InputFile::Archive(path) => {
                    linker = linker.add_object(path);
                }
                InputFile::Library(name) => {
                    linker = linker.add_library(name);
                }
                InputFile::Bitcode(_) | InputFile::LlvmIr(_) => {
                    warn!("Bitcode/IR files ignored without LTO enabled");
                }
            }
        }

        // Extra args
        for arg in &self.config.extra_args {
            linker = linker.arg(arg);
        }

        // Verbose
        if self.config.verbose {
            linker = linker.verbose();
        }

        // Execute link
        let result = linker.link()?;

        Ok(LinkOutput {
            output_path: self.config.output.clone(),
            stdout: result.stdout,
            stderr: result.stderr,
        })
    }

    /// Link with LTO
    fn link_with_lto(self) -> LinkResult<LinkOutput> {
        use verum_llvm::lto::lto_compile;

        let lto_config = self.config.lto.clone().unwrap_or_default();

        info!(
            "Performing {:?} LTO on {} inputs",
            lto_config.mode,
            self.config.inputs.len()
        );

        // Collect bitcode files
        let mut bitcode_files = Vec::new();
        let mut object_files = Vec::new();
        let mut temp_dir = None;

        for input in &self.config.inputs {
            match input {
                InputFile::Bitcode(path) => {
                    let data = std::fs::read(path)?;
                    bitcode_files.push(data);
                }
                InputFile::LlvmIr(path) => {
                    let ir = std::fs::read_to_string(path)?;
                    let ctx = verum_llvm::context::Context::create();
                    let mem_buf =
                        verum_llvm::memory_buffer::MemoryBuffer::create_from_memory_range_copy(
                            ir.as_bytes(),
                            path.to_string_lossy().as_ref(),
                        );
                    let module = ctx.create_module_from_ir(mem_buf).map_err(|e| {
                        LinkError::Backend(format!("Failed to parse LLVM IR: {}", e.to_string()))
                    })?;
                    crate::llvm::native_verify::verify(&module)
                        .map_err(|error| LinkError::Backend(format!(
                            "LLVM IR rejected before LTO for {}: {error}", path.display(),
                        )))?;
                    let bc = module.write_bitcode_to_memory();
                    bitcode_files.push(bc.as_slice().to_vec());
                }
                InputFile::Object(path) | InputFile::Archive(path) => {
                    object_files.push(path.clone());
                }
                InputFile::Library(_) => {}
            }
        }

        // Perform LTO if we have bitcode
        if !bitcode_files.is_empty() {
            let bc_refs: Vec<&[u8]> = bitcode_files.iter().map(|v| v.as_slice()).collect();
            let lto_objects = lto_compile(&bc_refs, &lto_config)?;

            let dir = tempfile::tempdir()?;
            for (i, obj) in lto_objects.iter().enumerate() {
                let path = dir.path().join(format!("lto_{}.o", i));
                std::fs::write(&path, obj)?;
                object_files.push(path);
            }
            temp_dir = Some(dir);
        }

        // Link with LLD
        let flavor = self.flavor;
        let mut linker = verum_llvm_sys::lld::Linker::new(flavor);

        linker = linker.output(&self.config.output);

        match self.config.output_format {
            OutputFormat::SharedLibrary => {
                linker = linker.shared();
                if let Some(ref name) = self.config.soname {
                    linker = linker.soname(name);
                }
            }
            OutputFormat::Executable if self.config.pie => {
                linker = linker.pie();
            }
            _ => {}
        }

        if self.config.gc_sections {
            linker = linker.gc_sections();
        }

        if self.config.strip {
            linker = linker.strip();
        } else if self.config.strip_debug {
            // Wire `strip_debug` symmetrically with the standard
            // (non-LTO) link path at line ~855. Pre-fix the LTO
            // link branch only checked `strip` — setting
            // `strip_debug = true` had no effect on LTO builds,
            // surfacing as smaller-than-expected .text but
            // unchanged debug-section size in the output.
            linker = linker.strip_debug();
        }

        // Wire `entry_point` into the LTO link path symmetrically
        // with the standard link path at line ~860. Pre-fix the
        // LTO branch silently used the linker's default entry
        // (`_start` on Linux, `_main` on macOS) regardless of the
        // user's configured entry — `verum build --release` (which
        // typically enables LTO) ignored the manifest's
        // `entry_point` setting.
        if let Some(ref entry) = self.config.entry_point {
            linker = linker.entry(entry);
        }

        for path in &self.config.library_paths {
            linker = linker.add_library_path(path);
        }

        for obj in &object_files {
            linker = linker.add_object(obj);
        }

        for input in &self.config.inputs {
            if let InputFile::Library(name) = input {
                linker = linker.add_library(name);
            }
        }

        // Wire `static_link` and `exports` into the LTO link path
        // symmetrically with the standard path. Pre-fix the LTO
        // branch dropped both, so static-link manifests built
        // under release / LTO produced dynamically-linked outputs.
        if self.config.static_link {
            linker = linker.static_link();
        }
        for symbol in &self.config.exports {
            linker = linker.export_symbol(symbol);
        }

        // Wire `rpaths`, `linker_script`, and `extra_args` into
        // the LTO link path symmetrically with the standard path.
        // Pre-fix all three were silently dropped under LTO —
        // surfacing as missing rpaths / ignored linker scripts /
        // dropped extra flags in `verum build --release` builds.
        for path in &self.config.rpaths {
            linker = linker.rpath(path);
        }
        if let Some(ref script) = self.config.linker_script {
            linker = linker.linker_script(script);
        }
        for arg in &self.config.extra_args {
            linker = linker.arg(arg);
        }

        // Wire `verbose` symmetrically — same drop pattern as the
        // other LTO-path-omitted fields above.
        if self.config.verbose {
            linker = linker.verbose();
        }

        let result = linker.link()?;

        // Keep temp_dir alive until after linking
        drop(temp_dir);

        Ok(LinkOutput {
            output_path: self.config.output.clone(),
            stdout: result.stdout,
            stderr: result.stderr,
        })
    }
}

/// Output of a link operation
#[derive(Debug)]
pub struct LinkOutput {
    /// Path to the output file
    pub output_path: PathBuf,
    /// Standard output from linker
    pub stdout: String,
    /// Standard error from linker
    pub stderr: String,
}

/// Initialize the linker subsystem
pub fn init() {
    verum_llvm_sys::lld::init();
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_link_session_builder() {
        let result = LinkSession::new()
            .output_format(OutputFormat::Executable)
            .output("test_program")
            .add_object("main.o")
            .add_library("c")
            .strip_symbols()
            .build();

        assert!(result.is_ok());
    }

    #[test]
    fn test_missing_inputs() {
        let result = LinkSession::new().output("test").build();

        assert!(matches!(result, Err(LinkError::NoInputs)));
    }

    #[test]
    fn test_missing_output() {
        let result = LinkSession::new().add_object("test.o").build();

        assert!(matches!(result, Err(LinkError::NoOutput)));
    }

    // ----------------------------------------------------------------
    // meta() consolidation drift pins for Platform / OutputFormat.
    // ----------------------------------------------------------------

    #[test]
    fn meta_pin_platform_round_trip_unique_and_classification() {
        assert_eq!(Platform::ALL.len(), 7);
        let mut seen = Vec::new();
        for v in Platform::ALL {
            let s = v.name();
            assert_eq!(
                Platform::from_str(s),
                Some(*v),
                "Platform::{:?}: '{}' must round-trip",
                v,
                s
            );
            assert!(!seen.contains(&s), "duplicate platform name '{}'", s);
            seen.push(s);
        }
        assert!(Platform::from_str("__not_a_platform__").is_none());

        // Classification partitions:
        //   * is_unix: Linux, MacOS, FreeBSD (3)
        //   * is_wasm: WasmWasi, WasmEmbedded (2)
        //   * is_embedded_or_freestanding: Embedded, WasmEmbedded (2)
        let unix_count =
            Platform::ALL.iter().filter(|v| v.is_unix()).count();
        let wasm_count =
            Platform::ALL.iter().filter(|v| v.is_wasm()).count();
        let embedded_count = Platform::ALL
            .iter()
            .filter(|v| v.is_embedded_or_freestanding())
            .count();
        assert_eq!(unix_count, 3);
        assert_eq!(wasm_count, 2);
        assert_eq!(embedded_count, 2);

        // Cross-cutting: is_unix and is_wasm are disjoint (no
        // platform is both). Windows is the only non-Unix non-Wasm
        // hosted target; Embedded is the only non-Unix non-Wasm
        // freestanding target.
        for v in Platform::ALL {
            assert!(
                !(v.is_unix() && v.is_wasm()),
                "Platform::{:?}: is_unix ⊕ is_wasm must be disjoint",
                v
            );
        }
        // WasmEmbedded is the only platform that is both wasm AND
        // embedded.
        assert!(
            Platform::WasmEmbedded.is_wasm()
                && Platform::WasmEmbedded.is_embedded_or_freestanding()
        );
        // from_triple → name round-trip on canonical triples.
        let triples = &[
            ("x86_64-unknown-linux-gnu", Platform::Linux),
            ("aarch64-apple-darwin", Platform::MacOS),
            ("x86_64-pc-windows-msvc", Platform::Windows),
            ("x86_64-unknown-freebsd", Platform::FreeBSD),
            ("wasm32-wasi", Platform::WasmWasi),
            ("wasm32-unknown-unknown", Platform::WasmEmbedded),
            ("riscv32-none-elf", Platform::Embedded),
        ];
        for (triple, expected) in triples {
            assert_eq!(
                Platform::from_triple(triple),
                Some(*expected),
                "from_triple drift: {}",
                triple
            );
        }
    }

    #[test]
    fn meta_pin_output_format_round_trip_unique_and_extensions() {
        assert_eq!(OutputFormat::ALL.len(), 5);
        for v in OutputFormat::ALL {
            let s = v.as_str();
            assert_eq!(OutputFormat::from_str(s), Some(*v));
        }
        // Extension spot pins. Executable's empty extension is
        // intentional — the binary extension is platform-derived.
        assert_eq!(OutputFormat::Executable.unix_extension(), "");
        assert_eq!(OutputFormat::SharedLibrary.unix_extension(), "so");
        assert_eq!(OutputFormat::StaticLibrary.unix_extension(), "a");
        assert_eq!(OutputFormat::Object.unix_extension(), "o");
        assert_eq!(OutputFormat::Wasm.unix_extension(), "wasm");
        // Linkable partition: Object + StaticLibrary (link inputs).
        assert_eq!(
            OutputFormat::ALL
                .iter()
                .filter(|v| v.is_linkable())
                .count(),
            2
        );
        assert!(OutputFormat::Object.is_linkable());
        assert!(OutputFormat::StaticLibrary.is_linkable());
        assert!(!OutputFormat::Executable.is_linkable());
        assert!(!OutputFormat::SharedLibrary.is_linkable());
        assert!(!OutputFormat::Wasm.is_linkable());
    }

    #[test]
    fn meta_pin_input_file_kind_round_trip_and_classification_partitions() {
        assert_eq!(InputFileKind::ALL.len(), 5);
        for k in InputFileKind::ALL {
            let s = k.name();
            assert_eq!(InputFileKind::from_str(s), Some(*k));
        }
        // Wire form / extension table.
        let pairs: &[(InputFileKind, &str, &str)] = &[
            (InputFileKind::Object, "object", "o"),
            (InputFileKind::Archive, "archive", "a"),
            (InputFileKind::Bitcode, "bitcode", "bc"),
            (InputFileKind::LlvmIr, "llvm-ir", "ll"),
            (InputFileKind::Library, "library", ""),
        ];
        for (k, name, ext) in pairs {
            assert_eq!(k.name(), *name);
            assert_eq!(k.extension(), *ext);
        }
        // is_path_based: 4 (Object/Archive/Bitcode/LlvmIr); Library
        // is unique non-path. Exact complement.
        let path_count = InputFileKind::ALL
            .iter()
            .filter(|k| k.is_path_based())
            .count();
        assert_eq!(path_count, 4);
        assert!(!InputFileKind::Library.is_path_based());
        for k in InputFileKind::ALL {
            assert_eq!(
                !k.is_path_based(),
                *k == InputFileKind::Library,
                "Library is the unique name-based variant"
            );
        }
        // is_lto_input: 2 (Bitcode + LlvmIr) — both LLVM
        // intermediate representations.
        let lto_count = InputFileKind::ALL
            .iter()
            .filter(|k| k.is_lto_input())
            .count();
        assert_eq!(lto_count, 2);
        assert!(InputFileKind::Bitcode.is_lto_input());
        assert!(InputFileKind::LlvmIr.is_lto_input());
        // Cross-pin: lto_input ⇒ path_based (every LTO input is
        // path-resolved).
        for k in InputFileKind::ALL {
            if k.is_lto_input() {
                assert!(k.is_path_based());
            }
        }
        // Payload variant kind() agreement.
        use std::path::PathBuf;
        let f = InputFile::Object(PathBuf::from("a.o"));
        assert_eq!(f.kind(), InputFileKind::Object);
        let f = InputFile::Archive(PathBuf::from("libfoo.a"));
        assert_eq!(f.kind(), InputFileKind::Archive);
        let f = InputFile::Library("m".to_string());
        assert_eq!(f.kind(), InputFileKind::Library);
    }
}
