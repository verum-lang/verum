//! verum_lld - Linker Bindings for Verum Compiler
//!
//! This crate provides linker functionality for the Verum compiler.
//! It supports three modes:
//!
//! 1. **embedded-lld** (default when LLD headers/archives are available at build time):
//!    Calls LLVM's in-process LLD linker directly via `lld::lldMain` (no subprocess fork).
//! 2. **lld-subprocess**: Invokes external `ld.lld` / `ld64.lld` / `lld-link` / `wasm-ld`.
//! 3. **system-linker**: Uses the system's compiler driver (`cc`/`clang`).
//!
//! # Installation of LLD Development Headers
//!
//! ## macOS (with LLD from source)
//! ```bash
//! # Clone LLVM with LLD
//! git clone --depth 1 https://github.com/llvm/llvm-project.git
//! cd llvm-project
//! mkdir build && cd build
//! cmake -G Ninja ../llvm \
//!  -DLLVM_ENABLE_PROJECTS="lld" \
//!  -DCMAKE_BUILD_TYPE=Release \
//!  -DCMAKE_INSTALL_PREFIX=/usr/local/llvm-lld
//! ninja && ninja install
//!
//! # Set environment variable
//! export LLVM_PREFIX=/usr/local/llvm-lld
//! ```
//!
//! ## Ubuntu/Debian
//! ```bash
//! apt-get install lld-21 liblld-21-dev
//! # or
//! apt-get install lld liblld-dev
//! ```
//!
//! ## Arch Linux
//! ```bash
//! pacman -S lld
//! ```
//!
//! # Example
//!
//! ```rust,ignore
//! use verum_lld::{Linker, LinkerFlavor};
//!
//! let linker = Linker::new(LinkerFlavor::native());
//! let result = linker
//!  .add_object("main.o")
//!  .add_library("c")
//!  .output("program")
//!  .link();
//! ```

use std::ffi::{CStr, CString, c_char};
use std::path::Path;
use std::process::Command;
use thiserror::Error;
use tracing::debug;

#[cfg(verum_lld_embedded)]
mod ffi {
    use std::ffi::c_char;

    #[repr(C)]
    pub(super) struct LinkResult {
        pub success: bool,
        pub stdout_data: *mut c_char,
        pub stdout_size: usize,
        pub stderr_data: *mut c_char,
        pub stderr_size: usize,
    }

    unsafe extern "C" {
        pub(super) fn verum_lld_init();
        pub(super) fn verum_lld_free_result(result: *mut LinkResult);
        pub(super) fn verum_lld_version() -> *const c_char;

        #[cfg(verum_lld_has_elf)]
        pub(super) fn verum_lld_link_elf(
            argv: *const *const c_char,
            argc: usize,
            result: *mut LinkResult,
        ) -> bool;

        #[cfg(verum_lld_has_macho)]
        pub(super) fn verum_lld_link_macho(
            argv: *const *const c_char,
            argc: usize,
            result: *mut LinkResult,
        ) -> bool;

        #[cfg(verum_lld_has_coff)]
        pub(super) fn verum_lld_link_coff(
            argv: *const *const c_char,
            argc: usize,
            result: *mut LinkResult,
        ) -> bool;

        #[cfg(verum_lld_has_wasm)]
        pub(super) fn verum_lld_link_wasm(
            argv: *const *const c_char,
            argc: usize,
            result: *mut LinkResult,
        ) -> bool;
    }
}

/// Returns `true` when the in-process embedded LLD driver for `flavor` was
/// compiled and linked into this binary by `build.rs`.
pub fn has_embedded_lld(flavor: LinkerFlavor) -> bool {
    #[cfg(not(verum_lld_embedded))]
    {
        let _ = flavor;
        false
    }
    #[cfg(verum_lld_embedded)]
    {
        match flavor {
            LinkerFlavor::Elf => cfg!(verum_lld_has_elf),
            LinkerFlavor::MachO => cfg!(verum_lld_has_macho),
            LinkerFlavor::Coff => cfg!(verum_lld_has_coff),
            LinkerFlavor::Wasm => cfg!(verum_lld_has_wasm),
        }
    }
}

/// Normalize arguments for direct in-process LLD invocation.
///
/// Unwraps compiler-driver `-Wl,a,b` wrappers into separate raw linker flags
/// and splits single-token `"-framework Name"` arguments on Mach-O so both
/// builder helpers and raw user flags reach LLD cleanly.
pub fn normalize_lld_args(flavor: LinkerFlavor, raw_args: &[String]) -> Vec<String> {
    let mut out = Vec::with_capacity(raw_args.len() + 2);
    for arg in raw_args {
        if flavor != LinkerFlavor::Coff {
            if let Some(rest) = arg.strip_prefix("-Wl,") {
                for part in rest.split(',') {
                    if !part.is_empty() {
                        out.push(part.to_string());
                    }
                }
                continue;
            }
        }
        if flavor == LinkerFlavor::MachO {
            if let Some(framework) = arg.strip_prefix("-framework ") {
                let fw = framework.trim();
                if !fw.is_empty() {
                    out.push("-framework".to_string());
                    out.push(fw.to_string());
                    continue;
                }
            }
        }
        out.push(arg.clone());
    }
    out
}

/// Linker errors
#[derive(Debug, Error)]
pub enum LinkerError {
    #[error("Linking failed: {message}")]
    LinkFailed { message: String },

    #[error("Linker crashed: {message}")]
    Crashed { message: String },

    #[error("Invalid path: {0}")]
    InvalidPath(String),

    #[error("Unsupported linker flavor: {0:?}")]
    UnsupportedFlavor(LinkerFlavor),

    #[error("IO error: {0}")]
    Io(#[from] std::io::Error),

    #[error("Internal error: {0}")]
    Internal(String),
}

/// Result type for linker operations
pub type LinkerResult<T> = Result<T, LinkerError>;

/// Linker output format
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LinkerFlavor {
    /// ELF format (Linux, BSD)
    Elf,
    /// Mach-O format (macOS, iOS)
    MachO,
    /// COFF/PE format (Windows)
    Coff,
    /// WebAssembly
    Wasm,
}

impl LinkerFlavor {
    /// Get the default flavor for the current platform
    pub fn native() -> Self {
        #[cfg(target_os = "linux")]
        return LinkerFlavor::Elf;

        #[cfg(any(target_os = "macos", target_os = "ios"))]
        return LinkerFlavor::MachO;

        #[cfg(target_os = "windows")]
        return LinkerFlavor::Coff;

        #[cfg(not(any(
            target_os = "linux",
            target_os = "macos",
            target_os = "ios",
            target_os = "windows"
        )))]
        return LinkerFlavor::Elf;
    }

    /// Check if this flavor is supported
    pub fn is_supported(&self) -> bool {
        true // System linker supports all formats
    }

    /// Canonical `argv[0]` driver name expected by `lld::lldMain`.
    pub fn program_name(&self) -> &'static str {
        match self {
            LinkerFlavor::Elf => "ld.lld",
            LinkerFlavor::MachO => "ld64.lld",
            LinkerFlavor::Coff => "lld-link",
            LinkerFlavor::Wasm => "wasm-ld",
        }
    }
}

/// Output of a link operation
#[derive(Debug)]
pub struct LinkOutput {
    /// Whether linking succeeded
    pub success: bool,
    /// Standard output from linker
    pub stdout: String,
    /// Standard error from linker
    pub stderr: String,
}

/// High-level linker builder
#[derive(Debug, Clone)]
pub struct Linker {
    flavor: LinkerFlavor,
    args: Vec<String>,
}

impl Linker {
    /// Create a new linker with the specified flavor
    pub fn new(flavor: LinkerFlavor) -> Self {
        Self {
            flavor,
            args: Vec::new(),
        }
    }

    /// Create a linker for the native platform
    pub fn native() -> Self {
        Self::new(LinkerFlavor::native())
    }

    /// Add a raw argument
    pub fn arg(mut self, arg: impl AsRef<str>) -> Self {
        self.args.push(arg.as_ref().to_string());
        self
    }

    /// Add multiple raw arguments
    pub fn args<I, S>(mut self, args: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: AsRef<str>,
    {
        for arg in args {
            self.args.push(arg.as_ref().to_string());
        }
        self
    }

    /// Add an input object file
    pub fn add_object(self, path: impl AsRef<Path>) -> Self {
        self.arg(path.as_ref().to_string_lossy())
    }

    /// Add multiple input object files
    pub fn add_objects<I, P>(mut self, paths: I) -> Self
    where
        I: IntoIterator<Item = P>,
        P: AsRef<Path>,
    {
        for path in paths {
            self = self.add_object(path);
        }
        self
    }

    /// Add a static library
    pub fn add_static_lib(self, path: impl AsRef<Path>) -> Self {
        self.arg(path.as_ref().to_string_lossy())
    }

    /// Add a library search path
    pub fn add_library_path(self, path: impl AsRef<Path>) -> Self {
        match self.flavor {
            LinkerFlavor::Coff => self.arg(format!("/LIBPATH:{}", path.as_ref().display())),
            _ => self.arg("-L").arg(path.as_ref().to_string_lossy()),
        }
    }

    /// Link against a library by name
    pub fn add_library(self, name: impl AsRef<str>) -> Self {
        match self.flavor {
            LinkerFlavor::Coff => {
                let name = name.as_ref();
                if name.ends_with(".lib") {
                    self.arg(name)
                } else {
                    self.arg(format!("{}.lib", name))
                }
            }
            _ => self.arg(format!("-l{}", name.as_ref())),
        }
    }

    /// Set output file path
    pub fn output(self, path: impl AsRef<Path>) -> Self {
        match self.flavor {
            LinkerFlavor::Coff => self.arg(format!("/OUT:{}", path.as_ref().display())),
            _ => self.arg("-o").arg(path.as_ref().to_string_lossy()),
        }
    }

    /// Create a shared library
    pub fn shared(self) -> Self {
        match self.flavor {
            LinkerFlavor::Elf => self.arg("-shared"),
            LinkerFlavor::MachO => self.arg("-dynamiclib"),
            LinkerFlavor::Coff => self.arg("/DLL"),
            LinkerFlavor::Wasm => self.arg("--shared"),
        }
    }

    /// Create a position-independent executable
    pub fn pie(self) -> Self {
        self.arg("-pie")
    }

    /// Create a static executable
    pub fn static_link(self) -> Self {
        self.arg("-static")
    }

    /// Strip symbols
    pub fn strip(self) -> Self {
        match self.flavor {
            LinkerFlavor::Elf | LinkerFlavor::Wasm => self.arg("-s"),
            LinkerFlavor::MachO => self.arg("-Wl,-dead_strip"),
            LinkerFlavor::Coff => self,
        }
    }

    /// Strip debug info only
    pub fn strip_debug(self) -> Self {
        match self.flavor {
            LinkerFlavor::Coff => self.arg("/DEBUG:NONE"),
            _ => self.arg("-Wl,--strip-debug"),
        }
    }

    /// Set entry point
    pub fn entry(self, symbol: impl AsRef<str>) -> Self {
        match self.flavor {
            LinkerFlavor::Elf | LinkerFlavor::Wasm => self.arg("-e").arg(symbol.as_ref()),
            LinkerFlavor::MachO => self.arg("-e").arg(symbol.as_ref()),
            LinkerFlavor::Coff => self.arg(format!("/ENTRY:{}", symbol.as_ref())),
        }
    }

    /// Enable garbage collection of unused sections
    pub fn gc_sections(self) -> Self {
        match self.flavor {
            LinkerFlavor::Elf | LinkerFlavor::Wasm => self.arg("-Wl,--gc-sections"),
            LinkerFlavor::MachO => self.arg("-Wl,-dead_strip"),
            LinkerFlavor::Coff => self.arg("/OPT:REF"),
        }
    }

    /// Set soname (shared library name)
    pub fn soname(self, name: impl AsRef<str>) -> Self {
        match self.flavor {
            LinkerFlavor::Elf => self.arg(format!("-Wl,-soname,{}", name.as_ref())),
            LinkerFlavor::MachO => self.arg("-Wl,-install_name").arg(name.as_ref()),
            _ => self,
        }
    }

    /// Set rpath
    pub fn rpath(self, path: impl AsRef<Path>) -> Self {
        match self.flavor {
            LinkerFlavor::Elf | LinkerFlavor::MachO => {
                self.arg(format!("-Wl,-rpath,{}", path.as_ref().display()))
            }
            _ => self,
        }
    }

    /// Add exported symbol
    pub fn export_symbol(self, symbol: impl AsRef<str>) -> Self {
        match self.flavor {
            LinkerFlavor::Elf => {
                self.arg(format!("-Wl,--export-dynamic-symbol={}", symbol.as_ref()))
            }
            LinkerFlavor::MachO => self.arg("-Wl,-exported_symbol").arg(symbol.as_ref()),
            LinkerFlavor::Coff => self.arg(format!("/EXPORT:{}", symbol.as_ref())),
            LinkerFlavor::Wasm => self.arg(format!("--export={}", symbol.as_ref())),
        }
    }

    /// Set linker script
    pub fn linker_script(self, path: impl AsRef<Path>) -> Self {
        self.arg("-T").arg(path.as_ref().to_string_lossy())
    }

    /// Enable verbose output
    pub fn verbose(self) -> Self {
        self.arg("-v")
    }

    /// Perform the link operation.
    ///
    /// Uses in-process embedded LLD when compiled in (unless the crate was
    /// explicitly configured with `lld-subprocess` or `system-linker`),
    /// falling back to the system linker when the requested flavor is not
    /// embedded.
    pub fn link(self) -> LinkerResult<LinkOutput> {
        #[cfg(feature = "lld-subprocess")]
        {
            self.link_with_lld_subprocess()
        }
        #[cfg(all(not(feature = "lld-subprocess"), feature = "system-linker"))]
        {
            self.link_with_system_linker()
        }
        #[cfg(all(not(feature = "lld-subprocess"), not(feature = "system-linker")))]
        {
            if has_embedded_lld(self.flavor) {
                self.link_with_embedded_lld()
            } else {
                self.link_with_system_linker()
            }
        }
    }

    /// Explicitly invoke the in-process embedded LLD linker without falling
    /// back to a subprocess.
    pub fn link_in_process(self) -> LinkerResult<LinkOutput> {
        self.link_with_embedded_lld()
    }

    /// Link directly in-process via LLVM's `lld::lldMain`.
    fn link_with_embedded_lld(self) -> LinkerResult<LinkOutput> {
        #[cfg(not(verum_lld_embedded))]
        {
            Err(LinkerError::UnsupportedFlavor(self.flavor))
        }
        #[cfg(verum_lld_embedded)]
        {
            let normalized = normalize_lld_args(self.flavor, &self.args);
            debug!(
                "Using embedded in-process LLD ({}): {:?}",
                self.flavor.program_name(),
                normalized
            );

            let mut c_args: Vec<CString> = Vec::with_capacity(normalized.len() + 1);
            c_args.push(CString::new(self.flavor.program_name()).map_err(|e| {
                LinkerError::Internal(format!("invalid LLD program name: {e}"))
            })?);
            for arg in &normalized {
                c_args.push(CString::new(arg.as_str()).map_err(|_| {
                    LinkerError::InvalidPath(format!(
                        "linker argument contains interior NUL byte: {arg:?}"
                    ))
                })?);
            }
            let ptrs: Vec<*const c_char> = c_args.iter().map(|s| s.as_ptr()).collect();

            let mut raw = ffi::LinkResult {
                success: false,
                stdout_data: std::ptr::null_mut(),
                stdout_size: 0,
                stderr_data: std::ptr::null_mut(),
                stderr_size: 0,
            };

            struct FreeGuard(*mut ffi::LinkResult);
            impl Drop for FreeGuard {
                fn drop(&mut self) {
                    // SAFETY: `self.0` points to the stack-local `LinkResult` whose
                    // buffers were allocated by `std::malloc` inside `linker.cpp`
                    // (or are null); `verum_lld_free_result` frees non-null buffers
                    // and resets them to null.
                    unsafe { ffi::verum_lld_free_result(self.0) };
                }
            }
            let _guard = FreeGuard(&mut raw);

            // SAFETY: `ptrs` holds valid NUL-terminated C strings for the entire
            // duration of the FFI call (backed by `c_args`), `raw` is a valid
            // mutable pointer, and `linker.cpp` serializes `lld::lldMain` under a
            // process-wide `std::mutex`.
            let ok = match self.flavor {
                #[cfg(verum_lld_has_elf)]
                LinkerFlavor::Elf => unsafe {
                    ffi::verum_lld_link_elf(ptrs.as_ptr(), ptrs.len(), &mut raw)
                },
                #[cfg(verum_lld_has_macho)]
                LinkerFlavor::MachO => unsafe {
                    ffi::verum_lld_link_macho(ptrs.as_ptr(), ptrs.len(), &mut raw)
                },
                #[cfg(verum_lld_has_coff)]
                LinkerFlavor::Coff => unsafe {
                    ffi::verum_lld_link_coff(ptrs.as_ptr(), ptrs.len(), &mut raw)
                },
                #[cfg(verum_lld_has_wasm)]
                LinkerFlavor::Wasm => unsafe {
                    ffi::verum_lld_link_wasm(ptrs.as_ptr(), ptrs.len(), &mut raw)
                },
                #[allow(unreachable_patterns)]
                unsupported => return Err(LinkerError::UnsupportedFlavor(unsupported)),
            };

            // SAFETY: `linker.cpp` initializes `{stdout,stderr}_data` with at least
            // `{stdout,stderr}_size` bytes whenever the pointer is non-null.
            let stdout = if !raw.stdout_data.is_null() && raw.stdout_size > 0 {
                let bytes = unsafe {
                    std::slice::from_raw_parts(raw.stdout_data as *const u8, raw.stdout_size)
                };
                String::from_utf8_lossy(bytes).into_owned()
            } else {
                String::new()
            };
            let stderr = if !raw.stderr_data.is_null() && raw.stderr_size > 0 {
                let bytes = unsafe {
                    std::slice::from_raw_parts(raw.stderr_data as *const u8, raw.stderr_size)
                };
                String::from_utf8_lossy(bytes).into_owned()
            } else {
                String::new()
            };

            if !ok || !raw.success {
                return Err(LinkerError::LinkFailed {
                    message: if stderr.is_empty() { stdout } else { stderr },
                });
            }

            Ok(LinkOutput {
                success: true,
                stdout,
                stderr,
            })
        }
    }

    /// Link using LLD subprocess (ld.lld, ld64.lld)
    #[cfg(feature = "lld-subprocess")]
    fn link_with_lld_subprocess(self) -> LinkerResult<LinkOutput> {
        // Find LLD binary
        let lld_binary = self.find_lld_binary()?;

        debug!("Using LLD: {}", lld_binary);
        debug!("Linker args: {:?}", self.args);

        let mut cmd = Command::new(&lld_binary);
        cmd.args(&self.args);

        let output = cmd.output()?;

        let stdout = String::from_utf8_lossy(&output.stdout).to_string();
        let stderr = String::from_utf8_lossy(&output.stderr).to_string();

        if !output.status.success() {
            return Err(LinkerError::LinkFailed {
                message: if stderr.is_empty() { stdout } else { stderr },
            });
        }

        Ok(LinkOutput {
            success: true,
            stdout,
            stderr,
        })
    }

    /// Find LLD binary for current platform
    #[cfg(feature = "lld-subprocess")]
    fn find_lld_binary(&self) -> LinkerResult<String> {
        let candidates = match self.flavor {
            LinkerFlavor::Elf => vec!["ld.lld", "lld"],
            LinkerFlavor::MachO => vec!["ld64.lld", "lld"],
            LinkerFlavor::Coff => vec!["lld-link", "lld"],
            LinkerFlavor::Wasm => vec!["wasm-ld", "lld"],
        };

        // Check common paths
        let search_paths = [
            "/opt/homebrew/bin",
            "/opt/homebrew/opt/llvm/bin",
            "/usr/local/bin",
            "/usr/local/opt/llvm/bin",
            "/usr/bin",
            "/usr/lib/llvm-21/bin",
            "/usr/lib/llvm-20/bin",
            "/usr/lib/llvm-19/bin",
        ];

        for candidate in &candidates {
            // Check in PATH first
            if let Ok(path) = std::process::Command::new("which").arg(candidate).output() {
                if path.status.success() {
                    let path_str = String::from_utf8_lossy(&path.stdout).trim().to_string();
                    if !path_str.is_empty() {
                        return Ok(path_str);
                    }
                }
            }

            // Check in known paths
            for search_path in &search_paths {
                let full_path = format!("{}/{}", search_path, candidate);
                if std::path::Path::new(&full_path).exists() {
                    return Ok(full_path);
                }
            }
        }

        // Fallback to system linker
        Err(LinkerError::Internal(format!(
            "LLD not found. Install LLVM with LLD or use system-linker feature. \
             Searched for: {:?}",
            candidates
        )))
    }

    /// Link using system linker (cc/clang/gcc)
    #[allow(dead_code)]
    fn link_with_system_linker(self) -> LinkerResult<LinkOutput> {
        // Determine which linker to use
        let linker = std::env::var("CC").unwrap_or_else(|_| {
            #[cfg(target_os = "macos")]
            {
                "clang".to_string()
            }
            #[cfg(not(target_os = "macos"))]
            {
                "cc".to_string()
            }
        });

        debug!("Using system linker: {}", linker);
        debug!("Linker args: {:?}", self.args);

        let mut cmd = Command::new(&linker);
        cmd.args(&self.args);

        let output = cmd.output()?;

        let stdout = String::from_utf8_lossy(&output.stdout).to_string();
        let stderr = String::from_utf8_lossy(&output.stderr).to_string();

        if !output.status.success() {
            return Err(LinkerError::LinkFailed {
                message: if stderr.is_empty() { stdout } else { stderr },
            });
        }

        Ok(LinkOutput {
            success: true,
            stdout,
            stderr,
        })
    }

    /// Enable LTO
    pub fn lto(self) -> Self {
        match self.flavor {
            LinkerFlavor::Elf | LinkerFlavor::MachO => self.arg("--lto=full"),
            _ => self,
        }
    }

    /// Enable ThinLTO
    pub fn thin_lto(self) -> Self {
        match self.flavor {
            LinkerFlavor::Elf | LinkerFlavor::MachO => self.arg("--lto=thin"),
            _ => self,
        }
    }

    /// Set ThinLTO cache directory
    pub fn thin_lto_cache(self, dir: impl AsRef<Path>) -> Self {
        match self.flavor {
            LinkerFlavor::Elf | LinkerFlavor::MachO => {
                self.arg(format!("--thinlto-cache-dir={}", dir.as_ref().display()))
            }
            _ => self,
        }
    }
}

/// Initialize the linker subsystem
pub fn init() {
    #[cfg(verum_lld_embedded)]
    // SAFETY: `verum_lld_init` is a stateless C ABI entry point in `linker.cpp`.
    unsafe {
        ffi::verum_lld_init();
    }
}

/// Get linker version
pub fn version() -> &'static str {
    #[cfg(verum_lld_embedded)]
    {
        // SAFETY: `verum_lld_version` returns a pointer to the static
        // `LLVM_VERSION_STRING` literal with `'static` lifetime.
        unsafe {
            let ptr = ffi::verum_lld_version();
            if ptr.is_null() {
                "embedded-lld"
            } else {
                CStr::from_ptr(ptr).to_str().unwrap_or("embedded-lld")
            }
        }
    }
    #[cfg(not(verum_lld_embedded))]
    {
        "system"
    }
}

/// Convenience function to link executable
pub fn link_executable(
    objects: &[impl AsRef<Path>],
    libraries: &[impl AsRef<str>],
    output: impl AsRef<Path>,
) -> LinkerResult<LinkOutput> {
    let mut linker = Linker::native().gc_sections().output(&output);

    for obj in objects {
        linker = linker.add_object(obj);
    }

    for lib in libraries {
        linker = linker.add_library(lib);
    }

    linker.link()
}

/// Convenience function to link shared library
pub fn link_shared_library(
    objects: &[impl AsRef<Path>],
    libraries: &[impl AsRef<str>],
    output: impl AsRef<Path>,
    soname: Option<&str>,
) -> LinkerResult<LinkOutput> {
    let mut linker = Linker::native().shared().gc_sections().output(&output);

    if let Some(name) = soname {
        linker = linker.soname(name);
    }

    for obj in objects {
        linker = linker.add_object(obj);
    }

    for lib in libraries {
        linker = linker.add_library(lib);
    }

    linker.link()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_linker_flavor_native() {
        let flavor = LinkerFlavor::native();
        assert!(flavor.is_supported());
    }

    #[test]
    fn test_linker_builder() {
        let linker = Linker::native()
            .add_object("main.o")
            .add_library_path("/usr/lib")
            .add_library("c")
            .output("test");

        assert!(!linker.args.is_empty());
    }

    #[test]
    fn test_normalize_lld_args_unwraps_wl_and_frameworks() {
        let raw = vec![
            "-Wl,-dead_strip".to_string(),
            "-Wl,-undefined,dynamic_lookup".to_string(),
            "-framework Metal".to_string(),
            "/path with spaces/foo.o".to_string(),
        ];
        let normalized = normalize_lld_args(LinkerFlavor::MachO, &raw);
        assert_eq!(
            normalized,
            vec![
                "-dead_strip",
                "-undefined",
                "dynamic_lookup",
                "-framework",
                "Metal",
                "/path with spaces/foo.o",
            ]
        );
    }

    #[test]
    fn test_embedded_lld_rejects_interior_nul_without_panicking() {
        if has_embedded_lld(LinkerFlavor::Elf) {
            let err = Linker::new(LinkerFlavor::Elf)
                .arg("bad\0arg")
                .link_in_process()
                .unwrap_err();
            assert!(matches!(err, LinkerError::InvalidPath(_)));
        }
    }

    #[cfg(verum_lld_embedded)]
    #[test]
    fn test_embedded_lld_flavors_and_version_available() {
        init();
        let ver = version();
        assert!(!ver.is_empty() && ver != "system", "version was {ver:?}");
        assert!(has_embedded_lld(LinkerFlavor::Elf));
        assert!(has_embedded_lld(LinkerFlavor::MachO));
        assert!(has_embedded_lld(LinkerFlavor::Coff));
        assert!(has_embedded_lld(LinkerFlavor::Wasm));
    }
}
