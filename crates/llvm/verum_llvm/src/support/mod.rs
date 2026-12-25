#[deny(missing_docs)]
pub mod error_handling;

use libc::c_char;

use verum_llvm_sys::core::LLVMGetVersion;
use verum_llvm_sys::core::{LLVMCreateMessage, LLVMDisposeMessage};
use verum_llvm_sys::error::{LLVMDisposeErrorMessage, LLVMErrorRef, LLVMGetErrorMessage};
use verum_llvm_sys::error_handling::LLVMEnablePrettyStackTrace;
use verum_llvm_sys::support::{LLVMLoadLibraryPermanently, LLVMSearchForAddressOfSymbol};

use std::borrow::Cow;
use std::error::Error;
use std::ffi::{CStr, CString};
use std::fmt::{self, Debug, Display, Formatter};
use std::ops::Deref;
use std::path::Path;

/// An owned LLVM String. Also known as a LLVM Message
#[derive(Eq)]
pub struct LLVMString {
    pub(crate) ptr: *const c_char,
}

impl LLVMString {
    /// Interpret a Boolean error status independently of its optional message.
    ///
    /// # Safety
    /// A non-null message must be a unique, owned string from LLVM that
    /// LLVMDisposeMessage can release, even when the call succeeded.
    pub(crate) unsafe fn check_status(
        code: libc::c_int,
        message: *mut c_char,
        fallback: &CStr,
    ) -> Result<(), Self> {
        // SAFETY: the caller gives us ownership of every non-null message.
        let diagnostic = (!message.is_null()).then(|| unsafe { Self::new(message) });
        if code == 0 {
            return Ok(());
        }
        Err(diagnostic
            .filter(|text| !text.to_bytes().is_empty())
            .unwrap_or_else(|| Self::create_from_c_str(fallback)))
    }

    /// Consume a C Error.h result. Messages from the error API and ordinary
    /// LLVM messages have different deallocators.
    ///
    /// # Safety
    /// A non-null error must be uniquely owned and not previously consumed.
    pub(crate) unsafe fn check_error(error: LLVMErrorRef, fallback: &CStr) -> Result<(), Self> {
        if error.is_null() {
            return Ok(());
        }
        // SAFETY: LLVMGetErrorMessage consumes our error, even if the
        // diagnostic is unavailable. Never call LLVMConsumeError as well.
        let message = unsafe { LLVMGetErrorMessage(error) };
        if message.is_null() {
            return Err(Self::create_from_c_str(fallback));
        }
        // SAFETY: message is now the caller's NUL-terminated error text.
        // Make an independent LLVMCreateMessage copy before releasing it.
        let text = unsafe { CStr::from_ptr(message) };
        let owned = Self::create_from_c_str(if text.to_bytes().is_empty() {
            fallback
        } else {
            text
        });
        // SAFETY: the copy no longer borrows message. Error.h requires this
        // exact deallocator, including when the original string was empty.
        unsafe { LLVMDisposeErrorMessage(message) };
        Err(owned)
    }

    pub(crate) unsafe fn new(ptr: *const c_char) -> Self {
        LLVMString { ptr }
    }

    /// This is a convenience method for creating a Rust `String`,
    /// however; it *will* reallocate. `LLVMString` should be used
    /// as much as possible to save memory since it is allocated by
    /// LLVM. It's essentially a `CString` with a custom LLVM
    /// deallocator
    #[allow(clippy::inherent_to_string_shadow_display)]
    pub fn to_string(&self) -> String {
        (*self).to_string_lossy().into_owned()
    }

    /// This method will allocate a c string through LLVM
    pub(crate) fn create_from_c_str(string: &CStr) -> LLVMString {
        unsafe { LLVMString::new(LLVMCreateMessage(string.as_ptr() as *const _)) }
    }

    /// This method will allocate a c string through LLVM
    pub(crate) fn create_from_str(string: &str) -> LLVMString {
        debug_assert_eq!(string.as_bytes()[string.len() - 1], 0);

        unsafe { LLVMString::new(LLVMCreateMessage(string.as_ptr() as *const _)) }
    }
}

impl Deref for LLVMString {
    type Target = CStr;

    fn deref(&self) -> &Self::Target {
        unsafe { CStr::from_ptr(self.ptr) }
    }
}

impl Debug for LLVMString {
    fn fmt(&self, f: &mut Formatter) -> Result<(), fmt::Error> {
        write!(f, "{:?}", self.deref())
    }
}

impl Display for LLVMString {
    fn fmt(&self, f: &mut Formatter) -> Result<(), fmt::Error> {
        write!(f, "{:?}", self.deref())
    }
}

impl PartialEq for LLVMString {
    fn eq(&self, other: &LLVMString) -> bool {
        **self == **other
    }
}

impl Error for LLVMString {
    fn description(&self) -> &str {
        self.to_str()
            .expect("Could not convert LLVMString to str (likely invalid unicode)")
    }

    fn cause(&self) -> Option<&dyn Error> {
        None
    }
}

impl Drop for LLVMString {
    fn drop(&mut self) {
        unsafe {
            LLVMDisposeMessage(self.ptr as *mut _);
        }
    }
}

/// This function is very unsafe. Any reference to LLVM data after this function is called will likely segfault.
/// Probably only ever useful to call before your program ends. Might not even be absolutely necessary.
pub unsafe fn shutdown_llvm() {
    use verum_llvm_sys::core::LLVMShutdown;

    LLVMShutdown()
}

/// Returns the major, minor, and patch version of the LLVM in use
pub fn get_llvm_version() -> (u32, u32, u32) {
    let mut major: u32 = 0;
    let mut minor: u32 = 0;
    let mut patch: u32 = 0;

    unsafe { LLVMGetVersion(&mut major, &mut minor, &mut patch) };

    (major, minor, patch)
}

/// Possible errors that can occur when loading a library
#[derive(thiserror::Error, Debug, PartialEq, Eq, Clone, Copy)]
pub enum LoadLibraryError {
    /// The given path could not be converted to a [`&str`]
    #[error("The given path could not be converted to a `&str`")]
    UnicodeError,
    /// The given path could not be loaded as a library
    #[error("The given path could not be loaded as a library")]
    LoadingError,
}

/// Permanently load the dynamic library at the given `path`.
///
/// It is safe to call this function multiple times for the same library.
pub fn load_library_permanently(path: &Path) -> Result<(), LoadLibraryError> {
    let filename = to_c_str(path.to_str().ok_or(LoadLibraryError::UnicodeError)?);

    let error = unsafe { LLVMLoadLibraryPermanently(filename.as_ptr()) == 1 };
    if error {
        return Err(LoadLibraryError::LoadingError);
    }

    Ok(())
}

#[test]
fn test_load_library_permanently() {
    assert_eq!(
        load_library_permanently(Path::new("missing.dll")),
        Err(LoadLibraryError::LoadingError)
    );
}

/// Permanently loads all the symbols visible inside the current program
pub fn load_visible_symbols() {
    unsafe { LLVMLoadLibraryPermanently(std::ptr::null()) };
}

/// Search through all previously loaded dynamic libraries for `symbol`.
///
/// Returns an address of the symbol, if found
pub fn search_for_address_of_symbol(symbol: &str) -> Option<usize> {
    let symbol = to_c_str(symbol);

    let address = unsafe { LLVMSearchForAddressOfSymbol(symbol.as_ptr()) };
    if address.is_null() {
        return None;
    }
    Some(address as usize)
}

#[test]
fn test_load_visible_symbols() {
    // EngineBuilder permanently exposes process symbols during JIT creation.
    // Check first use in a clean process regardless of test order or threads.
    const CHILD: &str = "VERUM_LLVM_VISIBLE_SYMBOLS_CHILD";
    if std::env::var_os(CHILD).is_none() {
        let result = std::process::Command::new(std::env::current_exe().unwrap())
            .env(CHILD, "1")
            .args([
                "--exact",
                "support::test_load_visible_symbols",
                "--test-threads=1",
            ])
            .output()
            .unwrap();
        let stdout = String::from_utf8_lossy(&result.stdout);
        assert!(
            result.status.success() && stdout.contains("1 passed"),
            "{stdout} {}",
            String::from_utf8_lossy(&result.stderr),
        );
        return;
    }
    assert!(search_for_address_of_symbol("malloc").is_none());
    load_visible_symbols();
    assert!(search_for_address_of_symbol("malloc").is_some());
}

/// Determines whether or not LLVM has been configured to run in multithreaded mode. (Inkwell currently does
/// not officially support multithreaded mode)
/// Parse LLVM `cl::opt` command-line options programmatically.
///
/// The host process's argv never reaches LLVM, so internal knobs
/// (`-simplifycfg-sink-common=false`, pass-debug flags, …) are
/// unreachable without this. argv[0] is a dummy program name.
/// LLVM parses these into GLOBAL option storage — call once, before
/// any pass pipeline runs; repeated calls with conflicting values
/// are rejected by LLVM with an error printed to stderr.
pub fn parse_command_line_options(args: &[&str], overview: &str) {
    use verum_llvm_sys::llvm::support::LLVMParseCommandLineOptions;
    let c_args: Vec<std::ffi::CString> = std::iter::once("verum")
        .chain(args.iter().copied())
        .map(|a| std::ffi::CString::new(a).expect("nul in llvm cl option"))
        .collect();
    let ptrs: Vec<*const ::libc::c_char> = c_args.iter().map(|c| c.as_ptr()).collect();
    let c_overview = std::ffi::CString::new(overview).expect("nul in overview");
    unsafe {
        LLVMParseCommandLineOptions(
            ptrs.len() as ::libc::c_int,
            ptrs.as_ptr(),
            c_overview.as_ptr(),
        );
    }
}

pub fn is_multithreaded() -> bool {
    use verum_llvm_sys::core::LLVMIsMultithreaded;

    unsafe { LLVMIsMultithreaded() == 1 }
}

pub fn enable_llvm_pretty_stack_trace() {
    unsafe { LLVMEnablePrettyStackTrace() }
}

/// File names must reach LLVM intact. The general string adapter permits
/// embedded NULs, which would silently redirect a file operation to a prefix.
pub(crate) fn llvm_path(path: &Path) -> Result<CString, LLVMString> {
    let text = path
        .to_str()
        .ok_or_else(|| LLVMString::create_from_c_str(c"LLVM path is not valid UTF-8"))?;
    CString::new(text).map_err(|_| LLVMString::create_from_c_str(c"LLVM path contains NUL"))
}

#[cfg(test)]
#[path = "../../tests/unit/llvm_status.rs"]
mod llvm_status;

/// This function takes in a Rust string and either:
///
/// A) Finds a terminating null byte in the Rust string and can reference it directly like a C string.
///
/// B) Finds no null byte and allocates a new C string based on the input Rust string.
pub(crate) fn to_c_str(mut s: &str) -> Cow<'_, CStr> {
    if s.is_empty() {
        s = "\0";
    }

    // Start from the end of the string as it's the most likely place to find a null byte
    if !s.chars().rev().any(|ch| ch == '\0') {
        return Cow::from(CString::new(s).expect("unreachable since null bytes are checked"));
    }

    unsafe { Cow::from(CStr::from_ptr(s.as_ptr() as *const _)) }
}

#[test]
fn test_to_c_str() {
    assert!(matches!(to_c_str("my string"), Cow::Owned(_)));
    assert!(matches!(to_c_str("my string\0"), Cow::Borrowed(_)));
}
