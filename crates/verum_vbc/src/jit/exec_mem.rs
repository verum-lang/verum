#![allow(missing_docs)]
//! Safe W^X executable code buffer for the T6607 Verum-owned baseline JIT prototype.
//!
//! Never executes on unsupported platforms or when host executable-page
//! permissions are denied; cleanly unmaps all pages on `Drop`.

use std::ptr::NonNull;
use verum_common::Text;

/// Errors returned when allocating or sealing executable memory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExecMemError {
    /// Current target architecture or OS is not supported by this native backend.
    UnsupportedTarget(Text),
    /// Empty code buffer is not executable.
    EmptyCode,
    /// Host OS denied executable memory mapping (`mmap` / `mprotect` failed).
    HostPermissionDenied(Text),
}

impl std::fmt::Display for ExecMemError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnsupportedTarget(msg) => write!(f, "unsupported JIT target: {msg}"),
            Self::EmptyCode => write!(f, "cannot map empty JIT code buffer"),
            Self::HostPermissionDenied(msg) => write!(f, "host denied JIT execution memory: {msg}"),
        }
    }
}

impl std::error::Error for ExecMemError {}

/// Owned W^X executable memory region unmapped deterministically on `Drop`.
pub struct ExecCodeBuffer {
    ptr: NonNull<u8>,
    map_len: usize,
    code_len: usize,
}

// SAFETY: The mapped code bytes are immutable once sealed as RX and contain no
// interior mutability or thread-local addresses.
unsafe impl Send for ExecCodeBuffer {}
unsafe impl Sync for ExecCodeBuffer {}

impl ExecCodeBuffer {
    /// Copy `code` bytes into a freshly mapped W^X executable memory page and
    /// flush the instruction cache.
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    pub fn from_bytes(code: &[u8]) -> Result<Self, ExecMemError> {
        if code.is_empty() {
            return Err(ExecMemError::EmptyCode);
        }
        unsafe extern "C" {
            fn pthread_jit_write_protect_np(enabled: libc::c_int);
            fn sys_icache_invalidate(start: *mut libc::c_void, len: libc::size_t);
        }
        let page_size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        let page = if page_size > 0 { page_size as usize } else { 16384 };
        let map_len = (code.len().checked_add(page - 1).ok_or_else(|| {
            ExecMemError::HostPermissionDenied("code length overflow".into())
        })? / page)
            * page;

        // SAFETY: Anonymous MAP_JIT page requested from macOS kernel.
        // We immediately check MAP_FAILED and toggle W^X via pthread_jit_write_protect_np.
        let raw = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                map_len,
                libc::PROT_READ | libc::PROT_WRITE | libc::PROT_EXEC,
                libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_JIT,
                -1,
                0,
            )
        };
        if raw == libc::MAP_FAILED || raw.is_null() {
            return Err(ExecMemError::HostPermissionDenied(
                format!("mmap(MAP_JIT, {map_len}) failed: {}", std::io::Error::last_os_error())
                    .into(),
            ));
        }

        let ptr = NonNull::new(raw.cast::<u8>()).ok_or_else(|| {
            ExecMemError::HostPermissionDenied("mmap returned null pointer".into())
        })?;

        // SAFETY: Toggle thread-local APRR write-enable (0) -> copy bytes ->
        // restore execute-only (1) -> invalidate icache over the written range.
        unsafe {
            pthread_jit_write_protect_np(0);
            std::ptr::copy_nonoverlapping(code.as_ptr(), ptr.as_ptr(), code.len());
            pthread_jit_write_protect_np(1);
            sys_icache_invalidate(ptr.as_ptr().cast(), code.len());
        }

        Ok(Self {
            ptr,
            map_len,
            code_len: code.len(),
        })
    }

    #[cfg(all(target_arch = "aarch64", target_os = "linux"))]
    pub fn from_bytes(code: &[u8]) -> Result<Self, ExecMemError> {
        if code.is_empty() {
            return Err(ExecMemError::EmptyCode);
        }
        let page_size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        let page = if page_size > 0 { page_size as usize } else { 4096 };
        let map_len = (code.len().checked_add(page - 1).ok_or_else(|| {
            ExecMemError::HostPermissionDenied("code length overflow".into())
        })? / page)
            * page;

        // SAFETY: Allocate RW anonymous memory, write bytes, then flip strictly to RX (W^X).
        let raw = unsafe {
            libc::mmap(
                std::ptr::null_mut(),
                map_len,
                libc::PROT_READ | libc::PROT_WRITE,
                libc::MAP_PRIVATE | libc::MAP_ANON,
                -1,
                0,
            )
        };
        if raw == libc::MAP_FAILED || raw.is_null() {
            return Err(ExecMemError::HostPermissionDenied(
                format!("mmap(RW, {map_len}) failed: {}", std::io::Error::last_os_error()).into(),
            ));
        }
        let ptr = NonNull::new(raw.cast::<u8>()).ok_or_else(|| {
            ExecMemError::HostPermissionDenied("mmap returned null pointer".into())
        })?;
        unsafe {
            std::ptr::copy_nonoverlapping(code.as_ptr(), ptr.as_ptr(), code.len());
            if libc::mprotect(ptr.as_ptr().cast(), map_len, libc::PROT_READ | libc::PROT_EXEC) != 0
            {
                let err = std::io::Error::last_os_error();
                libc::munmap(ptr.as_ptr().cast(), map_len);
                return Err(ExecMemError::HostPermissionDenied(
                    format!("mprotect(RX) failed: {err}").into(),
                ));
            }
            // Flush AArch64 data/instruction caches before execution.
            core::arch::asm!("dsb ish", "isb", options(nostack, preserves_flags));
        }
        Ok(Self {
            ptr,
            map_len,
            code_len: code.len(),
        })
    }

    #[cfg(not(all(target_arch = "aarch64", any(target_os = "macos", target_os = "linux"))))]
    pub fn from_bytes(_code: &[u8]) -> Result<Self, ExecMemError> {
        Err(ExecMemError::UnsupportedTarget(
            format!("{}-{}", std::env::consts::ARCH, std::env::consts::OS).into(),
        ))
    }

    /// Raw entry pointer to the beginning of the emitted native function.
    #[inline]
    pub fn as_ptr(&self) -> *const u8 {
        self.ptr.as_ptr()
    }

    /// Emitted machine-code size in bytes.
    #[inline]
    pub fn code_len(&self) -> usize {
        self.code_len
    }

    /// OS page-aligned mapped size in bytes.
    #[inline]
    pub fn mapped_len(&self) -> usize {
        self.map_len
    }
}

impl Drop for ExecCodeBuffer {
    fn drop(&mut self) {
        #[cfg(unix)]
        unsafe {
            // SAFETY: `self.ptr` and `self.map_len` came directly from a successful `mmap`.
            libc::munmap(self.ptr.as_ptr().cast(), self.map_len);
        }
    }
}
