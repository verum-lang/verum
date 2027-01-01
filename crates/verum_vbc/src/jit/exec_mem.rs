#![allow(missing_docs)]
//! Safe W^X executable code memory for the T6607 Verum-owned baseline JIT.
//!
//! Supported host platforms (strict W^X, zero authored C/C++ shims, documented
//! OS ABI only, deterministic unmap/free on `Drop`):
//! - macOS `aarch64`: `mmap(MAP_JIT)` + `pthread_jit_write_protect_np` + `sys_icache_invalidate`.
//! - macOS `x86_64` (Intel & Rosetta 2): `mmap(RW)` -> copy -> `mprotect(RX)` + `sys_icache_invalidate`.
//! - Linux & FreeBSD `aarch64` / `x86_64`: `mmap(RW)` -> copy -> `mprotect(RX)`
//!   (+ EL0 `ctr_el0` cache-line `dc cvau` / `ic ivau` flush on `aarch64`).
//! - Windows `x86_64` / `aarch64`: `kernel32.dll` `VirtualAlloc(PAGE_READWRITE)`
//!   -> copy -> `VirtualProtect(PAGE_EXECUTE_READ)` + `FlushInstructionCache`.
//!
//! Never executes on unsupported platforms or when host executable-page
//! permissions are denied.

use std::ptr::NonNull;
use verum_common::{List, Text};

/// Default W^X code slab size for [`ExecCodeArena`] (64 KiB = 4 Apple Silicon
/// pages / 16 4 KiB pages / 1 Windows `VirtualAlloc` granularity unit, holding
/// ~200–600 compact baseline-compiled functions per slab to keep hot call
/// graphs inside L1I/ITLB).
#[allow(dead_code)]
const DEFAULT_ARENA_SLAB_BYTES: usize = 64 * 1024;

/// 16-byte entry alignment for AArch64 and x86_64 branch targets inside shared slabs.
#[allow(dead_code)]
const ARENA_CODE_ALIGN: usize = 16;

/// Errors returned when allocating or sealing executable memory.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExecMemError {
    /// Current target architecture or OS is not supported by this native backend.
    UnsupportedTarget(Text),
    /// Empty code buffer is not executable.
    EmptyCode,
    /// Host OS denied executable memory mapping (`mmap` / `mprotect` / `VirtualAlloc` failed).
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

/// Flush the host instruction cache over `[start, start + len)` after writing
/// fresh machine code bytes.
#[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd")
))]
#[inline]
unsafe fn flush_unix_icache(start: *mut u8, len: usize) {
    if len == 0 {
        return;
    }
    #[cfg(target_os = "macos")]
    {
        unsafe extern "C" {
            fn sys_icache_invalidate(start: *mut libc::c_void, len: libc::size_t);
        }
        // SAFETY: Documented Apple libSystem ABI; invalidates I-cache on Apple
        // Silicon and translation caches under Rosetta 2 on x86_64 macOS.
        unsafe {
            sys_icache_invalidate(start.cast(), len);
        }
    }
    #[cfg(all(target_arch = "aarch64", any(target_os = "linux", target_os = "freebsd")))]
    {
        // SAFETY: ARMv8 Architecture Reference Manual §B2.4.4 EL0 self-modifying
        // code sequence: clean D-cache lines to PoU (`dc cvau`), barrier, then
        // invalidate I-cache lines to PoU (`ic ivau`), barrier + `isb`.
        unsafe {
            let ctr: u64;
            core::arch::asm!(
                "mrs {0}, ctr_el0",
                out(reg) ctr,
                options(nomem, nostack, preserves_flags),
            );
            let dline = 4usize << ((ctr >> 16) & 0xF);
            let iline = 4usize << (ctr & 0xF);
            let addr = start as usize;
            let end = addr.saturating_add(len);
            let mut cur = addr & !(dline - 1);
            while cur < end {
                core::arch::asm!(
                    "dc cvau, {0}",
                    in(reg) cur,
                    options(nostack, preserves_flags),
                );
                cur = cur.saturating_add(dline);
            }
            core::arch::asm!("dsb ish", options(nostack, preserves_flags));
            let mut cur = addr & !(iline - 1);
            while cur < end {
                core::arch::asm!(
                    "ic ivau, {0}",
                    in(reg) cur,
                    options(nostack, preserves_flags),
                );
                cur = cur.saturating_add(iline);
            }
            core::arch::asm!("dsb ish", "isb", options(nostack, preserves_flags));
        }
    }
    #[cfg(all(target_arch = "x86_64", any(target_os = "linux", target_os = "freebsd")))]
    {
        // x86_64 hardware keeps I-cache coherent with D-cache stores and
        // `mprotect` serializes instruction fetch across cores.
        let _ = (start, len);
    }
}

#[cfg(all(
    any(target_arch = "x86_64", target_arch = "aarch64"),
    target_os = "windows"
))]
mod win32 {
    use core::ffi::c_void;

    pub const MEM_COMMIT: u32 = 0x0000_1000;
    pub const MEM_RESERVE: u32 = 0x0000_2000;
    pub const MEM_RELEASE: u32 = 0x0000_8000;
    pub const PAGE_READWRITE: u32 = 0x04;
    pub const PAGE_EXECUTE_READ: u32 = 0x20;

    #[link(name = "kernel32")]
    unsafe extern "system" {
        pub fn VirtualAlloc(
            lp_address: *mut c_void,
            dw_size: usize,
            fl_allocation_type: u32,
            fl_protect: u32,
        ) -> *mut c_void;
        pub fn VirtualProtect(
            lp_address: *mut c_void,
            dw_size: usize,
            fl_new_protect: u32,
            lpfl_old_protect: *mut u32,
        ) -> i32;
        pub fn VirtualFree(lp_address: *mut c_void, dw_size: usize, dw_free_type: u32) -> i32;
        pub fn GetCurrentProcess() -> *mut c_void;
        pub fn FlushInstructionCache(
            h_process: *mut c_void,
            lp_base_address: *const c_void,
            dw_size: usize,
        ) -> i32;
    }
}

#[cfg(all(
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(target_os = "macos", target_os = "linux", target_os = "freebsd")
))]
fn round_up_page(bytes: usize, fallback_page: usize) -> Result<usize, ExecMemError> {
    let page_size = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
    let page = if page_size > 0 {
        page_size as usize
    } else {
        fallback_page
    };
    let rounded = bytes
        .checked_add(page - 1)
        .ok_or_else(|| ExecMemError::HostPermissionDenied("code length overflow".into()))?
        / page
        * page;
    Ok(rounded)
}

#[cfg(all(
    any(target_arch = "x86_64", target_arch = "aarch64"),
    target_os = "windows"
))]
fn round_up_win_page(bytes: usize) -> Result<usize, ExecMemError> {
    const WIN_PAGE: usize = 4096;
    let rounded = bytes
        .checked_add(WIN_PAGE - 1)
        .ok_or_else(|| ExecMemError::HostPermissionDenied("code length overflow".into()))?
        / WIN_PAGE
        * WIN_PAGE;
    Ok(rounded)
}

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
        }
        let map_len = round_up_page(code.len(), 16384)?;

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
                format!(
                    "mmap(MAP_JIT, {map_len}) failed: {}",
                    std::io::Error::last_os_error()
                )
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
            flush_unix_icache(ptr.as_ptr(), code.len());
        }

        Ok(Self {
            ptr,
            map_len,
            code_len: code.len(),
        })
    }

    #[cfg(any(
        all(target_arch = "x86_64", target_os = "macos"),
        all(
            any(target_arch = "aarch64", target_arch = "x86_64"),
            any(target_os = "linux", target_os = "freebsd")
        )
    ))]
    pub fn from_bytes(code: &[u8]) -> Result<Self, ExecMemError> {
        if code.is_empty() {
            return Err(ExecMemError::EmptyCode);
        }
        let map_len = round_up_page(code.len(), 4096)?;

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
                format!(
                    "mmap(RW, {map_len}) failed: {}",
                    std::io::Error::last_os_error()
                )
                .into(),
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
            flush_unix_icache(ptr.as_ptr(), code.len());
        }
        Ok(Self {
            ptr,
            map_len,
            code_len: code.len(),
        })
    }

    #[cfg(all(
        any(target_arch = "x86_64", target_arch = "aarch64"),
        target_os = "windows"
    ))]
    pub fn from_bytes(code: &[u8]) -> Result<Self, ExecMemError> {
        if code.is_empty() {
            return Err(ExecMemError::EmptyCode);
        }
        let map_len = round_up_win_page(code.len())?;
        // SAFETY: Documented kernel32.dll ABI; allocate RW, copy, seal RX, flush icache.
        let raw = unsafe {
            win32::VirtualAlloc(
                std::ptr::null_mut(),
                map_len,
                win32::MEM_COMMIT | win32::MEM_RESERVE,
                win32::PAGE_READWRITE,
            )
        };
        let ptr = NonNull::new(raw.cast::<u8>()).ok_or_else(|| {
            ExecMemError::HostPermissionDenied(
                format!(
                    "VirtualAlloc(RW, {map_len}) failed: {}",
                    std::io::Error::last_os_error()
                )
                .into(),
            )
        })?;
        unsafe {
            std::ptr::copy_nonoverlapping(code.as_ptr(), ptr.as_ptr(), code.len());
            let mut old_protect: u32 = 0;
            if win32::VirtualProtect(
                ptr.as_ptr().cast(),
                map_len,
                win32::PAGE_EXECUTE_READ,
                &mut old_protect,
            ) == 0
            {
                let err = std::io::Error::last_os_error();
                win32::VirtualFree(ptr.as_ptr().cast(), 0, win32::MEM_RELEASE);
                return Err(ExecMemError::HostPermissionDenied(
                    format!("VirtualProtect(RX) failed: {err}").into(),
                ));
            }
            win32::FlushInstructionCache(
                win32::GetCurrentProcess(),
                ptr.as_ptr().cast(),
                code.len(),
            );
        }
        Ok(Self {
            ptr,
            map_len,
            code_len: code.len(),
        })
    }

    #[cfg(not(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        any(
            target_os = "macos",
            target_os = "linux",
            target_os = "freebsd",
            target_os = "windows"
        )
    )))]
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
        #[cfg(all(
            any(target_arch = "aarch64", target_arch = "x86_64"),
            any(target_os = "macos", target_os = "linux", target_os = "freebsd")
        ))]
        unsafe {
            // SAFETY: `self.ptr` and `self.map_len` came directly from a successful `mmap`.
            libc::munmap(self.ptr.as_ptr().cast(), self.map_len);
        }
        #[cfg(all(
            any(target_arch = "x86_64", target_arch = "aarch64"),
            target_os = "windows"
        ))]
        unsafe {
            // SAFETY: `self.ptr` came directly from a successful `VirtualAlloc`.
            win32::VirtualFree(self.ptr.as_ptr().cast(), 0, win32::MEM_RELEASE);
        }
    }
}

#[allow(dead_code)]
struct ArenaSlab {
    ptr: NonNull<u8>,
    map_len: usize,
    used: usize,
}

impl Drop for ArenaSlab {
    fn drop(&mut self) {
        #[cfg(all(
            any(target_arch = "aarch64", target_arch = "x86_64"),
            any(target_os = "macos", target_os = "linux", target_os = "freebsd")
        ))]
        unsafe {
            // SAFETY: `self.ptr` and `self.map_len` came directly from a successful `mmap`.
            libc::munmap(self.ptr.as_ptr().cast(), self.map_len);
        }
        #[cfg(all(
            any(target_arch = "x86_64", target_arch = "aarch64"),
            target_os = "windows"
        ))]
        unsafe {
            // SAFETY: `self.ptr` came directly from a successful `VirtualAlloc`.
            win32::VirtualFree(self.ptr.as_ptr().cast(), 0, win32::MEM_RELEASE);
        }
    }
}

/// Shared W^X bump-allocated executable code arena owned by a single
/// [`super::JitCache`]. Packs many compiled functions densely into 64 KiB
/// slabs (keeping large call graphs inside L1I/ITLB instead of allocating one
/// OS page per function) and unmaps every slab deterministically on `Drop`.
#[derive(Default)]
pub struct ExecCodeArena {
    slabs: List<ArenaSlab>,
    total_code_bytes: usize,
    total_mapped_bytes: usize,
}

// SAFETY: Slabs are immutable once sealed RX and mutated only through `&mut self`
// during single-owner JIT compilation; pointers never move while `ExecCodeArena` lives.
unsafe impl Send for ExecCodeArena {}
unsafe impl Sync for ExecCodeArena {}

impl ExecCodeArena {
    pub fn new() -> Self {
        Self::default()
    }

    /// Append `code` into a 16-byte-aligned RX slice inside the arena and
    /// return its pinned entry pointer.
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    pub fn allocate(&mut self, code: &[u8]) -> Result<NonNull<u8>, ExecMemError> {
        if code.is_empty() {
            return Err(ExecMemError::EmptyCode);
        }
        unsafe extern "C" {
            fn pthread_jit_write_protect_np(enabled: libc::c_int);
        }

        let need_new_slab = match self.slabs.last() {
            Some(slab) => {
                let aligned = (slab.used + (ARENA_CODE_ALIGN - 1)) & !(ARENA_CODE_ALIGN - 1);
                aligned
                    .checked_add(code.len())
                    .is_none_or(|end| end > slab.map_len)
            }
            None => true,
        };

        if need_new_slab {
            let target = code.len().max(DEFAULT_ARENA_SLAB_BYTES);
            let map_len = round_up_page(target, 16384)?;
            // SAFETY: Anonymous MAP_JIT slab owned by `ArenaSlab` and unmapped on Drop.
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
                    format!(
                        "mmap(MAP_JIT, {map_len}) failed: {}",
                        std::io::Error::last_os_error()
                    )
                    .into(),
                ));
            }
            let ptr = NonNull::new(raw.cast::<u8>()).ok_or_else(|| {
                ExecMemError::HostPermissionDenied("mmap returned null pointer".into())
            })?;
            self.slabs.push(ArenaSlab {
                ptr,
                map_len,
                used: 0,
            });
            self.total_mapped_bytes = self.total_mapped_bytes.saturating_add(map_len);
        }

        let slab = self.slabs.last_mut().expect("slab allocated");
        let aligned = (slab.used + (ARENA_CODE_ALIGN - 1)) & !(ARENA_CODE_ALIGN - 1);
        // SAFETY: `aligned + code.len() <= slab.map_len` verified above.
        // Toggle thread-local APRR write-enable (0) -> copy -> seal execute-only (1) -> flush icache.
        let dst = unsafe {
            let dst = slab.ptr.as_ptr().add(aligned);
            pthread_jit_write_protect_np(0);
            std::ptr::copy_nonoverlapping(code.as_ptr(), dst, code.len());
            pthread_jit_write_protect_np(1);
            flush_unix_icache(dst, code.len());
            NonNull::new_unchecked(dst)
        };
        slab.used = aligned + code.len();
        self.total_code_bytes = self.total_code_bytes.saturating_add(code.len());
        Ok(dst)
    }

    #[cfg(any(
        all(target_arch = "x86_64", target_os = "macos"),
        all(
            any(target_arch = "aarch64", target_arch = "x86_64"),
            any(target_os = "linux", target_os = "freebsd")
        )
    ))]
    pub fn allocate(&mut self, code: &[u8]) -> Result<NonNull<u8>, ExecMemError> {
        if code.is_empty() {
            return Err(ExecMemError::EmptyCode);
        }
        let can_reuse = match self.slabs.last() {
            Some(slab) => {
                let aligned = (slab.used + (ARENA_CODE_ALIGN - 1)) & !(ARENA_CODE_ALIGN - 1);
                aligned
                    .checked_add(code.len())
                    .is_some_and(|end| end <= slab.map_len)
            }
            None => false,
        };

        if can_reuse {
            let slab = self.slabs.last_mut().expect("slab present");
            let aligned = (slab.used + (ARENA_CODE_ALIGN - 1)) & !(ARENA_CODE_ALIGN - 1);
            // SAFETY: Single-owner `&mut self`; briefly toggle RW -> copy -> RX (strict W^X).
            unsafe {
                if libc::mprotect(
                    slab.ptr.as_ptr().cast(),
                    slab.map_len,
                    libc::PROT_READ | libc::PROT_WRITE,
                ) == 0
                {
                    let dst = slab.ptr.as_ptr().add(aligned);
                    std::ptr::copy_nonoverlapping(code.as_ptr(), dst, code.len());
                    let rx_ok = libc::mprotect(
                        slab.ptr.as_ptr().cast(),
                        slab.map_len,
                        libc::PROT_READ | libc::PROT_EXEC,
                    ) == 0;
                    if !rx_ok {
                        return Err(ExecMemError::HostPermissionDenied(
                            format!("mprotect(RX) failed: {}", std::io::Error::last_os_error())
                                .into(),
                        ));
                    }
                    flush_unix_icache(dst, code.len());
                    slab.used = aligned + code.len();
                    self.total_code_bytes = self.total_code_bytes.saturating_add(code.len());
                    return Ok(NonNull::new_unchecked(dst));
                }
            }
        }

        let target = code.len().max(DEFAULT_ARENA_SLAB_BYTES);
        let map_len = round_up_page(target, 4096)?;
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
                format!(
                    "mmap(RW, {map_len}) failed: {}",
                    std::io::Error::last_os_error()
                )
                .into(),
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
            flush_unix_icache(ptr.as_ptr(), code.len());
        }
        self.slabs.push(ArenaSlab {
            ptr,
            map_len,
            used: code.len(),
        });
        self.total_code_bytes = self.total_code_bytes.saturating_add(code.len());
        self.total_mapped_bytes = self.total_mapped_bytes.saturating_add(map_len);
        Ok(ptr)
    }

    #[cfg(all(
        any(target_arch = "x86_64", target_arch = "aarch64"),
        target_os = "windows"
    ))]
    pub fn allocate(&mut self, code: &[u8]) -> Result<NonNull<u8>, ExecMemError> {
        if code.is_empty() {
            return Err(ExecMemError::EmptyCode);
        }
        let can_reuse = match self.slabs.last() {
            Some(slab) => {
                let aligned = (slab.used + (ARENA_CODE_ALIGN - 1)) & !(ARENA_CODE_ALIGN - 1);
                aligned
                    .checked_add(code.len())
                    .is_some_and(|end| end <= slab.map_len)
            }
            None => false,
        };

        if can_reuse {
            let slab = self.slabs.last_mut().expect("slab present");
            let aligned = (slab.used + (ARENA_CODE_ALIGN - 1)) & !(ARENA_CODE_ALIGN - 1);
            // SAFETY: Single-owner `&mut self`; briefly toggle RW -> copy -> RX (strict W^X).
            unsafe {
                let mut old_protect: u32 = 0;
                if win32::VirtualProtect(
                    slab.ptr.as_ptr().cast(),
                    slab.map_len,
                    win32::PAGE_READWRITE,
                    &mut old_protect,
                ) != 0
                {
                    let dst = slab.ptr.as_ptr().add(aligned);
                    std::ptr::copy_nonoverlapping(code.as_ptr(), dst, code.len());
                    let rx_ok = win32::VirtualProtect(
                        slab.ptr.as_ptr().cast(),
                        slab.map_len,
                        win32::PAGE_EXECUTE_READ,
                        &mut old_protect,
                    ) != 0;
                    if !rx_ok {
                        return Err(ExecMemError::HostPermissionDenied(
                            format!(
                                "VirtualProtect(RX) failed: {}",
                                std::io::Error::last_os_error()
                            )
                            .into(),
                        ));
                    }
                    win32::FlushInstructionCache(
                        win32::GetCurrentProcess(),
                        dst.cast(),
                        code.len(),
                    );
                    slab.used = aligned + code.len();
                    self.total_code_bytes = self.total_code_bytes.saturating_add(code.len());
                    return Ok(NonNull::new_unchecked(dst));
                }
            }
        }

        let target = code.len().max(DEFAULT_ARENA_SLAB_BYTES);
        let map_len = round_up_win_page(target)?;
        let raw = unsafe {
            win32::VirtualAlloc(
                std::ptr::null_mut(),
                map_len,
                win32::MEM_COMMIT | win32::MEM_RESERVE,
                win32::PAGE_READWRITE,
            )
        };
        let ptr = NonNull::new(raw.cast::<u8>()).ok_or_else(|| {
            ExecMemError::HostPermissionDenied(
                format!(
                    "VirtualAlloc(RW, {map_len}) failed: {}",
                    std::io::Error::last_os_error()
                )
                .into(),
            )
        })?;
        unsafe {
            std::ptr::copy_nonoverlapping(code.as_ptr(), ptr.as_ptr(), code.len());
            let mut old_protect: u32 = 0;
            if win32::VirtualProtect(
                ptr.as_ptr().cast(),
                map_len,
                win32::PAGE_EXECUTE_READ,
                &mut old_protect,
            ) == 0
            {
                let err = std::io::Error::last_os_error();
                win32::VirtualFree(ptr.as_ptr().cast(), 0, win32::MEM_RELEASE);
                return Err(ExecMemError::HostPermissionDenied(
                    format!("VirtualProtect(RX) failed: {err}").into(),
                ));
            }
            win32::FlushInstructionCache(
                win32::GetCurrentProcess(),
                ptr.as_ptr().cast(),
                code.len(),
            );
        }
        self.slabs.push(ArenaSlab {
            ptr,
            map_len,
            used: code.len(),
        });
        self.total_code_bytes = self.total_code_bytes.saturating_add(code.len());
        self.total_mapped_bytes = self.total_mapped_bytes.saturating_add(map_len);
        Ok(ptr)
    }

    #[cfg(not(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        any(
            target_os = "macos",
            target_os = "linux",
            target_os = "freebsd",
            target_os = "windows"
        )
    )))]
    pub fn allocate(&mut self, _code: &[u8]) -> Result<NonNull<u8>, ExecMemError> {
        Err(ExecMemError::UnsupportedTarget(
            format!("{}-{}", std::env::consts::ARCH, std::env::consts::OS).into(),
        ))
    }

    /// Append multiple 16-byte-aligned code slices into a single contiguous
    /// arena span under one W^X write-enable window and one icache flush,
    /// returning each chunk's pinned entry pointer in order (T6975).
    pub fn allocate_batch(&mut self, chunks: &[&[u8]]) -> Result<List<NonNull<u8>>, ExecMemError> {
        if chunks.is_empty() {
            return Ok(List::new());
        }
        if chunks.len() == 1 {
            let ptr = self.allocate(chunks[0])?;
            let mut out = List::with_capacity(1);
            out.push(ptr);
            return Ok(out);
        }
        let mut offsets: List<usize> = List::with_capacity(chunks.len());
        let mut total = 0usize;
        for chunk in chunks {
            if chunk.is_empty() {
                return Err(ExecMemError::EmptyCode);
            }
            let aligned = (total + (ARENA_CODE_ALIGN - 1)) & !(ARENA_CODE_ALIGN - 1);
            offsets.push(aligned);
            total = aligned
                .checked_add(chunk.len())
                .ok_or(ExecMemError::EmptyCode)?;
        }
        let mut combined = vec![0u8; total];
        for (chunk, &off) in chunks.iter().zip(offsets.iter()) {
            combined[off..off + chunk.len()].copy_from_slice(chunk);
        }
        let base = self.allocate(&combined)?;
        let mut ptrs = List::with_capacity(chunks.len());
        for &off in &offsets {
            // SAFETY: `off < combined.len()` and `base` owns `combined.len()` bytes.
            ptrs.push(unsafe { NonNull::new_unchecked(base.as_ptr().add(off)) });
        }
        Ok(ptrs)
    }

    #[inline]
    pub fn total_code_bytes(&self) -> usize {
        self.total_code_bytes
    }

    #[inline]
    pub fn total_mapped_bytes(&self) -> usize {
        self.total_mapped_bytes
    }

    #[inline]
    pub fn slab_count(&self) -> usize {
        self.slabs.len()
    }
}
