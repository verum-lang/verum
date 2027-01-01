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
/// pages / 16 4 KiB pages / 1 Windows `VirtualAlloc` granularity unit).
/// Pack related entries into one publication with `allocate_batch`.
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
    #[cfg(all(
        target_arch = "aarch64",
        any(target_os = "linux", target_os = "freebsd")
    ))]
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
    #[cfg(all(
        target_arch = "x86_64",
        any(target_os = "linux", target_os = "freebsd")
    ))]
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

    // SYSTEM_INFO on both supported 64-bit Windows targets.
    #[repr(C)]
    #[derive(Default)]
    pub struct SystemInfo {
        architecture_and_reserved: u32,
        pub page_size: u32,
        minimum_address: usize,
        maximum_address: usize,
        processor_mask: usize,
        processor_count: u32,
        processor_type: u32,
        allocation_granularity: u32,
        processor_level: u16,
        processor_revision: u16,
    }

    #[link(name = "kernel32")]
    unsafe extern "system" {
        pub fn GetSystemInfo(info: *mut SystemInfo);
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

fn overflow() -> ExecMemError {
    ExecMemError::HostPermissionDenied("invalid JIT mapping size".into())
}

fn round_up(n: usize, unit: usize) -> Result<usize, ExecMemError> {
    n.checked_next_multiple_of(unit)
        .filter(|&size| size <= isize::MAX as usize)
        .ok_or_else(overflow)
}

// A wrong fallback here could let publication change protections on the
// previous entry. Query the real page size once and fail closed on error.
fn page_size() -> Result<usize, ExecMemError> {
    static PAGE: std::sync::OnceLock<usize> = std::sync::OnceLock::new();
    let page = *PAGE.get_or_init(|| {
        #[cfg(all(
            any(target_arch = "aarch64", target_arch = "x86_64"),
            any(target_os = "macos", target_os = "linux", target_os = "freebsd")
        ))]
        {
            // SAFETY: sysconf takes a constant selector, with no pointer arguments.
            let n = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
            return usize::try_from(n).unwrap_or_default();
        }
        #[cfg(all(
            any(target_arch = "x86_64", target_arch = "aarch64"),
            target_os = "windows"
        ))]
        {
            let mut info = win32::SystemInfo::default();
            // SAFETY: initialized, correctly aligned SYSTEM_INFO for this process.
            unsafe { win32::GetSystemInfo(&mut info) };
            return info.page_size as usize;
        }
        #[allow(unreachable_code)]
        0
    });
    if page == 0 || !page.is_multiple_of(ARENA_CODE_ALIGN) {
        return Err(ExecMemError::UnsupportedTarget(
            format!("{}-{}", std::env::consts::ARCH, std::env::consts::OS).into(),
        ));
    }
    Ok(page)
}

/// One publication. Validate every offset before opening the write window.
/// The fresh anonymous mapping provides zero padding between entries.
struct Batch<'a> {
    parts: &'a [&'a [u8]],
    len: usize,
}

impl<'a> Batch<'a> {
    fn new(parts: &'a [&'a [u8]]) -> Result<Self, ExecMemError> {
        let mut len = 0usize;
        for part in parts {
            if part.is_empty() {
                return Err(ExecMemError::EmptyCode);
            }
            len = round_up(len, ARENA_CODE_ALIGN)?
                .checked_add(part.len())
                .ok_or_else(overflow)?;
        }
        if len == 0 {
            return Err(ExecMemError::EmptyCode);
        }
        Ok(Self { parts, len })
    }

    #[inline]
    fn entries(&self) -> impl Iterator<Item = (usize, &[u8])> {
        self.parts.iter().scan(0usize, |offset, &part| {
            let at = (*offset).next_multiple_of(ARENA_CODE_ALIGN);
            *offset = at + part.len();
            Some((at, part))
        })
    }

    // SAFETY: dst owns len fresh writable bytes, disjoint from every part.
    unsafe fn copy_to(&self, dst: NonNull<u8>) {
        for (offset, part) in self.entries() {
            // SAFETY: new checked these same offsets before any mutation.
            unsafe {
                std::ptr::copy_nonoverlapping(part.as_ptr(), dst.as_ptr().add(offset), part.len());
            }
        }
    }
}

struct ArenaSlab {
    ptr: NonNull<u8>,
    map_len: usize,
    used: usize,
}

impl ArenaSlab {
    fn new(bytes: usize) -> Result<Self, ExecMemError> {
        let map_len = round_up(bytes, page_size()?)?;
        let ptr = Self::map(map_len)?;
        Ok(Self {
            ptr,
            map_len,
            used: 0,
        })
    }

    #[cfg(all(
        any(target_arch = "aarch64", target_arch = "x86_64"),
        any(target_os = "macos", target_os = "linux", target_os = "freebsd")
    ))]
    fn map(map_len: usize) -> Result<NonNull<u8>, ExecMemError> {
        let flags = libc::MAP_PRIVATE | libc::MAP_ANON;
        let prot = libc::PROT_READ | libc::PROT_WRITE;
        #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
        let (flags, prot) = (flags | libc::MAP_JIT, prot | libc::PROT_EXEC);
        // SAFETY: fresh anonymous mapping, owned until ArenaSlab::drop.
        let raw = unsafe { libc::mmap(std::ptr::null_mut(), map_len, prot, flags, -1, 0) };
        if raw == libc::MAP_FAILED {
            return Err(host_error("mmap"));
        }
        NonNull::new(raw.cast()).ok_or_else(|| {
            // SAFETY: mapping succeeded at address zero, which we cannot represent.
            unsafe { libc::munmap(raw, map_len) };
            ExecMemError::HostPermissionDenied("mmap returned null".into())
        })
    }

    #[cfg(all(
        any(target_arch = "x86_64", target_arch = "aarch64"),
        target_os = "windows"
    ))]
    fn map(map_len: usize) -> Result<NonNull<u8>, ExecMemError> {
        // SAFETY: fresh, unshared committed pages owned by this slab.
        let raw = unsafe {
            win32::VirtualAlloc(
                std::ptr::null_mut(),
                map_len,
                win32::MEM_COMMIT | win32::MEM_RESERVE,
                win32::PAGE_READWRITE,
            )
        };
        NonNull::new(raw.cast()).ok_or_else(|| host_error("VirtualAlloc"))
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
    fn map(_: usize) -> Result<NonNull<u8>, ExecMemError> {
        Err(ExecMemError::UnsupportedTarget(std::env::consts::OS.into()))
    }

    fn remaining(&self) -> usize {
        self.map_len - self.used
    }

    fn append(
        &mut self,
        span: usize,
        publish: impl FnOnce(NonNull<u8>, usize) -> Result<(), ExecMemError>,
    ) -> Result<NonNull<u8>, ExecMemError> {
        if span > self.remaining() {
            return Err(overflow());
        }
        // SAFETY: span is nonempty and fits wholly within untouched storage.
        let dst = unsafe { self.ptr.add(self.used) };
        // A failed protection change can have partial effects. Never write
        // to any part of this span again, even if publication fails.
        self.used += span;
        publish(dst, span)?;
        Ok(dst)
    }
}

#[cfg(any(
    all(
        target_arch = "aarch64",
        any(
            target_os = "macos",
            target_os = "linux",
            target_os = "freebsd",
            target_os = "windows"
        )
    ),
    all(
        target_arch = "x86_64",
        any(
            target_os = "macos",
            target_os = "linux",
            target_os = "freebsd",
            target_os = "windows"
        )
    )
))]
fn host_error(op: &str) -> ExecMemError {
    ExecMemError::HostPermissionDenied(
        format!("{op} failed: {}", std::io::Error::last_os_error()).into(),
    )
}

// SAFETY: dst names an exclusive fresh span of the current slab that
// contains at least batch.len bytes. Only a successful return exposes it.
unsafe fn publish(batch: &Batch<'_>, dst: NonNull<u8>, span: usize) -> Result<(), ExecMemError> {
    #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
    {
        unsafe extern "C" {
            fn pthread_jit_write_protect_np(enabled: libc::c_int);
        }
        // SAFETY: per-thread Apple write window. All range checks and
        // allocation precede it. Copy is infallible and invokes no user code.
        unsafe {
            pthread_jit_write_protect_np(0);
            batch.copy_to(dst);
            pthread_jit_write_protect_np(1);
            flush_unix_icache(dst.as_ptr(), batch.len);
        }
        let _ = span;
        Ok(())
    }

    #[cfg(any(
        all(target_arch = "x86_64", target_os = "macos"),
        all(
            any(target_arch = "aarch64", target_arch = "x86_64"),
            any(target_os = "linux", target_os = "freebsd")
        )
    ))]
    {
        // SAFETY: dst and span cover only previously unused whole pages.
        unsafe {
            batch.copy_to(dst);
            if libc::mprotect(dst.as_ptr().cast(), span, libc::PROT_READ | libc::PROT_EXEC) != 0 {
                return Err(host_error("mprotect(RX)"));
            }
            flush_unix_icache(dst.as_ptr(), batch.len);
        }
        Ok(())
    }

    #[cfg(all(
        any(target_arch = "x86_64", target_arch = "aarch64"),
        target_os = "windows"
    ))]
    {
        // SAFETY: the page range is committed, unused and belongs to a single reservation.
        unsafe {
            batch.copy_to(dst);
            let mut old = 0;
            if win32::VirtualProtect(
                dst.as_ptr().cast(),
                span,
                win32::PAGE_EXECUTE_READ,
                &mut old,
            ) == 0
            {
                return Err(host_error("VirtualProtect(RX)"));
            }
            if win32::FlushInstructionCache(
                win32::GetCurrentProcess(),
                dst.as_ptr().cast(),
                batch.len,
            ) == 0
            {
                return Err(host_error("FlushInstructionCache"));
            }
        }
        Ok(())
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
    {
        let _ = (batch, dst, span);
        Err(ExecMemError::UnsupportedTarget(std::env::consts::OS.into()))
    }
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

/// Standalone entry, sealed by the same publication path as cached code.
pub struct ExecCodeBuffer {
    slab: ArenaSlab,
    code_len: usize,
}

// SAFETY: The owned entry is immutable once published. There is no public mutator.
unsafe impl Send for ExecCodeBuffer {}
// SAFETY: Sharing only permits inspection of the immutable mapping.
unsafe impl Sync for ExecCodeBuffer {}

impl ExecCodeBuffer {
    pub fn from_bytes(code: &[u8]) -> Result<Self, ExecMemError> {
        let parts = [code];
        let batch = Batch::new(&parts)?;
        let mut slab = ArenaSlab::new(batch.len)?;
        slab.append(slab.map_len, |dst, span| {
            // SAFETY: the entire new slab belongs to this single entry.
            unsafe { publish(&batch, dst, span) }
        })?;
        Ok(Self {
            slab,
            code_len: batch.len,
        })
    }

    #[inline]
    pub fn as_ptr(&self) -> *const u8 {
        self.slab.ptr.as_ptr()
    }

    #[inline]
    pub fn code_len(&self) -> usize {
        self.code_len
    }

    #[inline]
    pub fn mapped_len(&self) -> usize {
        self.slab.map_len
    }
}

/// Pinned code owned by a single JitCache. Apple Silicon supports a
/// thread-local write window. Other hosts seal each page exactly once.
/// Publish related entries in one batch to share even the last page.
#[derive(Default)]
pub struct ExecCodeArena {
    // One cache only, never global or shared between concurrent tests.
    #[cfg(test)]
    pub(super) reject_next_install: bool,
    slabs: List<ArenaSlab>,
    total_code_bytes: usize,
    total_mapped_bytes: usize,
}

// SAFETY: mappings are owned by the arena and pinned until it is dropped.
unsafe impl Send for ExecCodeArena {}
// SAFETY: publication requires exclusive access and never writes old entries.
unsafe impl Sync for ExecCodeArena {}

impl ExecCodeArena {
    pub fn new() -> Self {
        Self::default()
    }

    fn append(
        &mut self,
        len: usize,
        publish: impl FnOnce(NonNull<u8>, usize) -> Result<(), ExecMemError>,
    ) -> Result<NonNull<u8>, ExecMemError> {
        let alignment = if cfg!(all(target_arch = "aarch64", target_os = "macos")) {
            ARENA_CODE_ALIGN
        } else {
            page_size()?
        };
        let span = round_up(len, alignment)?;
        let entry = if let Some(slab) = self.slabs.last_mut().filter(|s| s.remaining() >= span) {
            slab.append(span, publish)?
        } else {
            let mut slab = ArenaSlab::new(span.max(DEFAULT_ARENA_SLAB_BYTES))?;
            let entry = slab.append(span, publish)?;
            self.total_mapped_bytes = self.total_mapped_bytes.saturating_add(slab.map_len);
            self.slabs.push(slab);
            entry
        };
        self.total_code_bytes = self.total_code_bytes.saturating_add(len);
        Ok(entry)
    }

    fn install(&mut self, batch: &Batch<'_>) -> Result<NonNull<u8>, ExecMemError> {
        #[cfg(test)]
        let reject = std::mem::take(&mut self.reject_next_install);
        self.append(batch.len, |dst, span| {
            // SAFETY: append reserves fresh storage for the whole verified batch.
            unsafe { publish(batch, dst, span) }?;
            // Simulate a late host error with the destination already sealed.
            #[cfg(test)]
            if reject {
                return Err(ExecMemError::HostPermissionDenied("test publication".into()));
            }
            Ok(())
        })
    }

    pub fn allocate(&mut self, code: &[u8]) -> Result<NonNull<u8>, ExecMemError> {
        self.install(&Batch::new(&[code])?)
    }

    /// Publish every entry or none. No staging buffer or second copy.
    pub fn allocate_batch(&mut self, chunks: &[&[u8]]) -> Result<List<NonNull<u8>>, ExecMemError> {
        if chunks.is_empty() {
            return Ok(List::new());
        }
        let batch = Batch::new(chunks)?;
        let mut entries = List::with_capacity(chunks.len());
        let base = self.install(&batch)?;
        for (offset, _) in batch.entries() {
            // SAFETY: each nonempty entry lies within the installed batch.
            entries.push(unsafe { base.add(offset) });
        }
        Ok(entries)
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

#[cfg(all(
    test,
    any(target_arch = "aarch64", target_arch = "x86_64"),
    any(
        target_os = "macos",
        target_os = "linux",
        target_os = "freebsd",
        target_os = "windows"
    )
))]
#[path = "../../tests/interpreter/jit_publication.rs"]
mod publication;
