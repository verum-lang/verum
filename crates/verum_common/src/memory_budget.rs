//! A memory ceiling the process enforces on ITSELF.
//!
//! # Why this exists
//!
//! On macOS `ulimit -v` does not work. It reports
//! `setrlimit failed: invalid argument`, leaves the limit `unlimited`,
//! and a process then allocates freely past the number that was asked
//! for — verified: 700 MB allocated under a "512 MB" limit. So the
//! usual outer guard is not available on the platform this compiler is
//! developed on, and a runaway allocation takes the whole machine with
//! it: 128 GB of RAM exhausted, swap full, the desktop unusable until
//! something is killed by hand. That has happened repeatedly.
//!
//! A process cannot rely on its environment to stop it, so it stops
//! itself. This allocator counts live bytes and aborts with a legible
//! message when the total crosses a ceiling — a crash with a reason
//! instead of a machine that has to be power-cycled.
//!
//! # What the ceiling is not
//!
//! It is not a fix for whatever allocates too much; it is the seatbelt.
//! The number it prints — the peak at the moment of death — is the
//! first fact any such investigation needs, and it is exactly what an
//! OOM-killed process fails to leave behind.
//!
//! # Use
//!
//! ```ignore
//! use verum_common::memory_budget::BudgetedAllocator;
//!
//! #[global_allocator]
//! static ALLOC: BudgetedAllocator = BudgetedAllocator::new();
//! ```
//!
//! The ceiling comes from `VERUM_MEMORY_CEILING_GB`, defaulting to
//! [`DEFAULT_CEILING_GB`]. `VERUM_MEMORY_CEILING_GB=0` disables the
//! check for a deliberate large run.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicIsize, AtomicUsize, Ordering};

/// Ceiling used when `VERUM_MEMORY_CEILING_GB` is unset.
///
/// Chosen against the measured peak of the heaviest thing this
/// toolchain does — the stdlib bake, which peaks around 8 GB — with
/// room for growth, and far below the point where a 128 GB machine
/// starts swapping to death.
pub const DEFAULT_CEILING_GB: usize = 24;

pub const BYTES_PER_GB: usize = 1024 * 1024 * 1024;
const BYTES_PER_MB: usize = 1024 * 1024;

/// Exit status when the ceiling stops the process.
///
/// Distinct from any status the compiler itself returns, so a wrapper
/// script can tell "ran out of room" from "rejected the program".
pub const EXIT_CODE_MEMORY_CEILING: i32 = 101;

/// Number of cache-line-isolated accounting shards.
///
/// Must be a power of two. 64 shards × 128-byte Apple Silicon / x86_64
/// cache-line padding = 8 KiB static BSS: zero allocation, zero TLS
/// initialization re-entrancy, and eliminates cross-core cache-line
/// ping-pong on multi-threaded compilation (previously ~70% of CPU in
/// 8-thread stdlib precompilation).
const SHARD_COUNT: usize = 64;
const SHARD_MASK: usize = SHARD_COUNT - 1;
const DEFAULT_SYNC_STRIDE: usize = 256 * 1024;
const MIN_SYNC_STRIDE: usize = 4 * 1024;

#[repr(align(128))]
struct BudgetShard {
    /// Net signed live bytes attributed to this shard (`alloc` adds, `dealloc`
    /// subtracts). Summing all shards yields the exact process live bytes, even
    /// when memory is allocated on one thread and freed on another.
    live_delta: AtomicIsize,
    /// Cumulative bytes allocated on this shard since its last peak/ceiling sync.
    alloc_since_sync: AtomicUsize,
}

impl BudgetShard {
    const fn new() -> Self {
        Self {
            live_delta: AtomicIsize::new(0),
            alloc_since_sync: AtomicUsize::new(0),
        }
    }
}

#[repr(align(128))]
struct AlignedAtomicUsize(AtomicUsize);

#[repr(align(128))]
struct AlignedAtomicBool(AtomicBool);

static SHARDS: [BudgetShard; SHARD_COUNT] = [const { BudgetShard::new() }; SHARD_COUNT];
static PEAK_BYTES: AlignedAtomicUsize = AlignedAtomicUsize(AtomicUsize::new(0));
static ABORTING: AlignedAtomicBool = AlignedAtomicBool(AtomicBool::new(false));

#[inline]
fn shard_index() -> usize {
    #[cfg(unix)]
    let raw = {
        // SAFETY: `pthread_self()` returns the calling thread's opaque handle
        // via a TLS register read without allocating or locking.
        unsafe { libc_pthread_self() as usize }
    };
    #[cfg(not(unix))]
    let raw = {
        let stack_marker = 0u8;
        (&stack_marker as *const u8 as usize) >> 19
    };
    let mixed = (raw ^ (raw >> 12)).wrapping_mul(0x9E37_79B9_7F4A_7C15_usize);
    (mixed >> (usize::BITS - 6)) & SHARD_MASK
}

#[inline]
fn sync_stride(ceiling: usize) -> usize {
    if ceiling == 0 || ceiling >= 64 * BYTES_PER_MB {
        DEFAULT_SYNC_STRIDE
    } else {
        (ceiling / 256).clamp(MIN_SYNC_STRIDE, DEFAULT_SYNC_STRIDE)
    }
}

/// Live bytes currently allocated through the budgeted allocator.
pub fn live_bytes() -> usize {
    let mut total: isize = 0;
    for shard in &SHARDS {
        total = total.wrapping_add(shard.live_delta.load(Ordering::Relaxed));
    }
    total.max(0) as usize
}

/// The high-water mark since process start.
pub fn peak_bytes() -> usize {
    let live = live_bytes();
    let prev = PEAK_BYTES.0.load(Ordering::Relaxed);
    if live > prev {
        PEAK_BYTES.0.fetch_max(live, Ordering::Relaxed).max(live)
    } else {
        prev
    }
}

/// Sentinel meaning "not read yet" — a real ceiling is never `usize::MAX`.
const CEILING_UNSET: usize = usize::MAX;
static CEILING: AlignedAtomicUsize = AlignedAtomicUsize(AtomicUsize::new(CEILING_UNSET));

/// The ceiling in bytes, read from the environment WITHOUT allocating.
///
/// This is called from inside `alloc`, and the obvious spelling
/// deadlocks: `std::env::var` returns a `String`, so it allocates, so
/// it re-enters the allocator, which calls this again, which blocks on
/// the `OnceLock` the outer call is still initialising. Measured — the
/// probe hung before printing its first line, three separate fixes to
/// unrelated suspicions later.
///
/// `getenv` hands back a borrowed C string and allocates nothing, and a
/// plain `AtomicUsize` cannot deadlock. A benign race where two threads
/// both parse and store the same value is fine.
fn ceiling_bytes() -> usize {
    let cached = CEILING.0.load(Ordering::Relaxed);
    if cached != CEILING_UNSET {
        return cached;
    }
    // Megabytes win when both are set: the finer unit is the more
    // specific request. It exists so the ceiling can be TESTED — the
    // smallest expressible GB ceiling is 1 GB, and a test that must
    // allocate a gigabyte to watch the seatbelt fasten is a test that
    // hangs on a loaded machine instead of failing.
    let value = match read_env_usize(c"VERUM_MEMORY_CEILING_MB") {
        Some(mb) => mb.saturating_mul(BYTES_PER_MB),
        None => read_env_usize(c"VERUM_MEMORY_CEILING_GB")
            .unwrap_or(DEFAULT_CEILING_GB)
            .saturating_mul(BYTES_PER_GB),
    };
    CEILING.0.store(value, Ordering::Relaxed);
    value
}

/// Reads a non-negative decimal environment variable without allocating.
///
/// Returns `None` when unset, empty, or not entirely digits — a
/// malformed ceiling should fall back to the default rather than
/// silently become zero, which would disable the guard.
fn read_env_usize(name: &std::ffi::CStr) -> Option<usize> {
    // SAFETY: `getenv` returns a pointer into the process environment,
    // valid until the environment is modified; it is read immediately
    // and never retained. Nothing here allocates. The value is walked
    // as bytes, so the canonical `*mut c_char` is viewed as `*const u8`.
    let raw = unsafe { libc_getenv(name.as_ptr()) }.cast_const().cast::<u8>();
    if raw.is_null() {
        return None;
    }
    let mut value: usize = 0;
    let mut seen_digit = false;
    let mut at = 0isize;
    loop {
        // SAFETY: walking a NUL-terminated C string returned by getenv.
        let byte = unsafe { *raw.offset(at) };
        if byte == 0 {
            break;
        }
        if !byte.is_ascii_digit() {
            return None;
        }
        value = value
            .checked_mul(10)?
            .checked_add((byte - b'0') as usize)?;
        seen_digit = true;
        at += 1;
    }
    seen_digit.then_some(value)
}

/// Writes the ceiling message and ends the process WITHOUT allocating.
///
/// This runs from inside `alloc`, and everything convenient is
/// forbidden there:
///
/// * `eprintln!` allocates (formatting machinery, the stderr lock's
///   line buffer) — so calling it re-enters the allocator that is
///   already mid-call. Measured: the test for this guard hung past 60
///   seconds, twice, until the formatting came out.
/// * `std::process::exit` runs `atexit` handlers, which flush buffers
///   and allocate, with the same result.
/// * `std::process::abort` on macOS hands the corpse to ReportCrash,
///   which writes a crash report under the memory pressure that just
///   triggered this — and leaves `.ips` files behind.
///
/// Format into a stack buffer with integer arithmetic. Even when
/// stderr is unavailable, leave via `_exit` without running handlers.
fn report_and_exit(live: usize, ceiling: usize) -> ! {
    // Megabytes, in integers — no float formatting machinery, no
    // allocation. MB rather than fractional GB because the first
    // version printed a 64 MB ceiling as "0.6 GB": two decimals of a
    // gigabyte cannot say small numbers, and the number this prints is
    // the one somebody will act on.
    let mb = |b: usize| b / BYTES_PER_MB;

    let mut buf = [0u8; 512];
    let mut at = 0usize;
    let put = |bytes: &[u8], buf: &mut [u8; 512], at: &mut usize| {
        let room = buf.len().saturating_sub(*at);
        let n = bytes.len().min(room);
        buf[*at..*at + n].copy_from_slice(&bytes[..n]);
        *at += n;
    };
    let put_num = |mut v: usize, buf: &mut [u8; 512], at: &mut usize| {
        let mut digits = [0u8; 20];
        let mut n = 0;
        loop {
            digits[n] = b'0' + (v % 10) as u8;
            v /= 10;
            n += 1;
            if v == 0 {
                break;
            }
        }
        while n > 0 {
            n -= 1;
            if *at < buf.len() {
                buf[*at] = digits[n];
                *at += 1;
            }
        }
    };

    put(b"\nverum: MEMORY CEILING REACHED - stopping instead of exhausting the machine.\n  live    ", &mut buf, &mut at);
    put_num(mb(live), &mut buf, &mut at);
    put(b" MB\n  ceiling ", &mut buf, &mut at);
    put_num(mb(ceiling), &mut buf, &mut at);
    put(
        b" MB  (VERUM_MEMORY_CEILING_GB, or _MB for a finer one; 0 disables)\n\
          \nThis is a seatbelt, not a diagnosis: something allocated far more than\n\
          this toolchain's heaviest measured step (the stdlib bake, ~8 GB peak).\n",
        &mut buf,
        &mut at,
    );

    let mut remaining = &buf[..at];
    while !remaining.is_empty() {
        let written = write_stderr(remaining);
        if written == 0 || written > remaining.len() {
            break;
        }
        remaining = &remaining[written..];
    }
    // SAFETY: _exit never returns and skips atexit handlers and stdio flushing.
    unsafe { libc_exit(EXIT_CODE_MEMORY_CEILING) }
}

// This is the Rust host allocator, including host proc-macro DLLs. These
// bindings depend on the host OS regardless of the Verum compilation target.
#[cfg(not(windows))]
fn write_stderr(bytes: &[u8]) -> usize {
    // SAFETY: the slice is readable for the duration of the synchronous write.
    let written = unsafe { libc_write(2, bytes.as_ptr().cast(), bytes.len()) };
    written.max(0) as usize
}

#[cfg(windows)]
fn write_stderr(bytes: &[u8]) -> usize {
    use std::os::windows::io::RawHandle;

    const STD_ERROR_HANDLE: u32 = -12_i32 as u32;
    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GetStdHandle(which: u32) -> RawHandle;
        fn WriteFile(
            handle: RawHandle,
            buffer: *const std::ffi::c_void,
            count: u32,
            written: *mut u32,
            overlapped: *mut std::ffi::c_void,
        ) -> i32;
    }

    // SAFETY: GetStdHandle returns a borrowed standard handle. A host
    // without a console may have a redirected handle or no stderr at all.
    let handle = unsafe { GetStdHandle(STD_ERROR_HANDLE) };
    if handle.is_null() || handle as isize == -1 {
        return 0;
    }
    let mut written = 0;
    // SAFETY: synchronous write with a live buffer (at most 512 bytes)
    // and writable DWORD count. No CRT descriptor or stderr lock is needed.
    let ok = unsafe {
        WriteFile(
            handle,
            bytes.as_ptr().cast(),
            bytes.len() as u32,
            &mut written,
            std::ptr::null_mut(),
        )
    };
    if ok == 0 { 0 } else { written as usize }
}

unsafe extern "C" {
    #[cfg(not(windows))]
    #[link_name = "write"]
    fn libc_write(fd: i32, buf: *const std::ffi::c_void, count: usize) -> isize;
    #[link_name = "_exit"]
    fn libc_exit(code: i32) -> !;
    #[link_name = "getenv"]
    fn libc_getenv(name: *const std::ffi::c_char) -> *mut std::ffi::c_char;
    #[cfg(unix)]
    #[link_name = "pthread_self"]
    fn libc_pthread_self() -> *mut std::ffi::c_void;
}

/// A `System` allocator that counts, and refuses to help the process
/// exhaust the machine.
pub struct BudgetedAllocator;

impl Default for BudgetedAllocator {
    fn default() -> Self {
        Self::new()
    }
}

impl BudgetedAllocator {
    pub const fn new() -> Self {
        BudgetedAllocator
    }

    #[inline]
    fn account(&self, added: usize) {
        let shard = &SHARDS[shard_index()];
        shard.live_delta.fetch_add(added as isize, Ordering::Relaxed);
        let since = shard
            .alloc_since_sync
            .fetch_add(added, Ordering::Relaxed)
            .saturating_add(added);
        let ceiling = ceiling_bytes();
        if since >= sync_stride(ceiling) {
            self.sync_peak_and_ceiling(shard, ceiling);
        }
    }

    #[inline]
    fn release(&self, removed: usize) {
        let shard = &SHARDS[shard_index()];
        shard.live_delta.fetch_sub(removed as isize, Ordering::Relaxed);
    }

    #[cold]
    #[inline(never)]
    fn sync_peak_and_ceiling(&self, shard: &BudgetShard, ceiling: usize) {
        shard.alloc_since_sync.store(0, Ordering::Relaxed);
        let live = live_bytes();
        if live > PEAK_BYTES.0.load(Ordering::Relaxed) {
            PEAK_BYTES.0.fetch_max(live, Ordering::Relaxed);
        }
        if ceiling == 0 || live <= ceiling {
            return;
        }
        // One thread reports; the rest would only interleave their
        // messages into the same stderr while the machine is already in
        // trouble.
        if ABORTING.0.swap(true, Ordering::SeqCst) {
            return;
        }
        report_and_exit(live, ceiling);
    }
}

// SAFETY: every method forwards to `System`, which satisfies the
// `GlobalAlloc` contract; the added work is accounting on atomics and
// never touches the returned pointers.
unsafe impl GlobalAlloc for BudgetedAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc(layout) };
        if !ptr.is_null() {
            self.account(layout.size());
        }
        ptr
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        self.release(layout.size());
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        let ptr = unsafe { System.alloc_zeroed(layout) };
        if !ptr.is_null() {
            self.account(layout.size());
        }
        ptr
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let new_ptr = unsafe { System.realloc(ptr, layout, new_size) };
        if !new_ptr.is_null() {
            if new_size >= layout.size() {
                self.account(new_size - layout.size());
            } else {
                self.release(layout.size() - new_size);
            }
        }
        new_ptr
    }
}
