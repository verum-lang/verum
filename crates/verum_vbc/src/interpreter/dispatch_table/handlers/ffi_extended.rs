//! FFI extended opcode handler and system call helpers for VBC interpreter dispatch.
//! Note: Many variables are only used under specific `#[cfg]` feature/platform gates.
#![allow(unreachable_code, unused_variables)]

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::bytecode_io::*;
use super::envelope::dispatch_enveloped;
#[allow(unused_imports)]
use crate::instruction::{SystemSubOpcode, Reg};
#[allow(unused_imports)]
use crate::module::FfiSymbolId;
#[allow(unused_imports)]
use crate::types::StringId;
// Used only inside the `ffi`-gated arms below, like the imports above.
#[allow(unused_imports)]
use crate::types::TypeId;
use crate::value::Value;

/// Managed records contain VM value slots. An unsafe native pointer already
/// addresses C storage and never authorizes reading a Verum allocation header.
#[cfg(feature = "ffi")]
fn record_arguments(
    state: &InterpreterState,
    symbol: FfiSymbolId,
    args: &mut [Value],
) -> InterpreterResult<verum_common::Map<usize, crate::ffi::runtime::RecordArgument>> {
    use super::cbgr_helpers::{is_cbgr_ref, is_cbgr_ref_mutable, read_live_reference};
    use crate::{ffi::runtime::RecordArgument, module::CType, value::Capabilities};

    let mut records = verum_common::Map::new();
    let Some(symbol) = state.module.get_ffi_symbol(symbol) else { return Ok(records) };
    for (index, (arg, ty)) in args.iter_mut().zip(&symbol.signature.param_types).enumerate() {
        if *ty != CType::StructPtr { continue; }
        let projection = state.heap.projection_capabilities(*arg)?;
        let shared = (is_cbgr_ref(arg) && !is_cbgr_ref_mutable(*arg))
            || projection.is_some_and(|caps| !caps.has(Capabilities::WRITE));
        if shared || projection.is_some() {
            *arg = read_live_reference(state, *arg)?;
        }
        if !arg.is_regular_ptr() { continue; }
        let address = arg.as_ptr::<u8>();
        if state.heap.contains(address.cast()) {
            if shared { records.insert(index, RecordArgument::Shared); }
        } else if super::cbgr::bridge_extent_room(state, address as usize).is_some() {
            return Err(InterpreterError::InvalidOperand {
                message: "FFI record has no declared C layout for this bridge allocation".into(),
            });
        } else {
            records.insert(index, RecordArgument::Native);
        }
    }
    Ok(records)
}

/// Convert a returned C record in declaration order. The native buffer is
/// reclaimed before allocating on the VM heap so a failed allocation releases it.
#[cfg(feature = "ffi")]
fn unpack_native_return(
    state: &mut InterpreterState,
    module: &crate::module::VbcModule,
    symbol: FfiSymbolId,
    value: Value,
) -> InterpreterResult<Value> {
    let Some(symbol) = module.get_ffi_symbol(symbol) else { return Ok(value) };
    if symbol.signature.return_type != crate::module::CType::StructValue || value.is_nil() {
        return Ok(value);
    }
    let layout = symbol.signature.return_layout_idx
        .and_then(|idx| module.ffi_layouts.get(idx as usize))
        .ok_or_else(|| InterpreterError::FfiRuntimeError("missing native return layout".into()))?;
    if !value.is_regular_ptr() {
        return Err(InterpreterError::FfiRuntimeError(
            "missing native return buffer".into(),
        ));
    }
    let ptr = std::ptr::NonNull::new(value.as_ptr::<u8>())
        .ok_or_else(|| InterpreterError::FfiRuntimeError("missing native return buffer".into()))?;
    // SAFETY: the FFI call transferred a NativeRecord allocated for this exact return layout.
    let buffer = unsafe { crate::ffi::runtime::NativeRecord::take(ptr, layout.size, layout.align) }
        .map_err(|e| InterpreterError::FfiRuntimeError(e.to_string()))?;
    unpack_native_fields(state, &module.ffi_layouts, layout, &buffer[..layout.size as usize], 0)
}

#[cfg(feature = "ffi")]
fn unpack_native_fields(
    state: &mut InterpreterState,
    layouts: &[crate::module::FfiStructLayout],
    layout: &crate::module::FfiStructLayout,
    bytes: &[u8],
    depth: u32,
) -> InterpreterResult<Value> {
    use crate::module::CType;
    if depth >= crate::ffi::runtime::MAX_FFI_STRUCT_NESTING {
        return Err(InterpreterError::FfiRuntimeError("recursive native return layout".into()));
    }
    let ty = layout.verum_type.unwrap_or(TypeId::UNIT);
    let obj = state.heap.alloc(ty, layout.fields.len() * std::mem::size_of::<Value>())?;
    state.record_allocation();
    for (slot, field) in layout.fields.iter().enumerate() {
        let start = field.offset as usize;
        let raw = bytes.get(start..).and_then(|tail| tail.get(..field.size as usize))
            .ok_or_else(|| InterpreterError::FfiRuntimeError("native field exceeds return layout".into()))?;
        let value = if field.c_type == CType::StructValue {
            let nested = field.nested_layout.and_then(|idx| layouts.get(idx as usize))
                .filter(|nested| nested.size as usize == raw.len())
                .ok_or_else(|| InterpreterError::FfiRuntimeError("invalid nested native return layout".into()))?;
            unpack_native_fields(state, layouts, nested, raw, depth + 1)?
        } else {
            crate::ffi::read_native_scalar(field.c_type, raw)
                .ok_or_else(|| InterpreterError::FfiRuntimeError("invalid native return field width".into()))?
        };
        // SAFETY: the allocation has one Value slot per declared field; slot is its index.
        unsafe {
            let slots = (obj.as_ptr() as *mut u8).add(crate::interpreter::OBJECT_HEADER_SIZE).cast::<Value>();
            slots.add(slot).write(value);
        }
    }
    Ok(Value::from_ptr(obj.as_ptr() as *mut u8))
}

#[cfg(all(test, feature = "ffi"))]
#[test]
fn native_return_fields_use_declaration_slots_and_nested_offsets() {
    use crate::module::{CType, FfiStructField, FfiStructLayout, VbcModule};
    let field = |name, c_type, offset, size, nested_layout| FfiStructField {
        name: StringId(name), c_type, offset, size, align: 1, nested_layout,
    };
    let mut inner = FfiStructLayout::new(StringId(3), 3, 1);
    inner.fields = vec![field(27, CType::Bool, 0, 1, None), field(91, CType::I16, 1, 2, None)];
    let mut outer = FfiStructLayout::new(StringId(7), 4, 1);
    outer.fields = vec![field(86, CType::U8, 0, 1, None), field(61, CType::StructValue, 1, 3, Some(0))];
    let mut state = InterpreterState::new(std::sync::Arc::new(VbcModule::default()));
    let [lo, hi] = (-83i16).to_ne_bytes();
    let layouts = [inner, outer];
    let record = unpack_native_fields(&mut state, &layouts, &layouts[1], &[9, 1, lo, hi], 0).unwrap();
    fn slots(value: Value) -> [Value; 2] {
        // SAFETY: each record created above has two initialized VM field slots.
        unsafe { value.as_ptr::<u8>().add(crate::interpreter::OBJECT_HEADER_SIZE).cast::<[Value; 2]>().read() }
    }
    let [count, nested] = slots(record);
    assert_eq!(count.try_as_i64(), Some(9));
    let [valid, offset] = slots(nested);
    assert_eq!(valid, Value::from_bool(true));
    assert_eq!(offset.try_as_i64(), Some(-83));
    assert!(unpack_native_fields(&mut state, &layouts, &layouts[1], &[0; 3], 0).is_err());
}

/// FFI symbol → permission scope mapping for the script-mode
/// permission router. The interpreter's `RequiresPermission` flag
/// only tags raw `syscall0..6`; on macOS / Windows scripts use FFI
/// shims (`_exit`, `open`, `connect`, ...) instead, and they need
/// gating too. This table is the closed-set of FFI primitives the
/// runtime enforces against — every name listed here is a known
/// resource boundary.
///
/// Returning `None` lets the FFI call through unconditionally
/// (math, allocation, formatting, etc.). Returning `Some(scope)`
/// triggers a `state.check_permission(scope, 0)` call before the
/// FFI runtime is invoked. `target_id = 0` is the
/// kind-only-coarse-mode placeholder; fine-grained per-target
/// hashing is the SCRIPT-5c follow-on.
fn ffi_symbol_permission_scope(
    name: &str,
) -> Option<crate::interpreter::permission::PermissionScope> {
    use crate::interpreter::permission::PermissionScope;
    match name {
        // Process termination + control. Treated as Process
        // because exit-on-deny is the user-visible failure shape
        // and `permissions = ["run"]` reads naturally as "may
        // change process state".
        "_exit" | "exit" | "_Exit" | "exit_group" | "ExitProcess" | "abort" | "_abort"
        | "raise" | "kill" | "killpg" | "fork" | "vfork" | "execve" | "execv" | "execvp"
        | "execvpe" | "posix_spawn" | "posix_spawnp" | "CreateProcessA" | "CreateProcessW"
        | "TerminateProcess" => Some(PermissionScope::Process),

        // Filesystem read-only metadata queries.
        "stat" | "stat64" | "lstat" | "lstat64" | "fstat" | "fstat64"
        | "fstatat" | "access" | "faccessat" | "readlink" | "readlinkat"
        | "GetFileInformationByHandle" | "GetFileInformationByHandleEx"
        | "GetCurrentDirectoryW" | "GetFinalPathNameByHandleW"
        | "FindFirstFileW" | "FindNextFileW" | "FindClose" => Some(PermissionScope::FsRead),

        // Filesystem mutating operations.
        "creat" | "unlink" | "unlinkat" | "remove" | "rename" | "renameat" | "mkdir"
        | "mkdirat" | "rmdir" | "chmod" | "fchmod" | "fchmodat" | "chown"
        | "fchown" | "fchownat" | "link" | "linkat" | "symlink" | "symlinkat"
        | "truncate" | "ftruncate" | "truncate64" | "ftruncate64"
        | "DeleteFileA" | "DeleteFileW" | "MoveFileA" | "MoveFileW" | "MoveFileExW"
        | "CreateHardLinkW" | "CreateDirectoryA" | "CreateDirectoryW"
        | "RemoveDirectoryA" | "RemoveDirectoryW" | "SetCurrentDirectoryW" => {
            Some(PermissionScope::FsWrite)
        }

        // General filesystem open/descriptor I/O (mode determined at runtime).
        "open" | "openat" | "fopen" | "fopen64" | "freopen" | "read" | "pread"
        | "pread64" | "readv" | "preadv" | "write" | "pwrite" | "pwrite64" | "writev"
        | "pwritev" | "CreateFileA" | "CreateFileW" | "ReadFile" | "WriteFile"
        | "DeviceIoControl" => Some(PermissionScope::FileSystem),

        // Network — sockets, DNS, send/recv.
        "socket" | "bind" | "listen" | "accept" | "accept4" | "connect" | "shutdown" | "send"
        | "sendto" | "sendmsg" | "sendfile" | "recv" | "recvfrom" | "recvmsg" | "getaddrinfo"
        | "getnameinfo" | "gethostbyname" | "gethostbyaddr" | "getsockopt" | "setsockopt"
        | "getsockname" | "getpeername" | "WSAStartup" | "WSACleanup" | "WSASocketA"
        | "WSASocketW" | "WSAConnect" | "WSASend" | "WSARecv" => Some(PermissionScope::Network),

        // Memory primitives that bypass CBGR (raw mmap / brk / VirtualAlloc).
        "mmap" | "mmap64" | "munmap" | "mprotect" | "madvise" | "mlock" | "munlock" | "brk"
        | "sbrk" | "VirtualAlloc" | "VirtualFree" | "VirtualProtect" | "vm_allocate"
        | "vm_deallocate" | "mach_vm_allocate" | "mach_vm_deallocate" => {
            Some(PermissionScope::Memory)
        }

        // Cryptographic primitives that touch kernel RNG.
        "getentropy" | "getrandom" | "arc4random" | "arc4random_buf" | "RAND_bytes"
        | "BCryptGenRandom" | "RtlGenRandom" => Some(PermissionScope::Cryptography),

        // Privileged time mutation. Observational time
        // (`gettimeofday`, `clock_gettime`) is intentionally NOT
        // gated — reading the clock is not a security boundary;
        // setting it is.
        "settimeofday" | "clock_settime" | "stime" | "adjtime" | "SetSystemTime"
        | "SetLocalTime" => Some(PermissionScope::Time),

        // Environment variable reads and mutations.
        "getenv" | "secure_getenv" | "GetEnvironmentVariableA" | "GetEnvironmentVariableW" => {
            Some(PermissionScope::EnvRead)
        }
        "setenv"
        | "unsetenv"
        | "putenv"
        | "clearenv"
        | "SetEnvironmentVariableA"
        | "SetEnvironmentVariableW" => Some(PermissionScope::EnvWrite),

        _ => None,
    }
}

/// Foreign identity comes from the selected symbol descriptor, including an
/// explicit link-name alias. A source function's spelling never selects this
/// boundary. No callback, handle writeback, or host thread may run beforehand.
fn check_thread_ffi_capability(state: &InterpreterState, symbol_idx: u32) -> InterpreterResult<()> {
    let symbol = state
        .module
        .get_ffi_symbol(FfiSymbolId(symbol_idx))
        .ok_or_else(|| {
            InterpreterError::FfiRuntimeError(format!("unknown foreign symbol {symbol_idx}"))
        })?;
    let operation = state.module.strings.get(symbol.name).ok_or_else(|| {
        InterpreterError::FfiRuntimeError(format!("foreign symbol {symbol_idx} has no name"))
    })?;
    if matches!(operation, "pthread_create" | "pthread_join" | "pthread_detach") {
        return Err(InterpreterError::UnsupportedRuntimeOperation {
            operation: operation.into(),
            reason: "native threads require isolated concurrent VM execution".into(),
        });
    }
    Ok(())
}

/// Inline guard: consult the permission router for this FFI call,
/// raising `Panic` on Deny so the surrounding catch frame can
/// pattern-match the failure. No-op for symbols not in the
/// known-boundary table — those flow through unconditionally,
/// preserving zero-cost dispatch for math / allocation / format
/// FFIs that aren't security-relevant.
///
/// Stdio is flushed before the panic so the user sees any prior
/// `print(...)` output even when the script terminates abruptly.
fn check_ffi_permission(state: &mut InterpreterState, symbol_idx: u32) -> InterpreterResult<()> {
    // Resolve symbol name into an owned String so the immutable
    // borrow on `state.module` ends before the mutable
    // `check_permission` call below. Hot-path cost: one heap
    // allocation per gated FFI call (rare; bypassed entirely for
    // unmapped symbols via the `None` short-circuit).
    let name: Option<String> = state
        .module
        .get_ffi_symbol(FfiSymbolId(symbol_idx))
        .and_then(|sym| state.module.strings.get(sym.name))
        .map(|s| s.to_string());
    let Some(name) = name else { return Ok(()) };
    let Some(scope) = ffi_symbol_permission_scope(name.as_str()) else {
        return Ok(());
    };
    use crate::interpreter::permission::PermissionDecision;
    // target_id = 0 is the coarse placeholder. Fine-grained per-target
    // hashing (path bytes, host:port, etc.) is the SCRIPT-5c follow-on.
    if state.check_permission(scope, 0) == PermissionDecision::Deny {
        use std::io::Write;
        let _ = std::io::stdout().flush();
        let _ = std::io::stderr().flush();
        return Err(InterpreterError::Panic {
            message: format!(
                "permission denied: FFI call to `{}` requires {:?} grant",
                name, scope
            ),
        });
    }
    Ok(())
}

/// Maximum allowed allocation/copy size for FFI memory operations.
///
/// This cap prevents denial-of-service and memory-safety issues when untrusted
/// register values are passed as sizes to raw memory operations
/// (`CMemcpy`, `CMemset`, `CMemmove`, `CMemcmp`).  Same 1 GiB
/// ceiling as every other heap path in the toolchain — single source
/// of truth is `verum_common::layout::MAX_ALLOCATION_SIZE`.
pub(super) const MAX_FFI_ALLOCATION_SIZE: usize = verum_common::layout::MAX_ALLOCATION_SIZE;

// Extended opcode handlers

/// FfiExtended (0xBC) - FFI and memory operations.
///
/// Handles FFI calling conventions, memory operations, and byte array allocation.
pub(in super::super) fn handle_ffi_extended(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    dispatch_enveloped(state, ffi_extended_body)
}

/// `FfiExtended` sub-op arms. Invoked through
/// [`dispatch_enveloped`](super::envelope::dispatch_enveloped), which owns the
/// sub-op byte, the operand-length envelope and the pc reposition — an arm may
/// read any number of operands, and may `return` early, without desynchronising
/// the instruction stream.
fn ffi_extended_body(
    state: &mut InterpreterState,
    sub_op_byte: u8,
) -> InterpreterResult<DispatchResult> {
    let sub_op = SystemSubOpcode::from_byte(sub_op_byte);

    match sub_op {
        // ================================================================
        // Memory Operations
        // ================================================================
        Some(SystemSubOpcode::CMemcpy) => {
            // Format: dst_ptr:reg, src_ptr:reg, size:reg
            //
            // MEM-BULK-ADDR-DUAL-1: raw buffer addresses legitimately
            // arrive EITHER pointer-tagged OR int-tagged (see
            // `value_as_addr`).  The previous bare `as_ptr()` decoded an
            // int-tagged address (cbgr_allocate bridge, `as *mut T`
            // casts) as NULL, so the null-guard silently skipped the
            // copy — every `core.intrinsics.memory.memcpy` over a
            // bridge buffer was a no-op at Tier-0 while AOT copied.
            let dst_reg = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let dst_ptr = value_as_addr(super::cbgr_helpers::resolve_arg_value(state, state.get_reg(dst_reg))?) as *mut u8;
            let src_ptr = value_as_addr(super::cbgr_helpers::resolve_arg_value(state, state.get_reg(src_reg))?) as *const u8;
            let size_raw = state.get_reg(size_reg).as_i64();

            // SECURITY: `size` is attacker-controlled. Reject negative values and
            // cap at MAX_FFI_ALLOCATION_SIZE to prevent oversized copies that
            // would read/write arbitrary memory or cause denial-of-service.
            if size_raw < 0 || (size_raw as u64) > MAX_FFI_ALLOCATION_SIZE as u64 {
                return Err(InterpreterError::InvalidOperand {
                    message: format!(
                        "CMemcpy: size {} exceeds maximum {} or is negative",
                        size_raw, MAX_FFI_ALLOCATION_SIZE
                    ),
                });
            }
            let size = size_raw as usize;

            if !dst_ptr.is_null() && !src_ptr.is_null() && size > 0 {
                // SAFETY: size is bounded to <= MAX_FFI_ALLOCATION_SIZE and both
                // pointers have been null-checked. Caller is responsible for
                // ensuring regions are valid and non-overlapping per FFI contract.
                unsafe {
                    std::ptr::copy_nonoverlapping(src_ptr, dst_ptr, size);
                }
            }
            Ok(DispatchResult::Continue)
        }

        Some(SystemSubOpcode::CMemset) => {
            // Format: dst_ptr:reg, value:reg, size:reg
            let dst_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;
            let size_reg = read_reg(state)?;
            // MEM-BULK-ADDR-DUAL-1: dual int-or-pointer extraction (see
            // CMemcpy above) — bare `as_ptr()` no-op'd int-tagged buffers.
            let dst_ptr = value_as_addr(super::cbgr_helpers::resolve_arg_value(state, state.get_reg(dst_reg))?) as *mut u8;
            let value = state.get_reg(value_reg).as_i64() as u8;
            let size_raw = state.get_reg(size_reg).as_i64();

            // SECURITY: `size` is attacker-controlled. Reject negative values and
            // cap at MAX_FFI_ALLOCATION_SIZE to prevent writing to arbitrary
            // memory regions beyond the legitimate allocation.
            if size_raw < 0 || (size_raw as u64) > MAX_FFI_ALLOCATION_SIZE as u64 {
                return Err(InterpreterError::InvalidOperand {
                    message: format!(
                        "CMemset: size {} exceeds maximum {} or is negative",
                        size_raw, MAX_FFI_ALLOCATION_SIZE
                    ),
                });
            }
            let size = size_raw as usize;

            if !dst_ptr.is_null() && size > 0 {
                // SAFETY: size is bounded to <= MAX_FFI_ALLOCATION_SIZE and
                // dst_ptr has been null-checked. Caller is responsible for the
                // destination region being valid for size bytes.
                unsafe {
                    std::ptr::write_bytes(dst_ptr, value, size);
                }
            }
            Ok(DispatchResult::Continue)
        }

        Some(SystemSubOpcode::CMemmove) => {
            // Format: dst_ptr:reg, src_ptr:reg, size:reg
            let dst_reg = read_reg(state)?;
            let src_reg = read_reg(state)?;
            let size_reg = read_reg(state)?;
            // MEM-BULK-ADDR-DUAL-1: dual int-or-pointer extraction (see
            // CMemcpy above).
            let dst_ptr = value_as_addr(super::cbgr_helpers::resolve_arg_value(state, state.get_reg(dst_reg))?) as *mut u8;
            let src_ptr = value_as_addr(super::cbgr_helpers::resolve_arg_value(state, state.get_reg(src_reg))?) as *const u8;
            let size_raw = state.get_reg(size_reg).as_i64();

            // SECURITY: `size` is attacker-controlled. Reject negative values
            // and cap at MAX_FFI_ALLOCATION_SIZE to prevent oversized copies.
            if size_raw < 0 || (size_raw as u64) > MAX_FFI_ALLOCATION_SIZE as u64 {
                return Err(InterpreterError::InvalidOperand {
                    message: format!(
                        "CMemmove: size {} exceeds maximum {} or is negative",
                        size_raw, MAX_FFI_ALLOCATION_SIZE
                    ),
                });
            }
            let size = size_raw as usize;

            if !dst_ptr.is_null() && !src_ptr.is_null() && size > 0 {
                // SAFETY: size is bounded to <= MAX_FFI_ALLOCATION_SIZE and both
                // pointers have been null-checked. `std::ptr::copy` handles
                // overlapping regions correctly.
                unsafe {
                    std::ptr::copy(src_ptr, dst_ptr, size);
                }
            }
            Ok(DispatchResult::Continue)
        }

        Some(SystemSubOpcode::CMemcmp) => {
            // Format: dst:reg, ptr1:reg, ptr2:reg, size:reg
            let dst = read_reg(state)?;
            let ptr1_reg = read_reg(state)?;
            let ptr2_reg = read_reg(state)?;
            let size_reg = read_reg(state)?;
            // MEM-BULK-ADDR-DUAL-1: dual int-or-pointer extraction (see
            // CMemcpy above) — bare `as_ptr()` compared garbage for
            // int-tagged buffers (two equal bridge buffers ranked -1).
            let ptr1 = value_as_addr(super::cbgr_helpers::resolve_arg_value(state, state.get_reg(ptr1_reg))?) as *const u8;
            let ptr2 = value_as_addr(super::cbgr_helpers::resolve_arg_value(state, state.get_reg(ptr2_reg))?) as *const u8;
            let size_raw = state.get_reg(size_reg).as_i64();

            // SECURITY: `size` is attacker-controlled. Reject negative values
            // and cap at MAX_FFI_ALLOCATION_SIZE to avoid constructing slices
            // from arbitrary memory (which would be a buffer over-read).
            if size_raw < 0 || (size_raw as u64) > MAX_FFI_ALLOCATION_SIZE as u64 {
                return Err(InterpreterError::InvalidOperand {
                    message: format!(
                        "CMemcmp: size {} exceeds maximum {} or is negative",
                        size_raw, MAX_FFI_ALLOCATION_SIZE
                    ),
                });
            }
            let size = size_raw as usize;

            let result = if ptr1.is_null() || ptr2.is_null() || size == 0 {
                0i64
            } else {
                // SAFETY: size is bounded to <= MAX_FFI_ALLOCATION_SIZE and both
                // pointers have been null-checked above. Caller is responsible
                // for both regions being valid reads for `size` bytes per the
                // FFI contract of `memcmp`.
                let slice1 = unsafe { std::slice::from_raw_parts(ptr1, size) };
                let slice2 = unsafe { std::slice::from_raw_parts(ptr2, size) };
                match slice1.cmp(slice2) {
                    std::cmp::Ordering::Less => -1i64,
                    std::cmp::Ordering::Equal => 0i64,
                    std::cmp::Ordering::Greater => 1i64,
                }
            };
            state.set_reg(dst, Value::from_i64(result));
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Synchronization Primitives (0xB0-0xBF)
        // ================================================================
        // Every `atomic_fetch_*` / `atomic_exchange` intrinsic lands
        // here. The implementation lives with the other atomic handlers
        // in `system.rs` so the load / store / CAS / RMW semantics stay
        // in one file.

        // ================================================================
        // Byte Array Allocation
        // ================================================================
        // ================================================================
        // Byte Array Element Address
        // ================================================================
        // ================================================================
        // Byte Array Load
        // ================================================================
        // ================================================================
        // Byte Array Store
        // ================================================================
        // ================================================================
        // Typed Array Element Address
        // ================================================================
        // ================================================================
        // New Typed Array
        // ================================================================
        // ================================================================
        // Typed Array Store (UNBOXING) — TYPED-ARRAY-REPR-1 (#27)
        // ================================================================
        // ================================================================
        // Typed Array Load — T0356
        // ================================================================
        // ================================================================
        // Static-Mut Backing Cell Address — Task #26 [E2] enabler.
        // ================================================================
        //
        // Returns the stable byte address of the process-wide cell
        // backing a `static mut X: T = init;` declaration.
        //
        // Format: dst:reg, slot_lo:u8, slot_hi:u8
        // Returns: dst = Value::from_ptr(&self.static_mut_cells[slot])
        //
        // Sibling of `StructFieldAddr` (just above) — same architectural
        // pattern: the cast `&STATIC_MUT as *T` lowers to this opcode,
        // not the generic CBGR-Ref pass-through that produces a
        // register-encoded bit-pattern.  Closes the
        // `cap_audit_ring::enable()` SIGSEGV class where every Tier-0
        // atomic op on a static mut dereferenced 0xfffffffdfffffffd
        // because the bit-pattern decode in `handle_atomic_store` had
        // no valid address to extract.
        // ================================================================
        // Struct Field Address (#37 — atomic-stdlib runtime enabler)
        // ================================================================
        Some(op @ (SystemSubOpcode::StructFieldAddr | SystemSubOpcode::StructFieldLoad
            | SystemSubOpcode::StructFieldStore)) => {
            use crate::encoding::{FieldAddressStorage, ForeignScalarField};
            let ([dst, obj_reg], field_offset, storage, scalar) = if op == SystemSubOpcode::StructFieldAddr {
                let (regs, slot, storage) = read_operand(state, crate::encoding::decode_field_address)?;
                (regs, slot, storage, None)
            } else {
                let (regs, field) = read_operand(state, ForeignScalarField::decode)?;
                (regs, field.slot, FieldAddressStorage::Foreign(field.offset), Some(field))
            };

            // Resolve the receiver the SAME WAY `handle_get_field` does.
            //
            // A `&T` parameter arrives as a CBGR register reference, not
            // as a bare pointer: measured, both sites are handed the
            // identical value (`0x7ffb800022000002` — TAG_UNIT header
            // with a non-zero payload) and only the field-READ path
            // decoded it, because it runs `resolve_arg_value` first
            // while this one went straight to `is_ptr() / is_int()`.
            // The consequence was silent and expensive: `&p.b` through a
            // reference refused, which is exactly the shape of
            // `core/sync/rwlock.vr`'s `deref_mut`, so every write made
            // through an RwLock guard was lost.
            //
            // Reusing that resolver rather than re-testing here is the
            // point: the receiver-decoding rule belongs in ONE place, and
            // `handlers/cbgr.rs` already had to mirror it by hand
            // ("Mirror the GetF auto-deref chain") — a third private copy
            // would guarantee the next divergence.
            let receiver = state.get_reg(obj_reg);
            let obj_val = if scalar.is_some() {
                let place = super::cbgr_helpers::resolve_receiver_place(state, receiver)?;
                if op == SystemSubOpcode::StructFieldStore { place.require_write()?; }
                place.value
            } else {
                super::cbgr_helpers::resolve_receiver(state, receiver)?
            };
            // The struct receiver lives in the register either as an
            // Object/Pointer Value (heap-allocated struct) or — for
            // some single-field receivers — as the inline payload
            // itself. Treat both: if it's a pointer Value, take the
            // raw address; if it's an int, use it directly (already
            // the address, e.g. when the field-of-self pattern was
            // pre-stabilised through an integer slot). Anything else
            // — None, Unit, Bool, Float, Object — is a codegen error
            // upstream; surface a typed runtime error instead of
            // tripping `as_i64`'s `debug_assert!(is_int())` and crashing
            // the entire process. Fundamental fix for the
            // build-paper.vr `--help` panic ("Expected int, got None"):
            // a struct receiver was reaching this opcode unset, and
            // the panic prevented the script from running at all.
            let obj_ptr: *mut u8 = if obj_val.is_ptr() {
                obj_val.as_ptr()
            } else if obj_val.is_int() {
                obj_val.as_i64() as *mut u8
            } else {
                // T0108 diagnosis aid: the refusal below says only which
                // TAG arrived, which is not enough to tell "the register
                // was never written" from "the reference lives in a
                // representation this arm does not know". Dump the raw
                // bits of the reported register and of its neighbours —
                // if the object is sitting one slot over, the address
                // lowering picked the wrong register; if every slot is
                // empty, the receiver was never materialised at all.
                if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceFieldaddr) {
                    let lo = obj_reg.0.saturating_sub(2);
                    let neighbours: Vec<String> = (lo..=obj_reg.0 + 2)
                        .map(|r| {
                            let v = state.get_reg(Reg(r));
                            format!(
                                "r{}={:#018x}{}",
                                r,
                                v.bits(),
                                if r == obj_reg.0 { "*" } else { "" }
                            )
                        })
                        .collect();
                    eprintln!(
                        "[fieldaddr] receiver r{} tag={:?} bits={:#018x} offset={} | {}",
                        obj_reg.0,
                        obj_val.tag(),
                        obj_val.bits(),
                        field_offset,
                        neighbours.join(" ")
                    );
                }
                return Err(InterpreterError::InvalidOperand {
                    message: format!(
                        "StructFieldAddr: receiver register r{} holds {:?}, expected Pointer or Int (struct receiver address)",
                        obj_reg.0,
                        obj_val.tag()
                    ),
                });
            };
            if obj_ptr.is_null() {
                return Err(InterpreterError::NullPointer);
            }

            let owner = obj_ptr as usize;
            let offset = usize::from(field_offset);
            let slot_size = if scalar.is_some() { size_of::<Value>() } else { 1 };
            let (field_addr, managed_slot) = if let Some(room) = super::cbgr::bridge_extent_room(state, owner) {
                if offset + slot_size > room || (scalar.is_some() && !owner.is_multiple_of(align_of::<Value>())) {
                    return Err(InterpreterError::InvalidOperand {
                        message: format!("StructFieldAddr: offset {offset} exceeds {room} bytes of raw storage"),
                    });
                }
                // Only an address of a declared inline Verum field denotes a
                // Value slot here. Foreign layouts and plain word pointers
                // keep their native representation, even for tag-like bits.
                if scalar.is_none() && matches!(storage, FieldAddressStorage::Headerless) {
                    let (allocation, len) = super::cbgr::bridge_projection_extent(state, owner)?
                        .expect("physical allocation bounds established by bridge_extent_room");
                    state.heap.expose_raw_field(allocation, len, owner - allocation + offset)?;
                }
                (obj_ptr.wrapping_add(offset), true)
            } else if state.heap.contains(obj_ptr.cast()) {
                // SAFETY: exact membership proves a live allocation header.
                let header = unsafe { &*obj_ptr.cast::<super::super::super::heap::ObjectHeader>() };
                if offset + slot_size > header.size as usize {
                    return Err(InterpreterError::InvalidOperand {
                        message: format!("StructFieldAddr: offset {offset} exceeds {} bytes of record storage", header.size),
                    });
                }
                // Only a field in the object's declared Value layout can later
                // be borrowed as a typed place. Raw scalar ABI offsets stay raw.
                let declared = state.module.get_type(header.type_id).is_some_and(|ty| {
                    ty.fields.get(offset / std::mem::size_of::<Value>())
                        .is_some_and(|field| field.offset as usize == offset)
                });
                if scalar.is_some() && !declared {
                    return Err(InterpreterError::InvalidOperand {
                        message: format!("foreign field has no managed slot at offset {offset}"),
                    });
                }
                if scalar.is_none() && declared {
                    state.heap.expose_object_field(owner, offset)?;
                }
                (obj_ptr.wrapping_add(super::super::super::heap::OBJECT_HEADER_SIZE + offset), true)
            } else {
                // An unsafe external record uses its declared ABI layout.
                // A managed object requires a live allocation in this heap.
                let byte_offset = match storage {
                    FieldAddressStorage::Foreign(native) => native as usize,
                    FieldAddressStorage::Headerless => offset,
                    FieldAddressStorage::Managed | FieldAddressStorage::Legacy => {
                        return Err(InterpreterError::InvalidOperand {
                            message: "StructFieldAddr: managed record has no live allocation".into(),
                        });
                    }
                };
                (obj_ptr.wrapping_add(byte_offset), false)
            };
            if crate::interpreter::env_flags::is_set(crate::interpreter::env_flags::Flag::TraceFieldaddr) {
                eprintln!("[fieldaddr-ok] obj={obj_ptr:p} field_addr={field_addr:p} offset={offset}");
            }
            if let Some(field) = scalar {
                if managed_slot {
                    let slot = field_addr.cast::<Value>();
                    if op == SystemSubOpcode::StructFieldLoad {
                        // SAFETY: the live aligned slot and its full extent were checked above.
                        state.set_reg(dst, unsafe { slot.read() });
                    } else {
                        // SAFETY: the receiver grants write access to this complete scalar slot.
                        unsafe { slot.write(state.get_reg(dst)); }
                    }
                } else {
                    let kind = field.kind;
                    let width = kind.host_scalar_size().ok_or_else(|| InterpreterError::InvalidOperand {
                        message: "expected a scalar foreign field".into(),
                    })?;
                    if op == SystemSubOpcode::StructFieldLoad {
                        // SAFETY: the unsafe foreign pointer denotes the ABI record; byte alignment suffices.
                        let bytes = unsafe { std::slice::from_raw_parts(field_addr, width) };
                        let value = crate::ffi::read_native_scalar(kind, bytes).ok_or_else(|| InterpreterError::InvalidOperand {
                            message: "invalid foreign scalar field size".into(),
                        })?;
                        if field.is_char && char::from_u32(value.as_i64() as u32).is_none() {
                            return Err(InterpreterError::InvalidOperand { message: "foreign Char is not a Unicode scalar".into() });
                        }
                        state.set_reg(dst, value);
                    } else {
                        // SAFETY: the caller provided writable ABI storage for this scalar, including packed fields.
                        let bytes = unsafe { std::slice::from_raw_parts_mut(field_addr, width) };
                        crate::ffi::write_native_scalar(kind, state.get_reg(dst), bytes);
                    }
                }
            } else {
                // A foreign address can name an inline array or a packed
                // record. Even when aligned, its first bytes are not a
                // boxed Value. Only register actual Verum storage for
                // implicit reference loads by subsequent projections.
                if managed_slot || !matches!(storage, FieldAddressStorage::Foreign(_)) {
                    state.cbgr_mutable_ptrs.insert(field_addr as usize);
                }
                state.set_reg(dst, Value::from_ptr(field_addr));
            }
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Raw Pointer Operations
        // ================================================================
        // T0108 machine-semantics plain pair — the non-volatile twins:
        // same decode ladder and width policy as the volatile ops (raw
        // machine bytes, payload not the NaN-box), plain host load/store.
        // T0188 volatile qualified-access twins. EQUIVALENCE CONTRACT
        // (documented at the sub-op decl): the interpreter executes every
        // instruction — nothing is elided or reordered — so a plain
        // read/write already satisfies the volatile contract at Tier-0;
        // std::ptr::read/write_volatile is used anyway so the host
        // compiler cannot fold repeated MMIO-style probes inside ONE
        // dispatch either. The AOT arm is where the flag is load-bearing.
        // ================================================================
        // C-style memory allocation
        // ================================================================
        Some(SystemSubOpcode::CAlloc) => {
            // Format: dst:reg, size:reg
            let dst = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let size = state.get_reg(size_reg).as_i64() as usize;

            if size == 0 {
                state.set_reg(dst, Value::from_ptr(std::ptr::null_mut::<u8>()));
            } else {
                let layout = std::alloc::Layout::from_size_align(size, 8).map_err(|_| {
                    InterpreterError::InvalidOperand {
                        message: format!("invalid allocation size: {}", size),
                    }
                })?;
                // SAFETY: `layout` has a non-zero `size` (the `size == 0` path
                // is handled above) and a valid alignment, so `alloc_zeroed`
                // satisfies its precondition. A null return is tolerated by
                // `Value::from_ptr` and surfaced to Verum code.
                let ptr = unsafe { std::alloc::alloc_zeroed(layout) };
                state.set_reg(dst, Value::from_ptr(ptr));
            }
            Ok(DispatchResult::Continue)
        }

        Some(SystemSubOpcode::CFree) => {
            // Format: ptr:reg, size:reg
            let ptr_reg = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let ptr_val = state.get_reg(ptr_reg);
            if ptr_val.is_nil() {
                return Ok(DispatchResult::Continue);
            }
            if !ptr_val.is_regular_ptr() {
                return Err(InterpreterError::TypeMismatch {
                    expected: "pointer",
                    got: "non-pointer",
                    operation: "CFree",
                });
            }
            let ptr = ptr_val.as_ptr::<u8>();
            let size_i64 = state
                .get_reg(size_reg)
                .try_as_i64()
                .ok_or_else(|| InterpreterError::InvalidOperand {
                    message: "CFree: size must be an Int".into(),
                })?;
            if size_i64 < 0 {
                return Err(InterpreterError::InvalidOperand {
                    message: format!("invalid deallocation size: {}", size_i64),
                });
            }
            let size = size_i64 as usize;

            if !ptr.is_null() && size > 0 {
                let layout = std::alloc::Layout::from_size_align(size, 8).map_err(|_| {
                    InterpreterError::InvalidOperand {
                        message: format!("invalid deallocation size: {}", size),
                    }
                })?;
                // SAFETY: Caller warrants that `ptr` was returned from a
                // previous `CAlloc` with the same `size`/alignment, and is not
                // deallocated twice. We validated regular-ptr + non-null and
                // rejected `size <= 0`, so the `Layout` precondition is satisfied.
                unsafe { std::alloc::dealloc(ptr, layout) };
            }
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Random number generation
        // ================================================================
        // ================================================================
        // Errno operations
        // ================================================================
        Some(SystemSubOpcode::GetErrno) => {
            let dst = read_reg(state)?;
            #[cfg(feature = "ffi")]
            {
                let ffi_runtime = state.get_or_create_ffi_runtime()?;
                let errno = ffi_runtime.get_errno();
                state.set_reg(dst, Value::from_i64(errno as i64));
            }
            #[cfg(not(feature = "ffi"))]
            {
                state.set_reg(dst, Value::from_i64(0));
            }
            Ok(DispatchResult::Continue)
        }

        Some(SystemSubOpcode::SetErrno) => {
            let src = read_reg(state)?;
            let val = state.get_reg(src);
            #[cfg(feature = "ffi")]
            {
                let ffi_runtime = state.get_or_create_ffi_runtime()?;
                if val.is_int() {
                    ffi_runtime.set_errno(val.as_i64() as i32);
                }
            }
            #[cfg(not(feature = "ffi"))]
            {
                let _ = val;
            }
            Ok(DispatchResult::Continue)
        }

        Some(SystemSubOpcode::ClearErrno) => {
            #[cfg(feature = "ffi")]
            {
                let ffi_runtime = state.get_or_create_ffi_runtime()?;
                ffi_runtime.clear_errno();
            }
            Ok(DispatchResult::Continue)
        }

        Some(SystemSubOpcode::GetLastError) => {
            let dst = read_reg(state)?;
            // Not implemented on Unix
            state.set_reg(dst, Value::from_i64(0));
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // FFI Array Marshalling: Verum array → C contiguous buffer
        // ================================================================
        Some(SystemSubOpcode::ArrayToC) => {
            // Format: dst:reg, arr_reg:reg, idx_reg:reg, element_type:u8, is_mutable:u8
            let dst_reg = read_reg(state)?;
            let arr_reg = read_reg(state)?;
            let _idx_reg = read_reg(state)?; // Currently only index 0 is supported
            let element_type = read_u8(state)?;
            let is_mutable = read_u8(state)? != 0;

            #[cfg(feature = "ffi")]
            {
                let arr_val = state.get_reg(arr_reg);
                if arr_val.is_nil() {
                    return Err(InterpreterError::NullPointer);
                }
                if !arr_val.is_regular_ptr() || !state.heap.contains(arr_val.as_ptr()) {
                    return Err(InterpreterError::TypeMismatch {
                        expected: "array pointer",
                        got: "non-pointer",
                        operation: "ArrayToC",
                    });
                }

                let arr_ptr = arr_val.as_ptr::<u8>();
                // SAFETY: `arr_val.is_ptr()` was just checked, so `arr_ptr` is
                // non-null and tagged as a pointer. All pointer-tagged values
                // in VBC originate from `state.heap.alloc()`, whose objects
                // begin with `ObjectHeader`. The borrow is read-only and does
                // not outlive the enclosing block.
                let header =
                    unsafe { &*(arr_ptr as *const super::super::super::heap::ObjectHeader) };
                let header_size = header.size as usize;

                // Determine element size in bytes
                let elem_size: usize = match element_type {
                    0x01 => 1, // i8/u8
                    0x02 => 2, // i16/u16
                    0x03 => 4, // i32/u32
                    0x04 => 8, // i64/u64
                    0x05 => 4, // f32
                    0x06 => 8, // f64
                    _ => 8,    // default i64
                };

                // Calculate element count based on array type
                let is_typed_array = matches!(header.type_id, t if t == TypeId::U16 || t == TypeId::U32 || t == TypeId::U64);
                let count = if header.type_id == TypeId::LIST {
                    // SAFETY: List layout stores `[len, capacity, backing, ...]`
                    // inline after the header. `arr_ptr` points to a live List
                    // allocation (verified via `type_id == LIST`), so adding
                    // OBJECT_HEADER_SIZE lands on the `len` slot.
                    let data_ptr = unsafe {
                        arr_ptr.add(super::super::super::heap::OBJECT_HEADER_SIZE) as *const Value
                    };
                    // SAFETY: `data_ptr` is aligned and points to the
                    // initialized `len` slot of the List header.
                    (unsafe { (*data_ptr).as_i64() }) as usize
                } else if header.type_id == TypeId::U8 {
                    header_size
                } else if is_typed_array {
                    // Typed array: element count = header_size / native element size
                    let native_elem_size = match header.type_id {
                        t if t == TypeId::U16 => 2,
                        t if t == TypeId::U32 => 4,
                        _ => 8, // U64
                    };
                    header_size / native_elem_size
                } else {
                    header_size / std::mem::size_of::<Value>()
                };

                // Allocate C buffer (checked multiplication to prevent overflow)
                let buf_size = count.checked_mul(elem_size).ok_or({
                    InterpreterError::AllocationTooLarge {
                        requested: usize::MAX,
                        max_allowed: MAX_FFI_ALLOCATION_SIZE,
                    }
                })?;
                if buf_size > MAX_FFI_ALLOCATION_SIZE {
                    return Err(InterpreterError::OutOfMemory {
                        requested: buf_size,
                        available: MAX_FFI_ALLOCATION_SIZE,
                    });
                }
                let layout = std::alloc::Layout::from_size_align(buf_size.max(8), elem_size.max(8))
                    .unwrap_or(std::alloc::Layout::new::<u64>());
                // SAFETY: `layout` has a non-zero size (at least 8) and a valid
                // power-of-two alignment, satisfying `alloc`'s precondition.
                // A null return would leave `buffer` dangling, but that is
                // handled later by the FFI cleanup path.
                let buffer = unsafe { std::alloc::alloc(layout) };

                if is_typed_array {
                    // For typed arrays, copy raw bytes directly (data is already in native format)
                    // SAFETY: `arr_ptr` is a live heap object with at least
                    // `OBJECT_HEADER_SIZE + buf_size` bytes (typed arrays pack
                    // their native elements after the header).
                    let src = unsafe { arr_ptr.add(super::super::super::heap::OBJECT_HEADER_SIZE) };
                    // SAFETY: `buffer` was just allocated with capacity
                    // `buf_size.max(8)`; `src` has at least `buf_size` bytes
                    // of live storage; the two regions are non-overlapping
                    // since `buffer` is a fresh allocation.
                    unsafe { std::ptr::copy_nonoverlapping(src, buffer, buf_size) };
                } else {
                    // Marshal each element from NaN-boxed Value to C type
                    for i in 0..count {
                        let elem = super::super::get_array_element(state, arr_ptr, header, i)?;
                        // SAFETY: `buffer` has `buf_size = count * elem_size`
                        // bytes; each write below indexes `i < count` elements
                        // of `elem_size` bytes, staying in bounds. The element
                        // type sizes are fixed (1/2/4/8) so alignment is
                        // respected via the raw-byte `add(i * elem_size)`
                        // offset and the match-arm cast.
                        unsafe {
                            match element_type {
                                0x01 => {
                                    // i8
                                    *(buffer.add(i) as *mut i8) = elem.as_i64() as i8;
                                }
                                0x02 => {
                                    // i16
                                    *(buffer.add(i * 2) as *mut i16) = elem.as_i64() as i16;
                                }
                                0x03 => {
                                    // i32
                                    *(buffer.add(i * 4) as *mut i32) = elem.as_i64() as i32;
                                }
                                0x04 => {
                                    // i64
                                    *(buffer.add(i * 8) as *mut i64) = elem.as_i64();
                                }
                                0x05 => {
                                    // f32
                                    *(buffer.add(i * 4) as *mut f32) = elem.as_f64() as f32;
                                }
                                0x06 => {
                                    // f64
                                    *(buffer.add(i * 8) as *mut f64) = elem.as_f64();
                                }
                                _ => {
                                    *(buffer.add(i * 8) as *mut i64) = elem.as_i64();
                                }
                            }
                        }
                    }
                }

                // Store buffer for cleanup/writeback
                state
                    .ffi_array_buffers
                    .push(super::super::super::state::FfiArrayBuffer {
                        buffer,
                        layout,
                        array_obj_ptr: arr_ptr,
                        count,
                        element_type,
                        is_mutable,
                    });

                // Set dst register to the buffer pointer
                state.set_reg(dst_reg, Value::from_ptr(buffer));
            }
            #[cfg(not(feature = "ffi"))]
            {
                let _ = (dst_reg, arr_reg, element_type, is_mutable);
                return Err(InterpreterError::NotImplemented {
                    feature: "FFI array marshalling requires the 'ffi' feature",
                    opcode: None,
                });
            }

            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // FFI Create Callback Trampoline (Verum function → C function pointer)
        // ================================================================
        Some(SystemSubOpcode::CreateCallback) => {
            // Format: dst:reg, fn_id:u32, signature_idx:u32
            let dst_reg = read_reg(state)?;
            let fn_id = read_u32(state)?;
            let signature_idx = read_u32(state)?;

            #[cfg(feature = "ffi")]
            {
                let module = state.module.clone();
                let ffi_runtime = state.get_or_create_ffi_runtime()?;

                // Create the trampoline using the existing infrastructure
                let code_ptr = ffi_runtime
                    .create_callback_from_symbol(&module, fn_id, signature_idx)
                    .map_err(|e| InterpreterError::FfiRuntimeError(format!("{}", e)))?;

                state.set_reg(dst_reg, Value::from_ptr(code_ptr as *mut u8));
            }
            #[cfg(not(feature = "ffi"))]
            {
                let _ = (dst_reg, fn_id, signature_idx);
                return Err(InterpreterError::NotImplemented {
                    feature: "FFI callbacks require the 'ffi' feature",
                    opcode: None,
                });
            }

            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // FFI Call (C calling convention)
        // ================================================================
        Some(SystemSubOpcode::CallFfiC) => {
            // Format: symbol_idx:u32, arg_count:u8, ret_reg:reg, [arg_regs...],
            //  mut_ref_count:u8, [(arg_idx:u8, source_reg:reg)...]
            let symbol_idx = read_u32(state)?;
            check_thread_ffi_capability(state, symbol_idx)?;
            let arg_count = read_u8(state)? as usize;
            let ret_reg = read_reg(state)?;

            // Read argument registers
            let mut arg_regs = Vec::with_capacity(arg_count);
            for _ in 0..arg_count {
                arg_regs.push(read_reg(state)?);
            }

            // Read mutable reference source register map
            let mut_ref_count = read_u8(state)? as usize;
            let mut source_reg_map = std::collections::HashMap::new();
            for _ in 0..mut_ref_count {
                let arg_idx = read_u8(state)?;
                let source_reg = read_reg(state)?;
                source_reg_map.insert(arg_idx, source_reg.0);
            }

            // Collect argument values
            let mut args: Vec<Value> = arg_regs.iter().map(|r| state.get_reg(*r)).collect();

            // FFI-WRITEBACK-THRU-REF-1 (#25): deref bare `&mut` OUT-param
            // references for correct C input and register them for write-back
            // so the store reaches the caller's origin variable.
            super::cbgr_helpers::normalize_ffi_ref_args(
                state,
                &arg_regs,
                &mut args,
                &mut source_reg_map,
            )?;

            // Permission gate. Closes the macOS / Windows hole
            // where FFI primitives (`_exit`, `open`, `connect`)
            // would bypass the syscall-only `RequiresPermission`
            // tagging on `syscall0..6`. No-op for non-boundary
            // symbols — see `ffi_symbol_permission_scope`.
            check_ffi_permission(state, symbol_idx)?;

            // **#330 runtime-bridge intercept**: catch
            // `verum_get_runtime_*` getter calls before they hit
            // dlsym (the symbols don't exist as native FFI; under
            // AOT they're LLVM-folded reads from
            // `__verum_runtime_*` globals).  Mirror the
            // calls.rs orchestration but at the FfiExtended layer
            // since the codegen routes `extern fn`-declared
            // getters through `CallFfiC`, not `Call`.
            {
                let symbol_id_lookup = FfiSymbolId(symbol_idx);
                let getter_name = state
                    .module
                    .get_ffi_symbol(symbol_id_lookup)
                    .map(|sym| state.module.strings.get(sym.name).unwrap_or("").to_string())
                    .unwrap_or_default();
                let bare = getter_name.rsplit('.').next().unwrap_or(&getter_name);
                if matches!(
                    bare,
                    "verum_get_runtime_async_worker_threads"
                        | "verum_get_runtime_task_stack_size"
                ) && arg_count == 0
                {
                    // Both default to 0 — the documented "use the
                    // built-in default" sentinel. AOT replaces these
                    // with manifest values via `__verum_runtime_*`
                    // globals; the interpreter ships the
                    // manifest-default behaviour.
                    state.set_reg(ret_reg, Value::from_i64(0));
                    return Ok(DispatchResult::Continue);
                }
            }

            #[cfg(feature = "ffi")]
            {
                let symbol_id = FfiSymbolId(symbol_idx);

                // Load module libraries if not yet loaded
                let module = state.module.clone();
                let records = record_arguments(state, symbol_id, &mut args)?;

                // Set up callback handler for re-entrant calls from C
                // Must be done before getting ffi_runtime to avoid double borrow
                state.setup_callback_handler();

                let ffi_runtime = state.get_or_create_ffi_runtime()?;
                // Load libraries (idempotent)
                ffi_runtime
                    .load_module_libraries(&module)
                    .map_err(|e| InterpreterError::FfiRuntimeError(format!("{}", e)))?;

                // Pre-call: clear errno for error-protocol functions
                {
                    if let Some(sym) = module.get_ffi_symbol(symbol_id)
                        && matches!(
                            sym.error_protocol,
                            crate::module::ErrorProtocol::NegOneErrno
                                | crate::module::ErrorProtocol::NullErrno
                                | crate::module::ErrorProtocol::ReturnCodePattern
                                | crate::module::ErrorProtocol::SentinelWithErrno
                        )
                    {
                        ffi_runtime.clear_errno();
                    }
                }

                // Call the FFI function
                let mut ret_value = Value::nil();
                // SAFETY: `call_with_record_arguments` invokes a
                // native symbol resolved from `module`'s library list; the
                // caller trusts that the declared C signature matches the
                // underlying symbol. `args` and `source_reg_map` reference
                // live register slots for the duration of the call.
                let writebacks = unsafe {
                    ffi_runtime.call_with_record_arguments(
                        &module,
                        symbol_id,
                        &args,
                        &source_reg_map,
                        &records,
                        &mut ret_value,
                    )
                }
                .map_err(|e| InterpreterError::FfiRuntimeError(format!("{}", e)))?;

                ret_value = unpack_native_return(state, &module, symbol_id, ret_value)?;

                // Error protocol checking: inspect return value + errno
                // Mirrors LLVM lowering logic for differential correctness.
                if let Some(sym) = module.get_ffi_symbol(symbol_id) {
                    ret_value = apply_error_protocol(state, sym, ret_value)?;
                }

                // Write return value
                state.set_reg(ret_reg, ret_value);

                // Apply write-backs for mutable reference arguments.
                //
                // FFI-WRITEBACK-THRU-REF-1 (#25): the source register may hold
                // a REFERENCE (a `&mut` OUT-param passed through a wrapper
                // frame — `safe_getsockname(addr_len: &mut UInt32) {
                // getsockname(…, addr_len) }`), not the origin scalar. Writing
                // the returned value straight into that slot with `set_reg`
                // would clobber the reference and drop the C OUT-param write
                // one frame up. `write_through_ref` follows a CBGR reg-ref /
                // interior ptr / ThinRef to the true origin storage; only when
                // the slot is a plain local scalar (the same-frame `&mut x`
                // case, where the source register already IS x) does it fall
                // back to a direct register write.
                for (reg_idx, new_val) in writebacks {
                    let slot_val = state.get_reg(Reg(reg_idx));
                    if !super::cbgr_helpers::write_through_ref(state, slot_val, new_val)? {
                        state.set_reg(Reg(reg_idx), new_val);
                    }
                }

                // Apply array write-backs: copy C buffer data back to Verum arrays
                for buf in state.ffi_array_buffers.drain(..) {
                    if buf.is_mutable && !buf.buffer.is_null() && !buf.array_obj_ptr.is_null() {
                        // SAFETY: `array_obj_ptr` was stored in this buffer
                        // from the prior `ArrayToC` marshalling step, where
                        // we verified it was a live heap object (headered).
                        // Null/mutability were just checked. The borrow does
                        // not escape this scope.
                        let header = unsafe {
                            &*(buf.array_obj_ptr as *const super::super::super::heap::ObjectHeader)
                        };

                        // For typed arrays (U16, U32, U64), copy raw bytes directly
                        // instead of converting to Values (which would corrupt the layout)
                        if header.type_id == TypeId::U16
                            || header.type_id == TypeId::U32
                            || header.type_id == TypeId::U64
                        {
                            let elem_size = match header.type_id {
                                t if t == TypeId::U16 => 2usize,
                                t if t == TypeId::U32 => 4usize,
                                _ => 8usize, // U64
                            };
                            let total_bytes = buf.count.checked_mul(elem_size).unwrap_or(0);
                            // SAFETY: `array_obj_ptr` has at least
                            // `OBJECT_HEADER_SIZE + buf.count * elem_size`
                            // bytes (the original allocation stored the typed
                            // elements packed after the header).
                            let dst = unsafe {
                                buf.array_obj_ptr
                                    .add(super::super::super::heap::OBJECT_HEADER_SIZE)
                            };
                            // SAFETY: `buf.buffer` holds at least
                            // `total_bytes` live bytes (it was sized via the
                            // same `count * elem_size` computation on entry).
                            // `dst` has matching capacity; the regions do not
                            // overlap since `buf.buffer` is a separate alloc.
                            unsafe {
                                std::ptr::copy_nonoverlapping(buf.buffer, dst, total_bytes);
                            }
                        } else {
                            for i in 0..buf.count {
                                // SAFETY: `buf.buffer` was sized to hold
                                // `buf.count` elements of the declared
                                // element type. Each branch accesses byte
                                // offset `i * elem_size` which is within
                                // bounds.
                                let new_val = unsafe {
                                    match buf.element_type {
                                        0x01 => Value::from_i64(
                                            *(buf.buffer.add(i) as *const i8) as i64,
                                        ),
                                        0x02 => Value::from_i64(
                                            *(buf.buffer.add(i * 2) as *const i16) as i64,
                                        ),
                                        0x03 => Value::from_i64(
                                            *(buf.buffer.add(i * 4) as *const i32) as i64,
                                        ),
                                        0x04 => {
                                            Value::from_i64(*(buf.buffer.add(i * 8) as *const i64))
                                        }
                                        0x05 => Value::from_f64(
                                            *(buf.buffer.add(i * 4) as *const f32) as f64,
                                        ),
                                        0x06 => {
                                            Value::from_f64(*(buf.buffer.add(i * 8) as *const f64))
                                        }
                                        _ => {
                                            Value::from_i64(*(buf.buffer.add(i * 8) as *const i64))
                                        }
                                    }
                                };
                                // Write element back into array
                                let elem_offset = i * std::mem::size_of::<Value>();
                                let elem_ptr = if header.type_id == TypeId::LIST {
                                    // SAFETY: List layout — see get_array_element
                                    // comments. `array_obj_ptr` is live and
                                    // starts with ObjectHeader + List header.
                                    let data_ptr = unsafe {
                                        buf.array_obj_ptr
                                            .add(super::super::super::heap::OBJECT_HEADER_SIZE)
                                            as *const Value
                                    };
                                    // SAFETY: Slot 2 of the List header holds
                                    // the backing-buffer pointer.
                                    let backing = unsafe { (*data_ptr.add(2)).as_ptr::<u8>() };
                                    // SAFETY: `elem_offset = i * sizeof(Value)`
                                    // with `i < buf.count <= List length`, so
                                    // the computed address stays within the
                                    // backing buffer.
                                    unsafe {
                                        backing.add(
                                            super::super::super::heap::OBJECT_HEADER_SIZE
                                                + elem_offset,
                                        ) as *mut Value
                                    }
                                } else {
                                    // SAFETY: Non-LIST arrays store Values
                                    // packed after the header; `i < buf.count`
                                    // so the offset is in bounds.
                                    unsafe {
                                        buf.array_obj_ptr.add(
                                            super::super::super::heap::OBJECT_HEADER_SIZE
                                                + elem_offset,
                                        ) as *mut Value
                                    }
                                };
                                // SAFETY: `elem_ptr` is aligned (Values have
                                // 8-byte alignment, header + multiples of
                                // sizeof(Value) preserve that) and points to
                                // a writable Value slot.
                                unsafe {
                                    *elem_ptr = new_val;
                                }
                            }
                        }
                    }
                    // buf is dropped here, deallocating the C buffer
                }

                // Tear down callback handler
                state.teardown_callback_handler();
            }
            #[cfg(not(feature = "ffi"))]
            {
                // FFI feature is not compiled in, but a handful of memory
                // syscalls are load-bearing for the stdlib allocator
                // bootstrap (Shared/Heap/List/Map all end here via
                // core/mem/allocator.vr:os_mmap). Route the whitelisted
                // set to Rust's std allocator so interpreter-mode code
                // can allocate; unknown symbols still surface
                // NotImplemented so real FFI work is visible.
                let _ = source_reg_map;
                let symbol_name = state
                    .module
                    .get_ffi_symbol(FfiSymbolId(symbol_idx))
                    .and_then(|s| state.module.strings.get(s.name))
                    .map(|s| s.to_string())
                    .unwrap_or_default();
                let result = match symbol_name.as_str() {
                    "mmap" => {
                        let len = args
                            .get(1)
                            .copied()
                            .map(|v| v.as_integer_compatible() as usize)
                            .unwrap_or(0);
                        let fd = args
                            .get(4)
                            .copied()
                            .map(|v| v.as_integer_compatible())
                            .unwrap_or(-1);
                        if fd != -1 || len == 0 {
                            Value::from_i64(-1)
                        } else {
                            let layout = std::alloc::Layout::from_size_align(len.max(8), 16)
                                .unwrap_or(std::alloc::Layout::new::<u64>());
                            let ptr = unsafe { std::alloc::alloc_zeroed(layout) };
                            if ptr.is_null() {
                                Value::from_i64(-1)
                            } else {
                                state.cbgr_allocations.insert(ptr as usize);
                                Value::from_i64(ptr as i64)
                            }
                        }
                    }
                    "munmap" | "mprotect" | "madvise" | "msync" | "mlock" | "munlock" => {
                        Value::from_i64(0)
                    }
                    "vm_allocate" | "mach_vm_allocate" => Value::from_i64(0),
                    "pthread_self" | "mach_thread_self" | "gettid" => Value::from_i64(1),
                    _ => {
                        let _ = symbol_idx;
                        return Err(InterpreterError::NotImplemented {
                            feature: "FFI calls require the 'ffi' feature (unhandled symbol)",
                            opcode: None,
                        });
                    }
                };
                state.set_reg(ret_reg, result);
            }

            Ok(DispatchResult::Continue)
        }

        // ==============================================================
        // Time Operations (0x70-0x75)
        // ==============================================================
        // ==============================================================
        // System Call Operations (0x80-0x85)
        // ==============================================================
        // TIER-DETECT-AOT-1: per-tier answers. THIS side is the
        // interpreter, so tier = 0 / is_interpreted = true; the LLVM
        // lowering emits const 1 / false for the same sub-ops.
        // ==============================================================
        // Symbol Resolution (0x00-0x02) — stubs
        // ==============================================================
        Some(SystemSubOpcode::LoadSymbol) => {
            // Format: dst:reg, symbol_idx:u32
            let _dst = read_reg(state)?;
            let _symbol_idx = read_u32(state)?;
            // Dynamic FFI symbol loading requires a real dlopen/dlsym runtime,
            // which the Tier 0 interpreter does not provide. Returning an
            // explicit error prevents callers from using a nil handle and
            // masking real failures as silent no-ops.
            Err(InterpreterError::NotImplemented {
                feature: "LoadSymbol: dynamic FFI loading not supported in interpreter (use AOT)",
                opcode: None,
            })
        }

        Some(SystemSubOpcode::GetLibrary) => {
            // Format: dst:reg, library_idx:u16
            let _dst = read_reg(state)?;
            let _library_idx = read_u16(state)?;
            Err(InterpreterError::NotImplemented {
                feature: "GetLibrary: dynamic library handles not supported in interpreter (use AOT)",
                opcode: None,
            })
        }

        Some(SystemSubOpcode::IsSymbolResolved) => {
            // Format: dst:reg, symbol_idx:u32
            let dst = read_reg(state)?;
            let _symbol_idx = read_u32(state)?;
            // Correct semantics: interpreter performs no dynamic linking,
            // so no symbol is ever "resolved". Callers that branch on this
            // will skip their FFI path, which is the intended behaviour.
            state.set_reg(dst, Value::from_bool(false));
            Ok(DispatchResult::Continue)
        }

        // ==============================================================
        // FFI Calling Convention Variants (0x11-0x17)
        // Route through same code path as CallFfiC (0x10)
        // ==============================================================
        Some(SystemSubOpcode::CallFfiStdcall)
        | Some(SystemSubOpcode::CallFfiSysV64)
        | Some(SystemSubOpcode::CallFfiFastcall)
        | Some(SystemSubOpcode::CallFfiAarch64)
        | Some(SystemSubOpcode::CallFfiWin64Arm64) => {
            // Same operand format as CallFfiC:
            // symbol_idx:u32, arg_count:u8, ret_reg:reg, [arg_regs...],
            // mut_ref_count:u8, [(arg_idx:u8, source_reg:reg)...]
            let symbol_idx = read_u32(state)?;
            check_thread_ffi_capability(state, symbol_idx)?;
            let arg_count = read_u8(state)? as usize;
            let ret_reg = read_reg(state)?;

            let mut arg_regs = Vec::with_capacity(arg_count);
            for _ in 0..arg_count {
                arg_regs.push(read_reg(state)?);
            }

            let mut_ref_count = read_u8(state)? as usize;
            let mut source_reg_map = std::collections::HashMap::new();
            for _ in 0..mut_ref_count {
                let arg_idx = read_u8(state)?;
                let source_reg = read_reg(state)?;
                source_reg_map.insert(arg_idx, source_reg.0);
            }

            let mut args: Vec<Value> = arg_regs.iter().map(|r| state.get_reg(*r)).collect();

            // FFI-WRITEBACK-THRU-REF-1 (#25) — see the CallFfiC arm.
            super::cbgr_helpers::normalize_ffi_ref_args(
                state,
                &arg_regs,
                &mut args,
                &mut source_reg_map,
            )?;

            // Permission gate — see CallFfiC arm for the rationale.
            // Same boundary regardless of calling convention.
            check_ffi_permission(state, symbol_idx)?;

            #[cfg(feature = "ffi")]
            {
                let symbol_id = FfiSymbolId(symbol_idx);
                let module = state.module.clone();
                let records = record_arguments(state, symbol_id, &mut args)?;

                state.setup_callback_handler();

                let ffi_runtime = state.get_or_create_ffi_runtime()?;
                ffi_runtime
                    .load_module_libraries(&module)
                    .map_err(|e| InterpreterError::FfiRuntimeError(format!("{}", e)))?;

                let mut ret_value = Value::nil();
                // SAFETY: See CallFfiC for the full justification — this
                // branch routes all non-C calling conventions through the
                // same FFI runtime entrypoint with identical contract.
                let writebacks = unsafe {
                    ffi_runtime.call_with_record_arguments(
                        &module,
                        symbol_id,
                        &args,
                        &source_reg_map,
                        &records,
                        &mut ret_value,
                    )
                }
                .map_err(|e| InterpreterError::FfiRuntimeError(format!("{}", e)))?;

                ret_value = unpack_native_return(state, &module, symbol_id, ret_value)?;

                state.set_reg(ret_reg, ret_value);

                // FFI-WRITEBACK-THRU-REF-1 (#25): follow a `&mut` OUT-param
                // reference to its origin — see the CallFfiC writeback loop.
                for (reg_idx, new_val) in writebacks {
                    let slot_val = state.get_reg(Reg(reg_idx));
                    if !super::cbgr_helpers::write_through_ref(state, slot_val, new_val)? {
                        state.set_reg(Reg(reg_idx), new_val);
                    }
                }

                for buf in state.ffi_array_buffers.drain(..) {
                    if buf.is_mutable && !buf.buffer.is_null() && !buf.array_obj_ptr.is_null() {
                        // SAFETY: See CallFfiC writeback loop — same invariants.
                        let header = unsafe {
                            &*(buf.array_obj_ptr as *const super::super::super::heap::ObjectHeader)
                        };

                        if header.type_id == TypeId::U16
                            || header.type_id == TypeId::U32
                            || header.type_id == TypeId::U64
                        {
                            let elem_size = match header.type_id {
                                t if t == TypeId::U16 => 2usize,
                                t if t == TypeId::U32 => 4usize,
                                _ => 8usize,
                            };
                            let total_bytes = buf.count.checked_mul(elem_size).unwrap_or(0);
                            // SAFETY: Same as CallFfiC typed-array writeback.
                            let dst = unsafe {
                                buf.array_obj_ptr
                                    .add(super::super::super::heap::OBJECT_HEADER_SIZE)
                            };
                            // SAFETY: `buf.buffer` has `total_bytes` live bytes
                            // and `dst` has matching capacity in the heap
                            // object (disjoint allocations).
                            unsafe {
                                std::ptr::copy_nonoverlapping(buf.buffer, dst, total_bytes);
                            }
                        } else {
                            for i in 0..buf.count {
                                // SAFETY: See CallFfiC per-element loop.
                                let new_val = unsafe {
                                    match buf.element_type {
                                        0x01 => Value::from_i64(
                                            *(buf.buffer.add(i) as *const i8) as i64,
                                        ),
                                        0x02 => Value::from_i64(
                                            *(buf.buffer.add(i * 2) as *const i16) as i64,
                                        ),
                                        0x03 => Value::from_i64(
                                            *(buf.buffer.add(i * 4) as *const i32) as i64,
                                        ),
                                        0x04 => {
                                            Value::from_i64(*(buf.buffer.add(i * 8) as *const i64))
                                        }
                                        0x05 => Value::from_f64(
                                            *(buf.buffer.add(i * 4) as *const f32) as f64,
                                        ),
                                        0x06 => {
                                            Value::from_f64(*(buf.buffer.add(i * 8) as *const f64))
                                        }
                                        _ => {
                                            Value::from_i64(*(buf.buffer.add(i * 8) as *const i64))
                                        }
                                    }
                                };
                                let elem_offset = i * std::mem::size_of::<Value>();
                                let elem_ptr = if header.type_id == TypeId::LIST {
                                    // SAFETY: See CallFfiC LIST writeback for layout details.
                                    let data_ptr = unsafe {
                                        buf.array_obj_ptr
                                            .add(super::super::super::heap::OBJECT_HEADER_SIZE)
                                            as *const Value
                                    };
                                    // SAFETY: Slot 2 holds the backing buffer pointer.
                                    let backing = unsafe { (*data_ptr.add(2)).as_ptr::<u8>() };
                                    // SAFETY: `elem_offset` is in bounds per `i < buf.count`.
                                    unsafe {
                                        backing.add(
                                            super::super::super::heap::OBJECT_HEADER_SIZE
                                                + elem_offset,
                                        ) as *mut Value
                                    }
                                } else {
                                    // SAFETY: Non-LIST arrays pack Values after header.
                                    unsafe {
                                        buf.array_obj_ptr.add(
                                            super::super::super::heap::OBJECT_HEADER_SIZE
                                                + elem_offset,
                                        ) as *mut Value
                                    }
                                };
                                // SAFETY: `elem_ptr` is aligned and writable.
                                unsafe {
                                    *elem_ptr = new_val;
                                }
                            }
                        }
                    }
                }

                state.teardown_callback_handler();
            }
            #[cfg(not(feature = "ffi"))]
            {
                let _ = (symbol_idx, args, source_reg_map);
                return Err(InterpreterError::NotImplemented {
                    feature: "FFI calls require the 'ffi' feature",
                    opcode: None,
                });
            }

            Ok(DispatchResult::Continue)
        }

        Some(SystemSubOpcode::CallFfiVariadic) => {
            // Format: symbol_idx:u32, fixed_count:u8, variadic_count:u8, ret_reg:reg, [arg_regs...],
            //  mut_ref_count:u8, [(arg_idx:u8, source_reg:reg)...]
            let symbol_idx = read_u32(state)?;
            check_thread_ffi_capability(state, symbol_idx)?;
            let fixed_count = read_u8(state)? as usize;
            let variadic_count = read_u8(state)? as usize;
            let arg_count = fixed_count + variadic_count;
            let ret_reg = read_reg(state)?;

            let mut arg_regs = Vec::with_capacity(arg_count);
            for _ in 0..arg_count {
                arg_regs.push(read_reg(state)?);
            }

            let mut_ref_count = read_u8(state)? as usize;
            let mut source_reg_map = std::collections::HashMap::new();
            for _ in 0..mut_ref_count {
                let arg_idx = read_u8(state)?;
                let source_reg = read_reg(state)?;
                source_reg_map.insert(arg_idx, source_reg.0);
            }

            let mut args: Vec<Value> = arg_regs.iter().map(|r| state.get_reg(*r)).collect();

            // FFI-WRITEBACK-THRU-REF-1 (#25) — see the CallFfiC arm.
            super::cbgr_helpers::normalize_ffi_ref_args(
                state,
                &arg_regs,
                &mut args,
                &mut source_reg_map,
            )?;

            // Permission gate — see CallFfiC arm for the rationale.
            // Same boundary regardless of calling convention.
            check_ffi_permission(state, symbol_idx)?;

            #[cfg(feature = "ffi")]
            {
                let symbol_id = FfiSymbolId(symbol_idx);
                let module = state.module.clone();
                let records = record_arguments(state, symbol_id, &mut args)?;

                state.setup_callback_handler();

                let ffi_runtime = state.get_or_create_ffi_runtime()?;
                ffi_runtime
                    .load_module_libraries(&module)
                    .map_err(|e| InterpreterError::FfiRuntimeError(format!("{}", e)))?;

                let mut ret_value = Value::nil();
                // SAFETY: See CallFfiC — same FFI runtime, same contract.
                let writebacks = unsafe {
                    ffi_runtime.call_with_record_arguments(
                        &module,
                        symbol_id,
                        &args,
                        &source_reg_map,
                        &records,
                        &mut ret_value,
                    )
                }
                .map_err(|e| InterpreterError::FfiRuntimeError(format!("{}", e)))?;

                state.set_reg(ret_reg, ret_value);

                // FFI-WRITEBACK-THRU-REF-1 (#25): follow a `&mut` OUT-param
                // reference to its origin — see the CallFfiC writeback loop.
                for (reg_idx, new_val) in writebacks {
                    let slot_val = state.get_reg(Reg(reg_idx));
                    if !super::cbgr_helpers::write_through_ref(state, slot_val, new_val)? {
                        state.set_reg(Reg(reg_idx), new_val);
                    }
                }

                for buf in state.ffi_array_buffers.drain(..) {
                    if buf.is_mutable && !buf.buffer.is_null() && !buf.array_obj_ptr.is_null() {
                        // SAFETY: See CallFfiC writeback loop.
                        let header = unsafe {
                            &*(buf.array_obj_ptr as *const super::super::super::heap::ObjectHeader)
                        };
                        if header.type_id == TypeId::U16
                            || header.type_id == TypeId::U32
                            || header.type_id == TypeId::U64
                        {
                            let elem_size = match header.type_id {
                                t if t == TypeId::U16 => 2usize,
                                t if t == TypeId::U32 => 4usize,
                                _ => 8usize,
                            };
                            let total_bytes = buf.count.checked_mul(elem_size).unwrap_or(0);
                            // SAFETY: See CallFfiC typed-array writeback.
                            let dst = unsafe {
                                buf.array_obj_ptr
                                    .add(super::super::super::heap::OBJECT_HEADER_SIZE)
                            };
                            // SAFETY: Source/dest both live; total_bytes in bounds.
                            unsafe {
                                std::ptr::copy_nonoverlapping(buf.buffer, dst, total_bytes);
                            }
                        } else {
                            for i in 0..buf.count {
                                // SAFETY: See CallFfiC per-element reader.
                                let new_val = unsafe {
                                    match buf.element_type {
                                        0x01 => Value::from_i64(
                                            *(buf.buffer.add(i) as *const i8) as i64,
                                        ),
                                        0x02 => Value::from_i64(
                                            *(buf.buffer.add(i * 2) as *const i16) as i64,
                                        ),
                                        0x03 => Value::from_i64(
                                            *(buf.buffer.add(i * 4) as *const i32) as i64,
                                        ),
                                        0x04 => {
                                            Value::from_i64(*(buf.buffer.add(i * 8) as *const i64))
                                        }
                                        0x05 => Value::from_f64(
                                            *(buf.buffer.add(i * 4) as *const f32) as f64,
                                        ),
                                        0x06 => {
                                            Value::from_f64(*(buf.buffer.add(i * 8) as *const f64))
                                        }
                                        _ => {
                                            Value::from_i64(*(buf.buffer.add(i * 8) as *const i64))
                                        }
                                    }
                                };
                                let elem_offset = i * std::mem::size_of::<Value>();
                                let elem_ptr = if header.type_id == TypeId::LIST {
                                    // SAFETY: See CallFfiC LIST writeback.
                                    let data_ptr = unsafe {
                                        buf.array_obj_ptr
                                            .add(super::super::super::heap::OBJECT_HEADER_SIZE)
                                            as *const Value
                                    };
                                    // SAFETY: Slot 2 = backing pointer.
                                    let backing = unsafe { (*data_ptr.add(2)).as_ptr::<u8>() };
                                    // SAFETY: Offset in bounds per `i < buf.count`.
                                    unsafe {
                                        backing.add(
                                            super::super::super::heap::OBJECT_HEADER_SIZE
                                                + elem_offset,
                                        ) as *mut Value
                                    }
                                } else {
                                    // SAFETY: Non-LIST arrays pack Values after header.
                                    unsafe {
                                        buf.array_obj_ptr.add(
                                            super::super::super::heap::OBJECT_HEADER_SIZE
                                                + elem_offset,
                                        ) as *mut Value
                                    }
                                };
                                // SAFETY: `elem_ptr` is aligned and writable.
                                unsafe {
                                    *elem_ptr = new_val;
                                }
                            }
                        }
                    }
                }

                state.teardown_callback_handler();
            }
            #[cfg(not(feature = "ffi"))]
            {
                let _ = (
                    symbol_idx,
                    fixed_count,
                    variadic_count,
                    args,
                    source_reg_map,
                );
                return Err(InterpreterError::NotImplemented {
                    feature: "FFI calls require the 'ffi' feature",
                    opcode: None,
                });
            }

            Ok(DispatchResult::Continue)
        }

        Some(SystemSubOpcode::CallFfiIndirect) => {
            // Format: ptr_reg:reg, signature_idx:u32, arg_count:u8, ret_reg:reg, [arg_regs...],
            //  mut_ref_count:u8, [(arg_idx:u8, source_reg:reg)...]
            let _ptr_reg = read_reg(state)?;
            let _signature_idx = read_u32(state)?;
            let arg_count = read_u8(state)? as usize;
            let ret_reg = read_reg(state)?;

            // Consume argument registers to keep bytecode pointer in sync
            for _ in 0..arg_count {
                let _ = read_reg(state)?;
            }

            let mut_ref_count = read_u8(state)? as usize;
            for _ in 0..mut_ref_count {
                let _ = read_u8(state)?;
                let _ = read_reg(state)?;
            }

            // Indirect FFI calls not supported in interpreter
            state.set_reg(ret_reg, Value::nil());
            Ok(DispatchResult::Continue)
        }

        // ==============================================================
        // Marshalling (0x20-0x27) — stubs (pass values through)
        // ==============================================================
        Some(SystemSubOpcode::MarshalToC) | Some(SystemSubOpcode::MarshalFromC) => {
            // Format: dst:reg, src:reg, c_type:u8
            let dst = read_reg(state)?;
            let src = read_reg(state)?;
            let c_type = read_u8(state)?;
            let value = state.get_reg(src);
            let foreign = if sub_op == Some(SystemSubOpcode::MarshalToC)
                && c_type == crate::module::CType::Ptr as u8 && value.is_int()
            {
                Value::from_exposed_address(value.as_i128_raw()).ok_or_else(|| {
                    InterpreterError::InvalidOperand {
                        message: "integer address exceeds the VBC pointer representation".into(),
                    }
                })?
            } else {
                value
            };
            state.set_reg(dst, foreign);
            Ok(DispatchResult::Continue)
        }

        Some(SystemSubOpcode::StringToC) => {
            // Format: dst:reg, src:reg
            let dst = read_reg(state)?;
            let src = read_reg(state)?;
            // Interpreter doesn't need C null-termination — return string value as-is
            state.set_reg(dst, state.get_reg(src));
            Ok(DispatchResult::Continue)
        }

        Some(SystemSubOpcode::StringFromC) => {
            // Format: dst:reg, src:reg
            let dst = read_reg(state)?;
            let src = read_reg(state)?;
            // Pass C string value through as Verum text
            state.set_reg(dst, state.get_reg(src));
            Ok(DispatchResult::Continue)
        }

        Some(SystemSubOpcode::ArrayFromC) => {
            // Format: dst:reg, ptr:reg, len:reg, elem_type:u8
            let _dst = read_reg(state)?;
            let _src = read_reg(state)?;
            let _len = read_reg(state)?;
            let _elem_type = read_u8(state)?;
            // Marshalling a raw C array into a Verum List requires building
            // a proper List<T> from unmarshalled bytes — passing the pointer
            // through unchanged would crash on indexing. Return explicit
            // error so the caller sees the unsupported operation rather
            // than corrupting memory via a fake list value.
            Err(InterpreterError::NotImplemented {
                feature: "ArrayFromC: array marshalling not supported in interpreter (use AOT)",
                opcode: None,
            })
        }

        Some(SystemSubOpcode::StructToC) | Some(SystemSubOpcode::StructFromC) => {
            // Format: dst:reg, src:reg, layout_idx:u32
            let _dst = read_reg(state)?;
            let _src = read_reg(state)?;
            let _layout_idx = read_u32(state)?;
            // Struct layout conversion between Verum records and C layouts
            // requires ABI-aware field reordering and padding. Passing the
            // value through unchanged would produce C structs with the wrong
            // memory layout. Return explicit error.
            Err(InterpreterError::NotImplemented {
                feature: "StructToC/FromC: struct marshalling not supported in interpreter (use AOT)",
                opcode: None,
            })
        }

        // ==============================================================
        // CRealloc (0x42)
        // ==============================================================
        Some(SystemSubOpcode::CRealloc) => {
            // Format: dst:reg, ptr:reg, size:reg
            let dst = read_reg(state)?;
            let _ptr_reg = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let size = state.get_reg(size_reg).as_i64() as usize;
            if size > 0 {
                let layout = std::alloc::Layout::from_size_align(size, 8).map_err(|_| {
                    InterpreterError::InvalidOperand {
                        message: format!("invalid reallocation size: {}", size),
                    }
                })?;
                // SAFETY: `size > 0` is checked above and `layout` has a
                // valid alignment, so `alloc_zeroed`'s precondition holds.
                // A null return is tolerated by `Value::from_ptr`.
                let ptr = unsafe { std::alloc::alloc_zeroed(layout) };
                state.set_reg(dst, Value::from_ptr(ptr));
            } else {
                state.set_reg(dst, Value::nil());
            }
            Ok(DispatchResult::Continue)
        }

        // ==============================================================
        // FreeCallback (0x51) — no-op
        // ==============================================================
        Some(SystemSubOpcode::FreeCallback) => {
            // Format: trampoline:reg
            let _callback_reg = read_reg(state)?;
            // No-op: callback trampolines are cleaned up on interpreter exit
            Ok(DispatchResult::Continue)
        }

        // ==============================================================
        // Mach Kernel Operations (0x90-0x98)
        //
        // T0110: all nine were stubs that reported success, in three
        // flavours, none of which a caller could tell from a real answer.
        //
        //   * `MachVmAllocate` returned a `std::alloc` block — real
        //     memory, but not Mach memory, and `MachVmDeallocate` was a
        //     no-op, so every allocation leaked and no `vm_protect` ever
        //     applied to it.
        //   * `MachSemCreate` returned an incrementing FAKE handle whose
        //     signal / wait / destroy were no-ops, so a program that
        //     believed it held a semaphore had no synchronisation at all
        //     — a wait that returns without waiting is indistinguishable
        //     from a real acquisition at the call site.
        //   * The remaining six wrote NOTHING to their destination
        //     register, so the caller read whatever the previous
        //     instruction had left there and interpreted it as a
        //     KernReturn. Worst of the set was `MachErrorString`, which
        //     answered the string "success" for EVERY code including
        //     failures: not skipping the work but reporting the opposite
        //     of what happened.
        //
        // They are not implemented here, and that is a decision rather
        // than a deferral. `core/sys/darwin/mach.vr` already binds these
        // kernel calls through an `@ffi("libSystem.B.dylib")` extern
        // block — the sanctioned macOS boundary — and the interpreter
        // runs that path through its ordinary FFI runtime, so the
        // capability EXISTS and works. A second implementation in Rust
        // here would duplicate a working one, and it would have to
        // settle a question neither tier answers today: the sub-opcodes
        // document a `Result<_, KernReturn>` return shape that Tier 0
        // and Tier 1 both ignore in favour of raw values.
        //
        // The AOT twin of this decision is the Mach arm of
        // `lower_ffi_extended` (verum_codegen, same task). Both tiers now
        // refuse the same instruction and name the same alternative, so a
        // program behaves the same way whichever tier runs it.
        //
        // Every arm still CONSUMES its operands before failing, exactly
        // as `LoadSymbol` / `GetLibrary` above do: the operand cursor
        // must end where the encoder said the instruction ends, whatever
        // the caller does with the error.
        // ==============================================================
        // =================================================================
        // CBGR Memory Operations (0xA0-0xA2) — tracked allocation for
        // Shared<T>, Heap<T>, List/Map internals, and any code path that
        // calls the stdlib `cbgr_alloc(size, align)` / `cbgr_dealloc`.
        //

        // In the Tier 0 interpreter we bypass the stdlib allocator
        // (allocator.vr -> os_mmap -> FFI mmap) entirely and allocate
        // through `cbgr_user_allocate` — the SAME header-model allocator
        // the public `cbgr_allocate` bridge (0xA5) uses — then register
        // the allocation in `state.cbgr_allocations` so that subsequent
        // CBGR validation ops (ChkRef, GetGeneration, etc.) see a live
        // allocation.
        //

        // T0451: this arm used to hand back the RAW `std::alloc` block
        // with NO `AllocationHeader` in front of it, and to register the
        // DATA address in `cbgr_allocations`.  Both halves were wrong.
        // Every other consumer of that set derives the header address as
        // `ptr - ALLOCATION_HEADER_SIZE` (see `handle_deref`,
        // `handle_chk_ref`, `validate_ref_bool`, the `generation` /
        // `epoch` / `is_valid` method intercepts), so a header recovered
        // from a `cbgr_alloc` pointer landed on unrelated bytes:
        // generation/epoch reads returned garbage and
        // `increment_generation` wrote through a header that was never
        // materialised.  Routing through `cbgr_user_allocate` gives ONE
        // allocation model in the interpreter: a real 32-byte header at
        // `user - 32`, the HEADER address tracked in `cbgr_allocations`,
        // and a self-describing `{base_offset, total}` reserved word that
        // lets `CbgrDealloc` actually free (see there).
        //

        // The result is a tuple `(ptr, generation, epoch)` matching the
        // shape of `AllocResult` in `core/mem/allocator.vr`. We package it
        // as a heap-allocated tuple object so pattern-matching
        // `Ok((ptr, gen, epoch))` continues to work unchanged in user
        // code.  The generation/epoch reported here are READ BACK from the
        // header just written, so the tuple and the header can never drift.
        // =================================================================
        // =================================================================
        // Flat TLS slot quartet (0x59-0x5C) — wraps the same
        // state.tls_get/tls_set storage the TlsGet/TlsSet OPCODES use, with
        // the shapes the stdlib declarations promise (Bool has, nil clear).
        // =================================================================
        // =================================================================
        // tls_get_base (0x5D) — an opaque, stable, non-null base pointer.
        // The interpreter has no real TLS block; the state address is the
        // honest opaque anchor.  (The old OpcodeWithMode(TlsGet, 0) route
        // returned the CONTENT of context slot 0.)
        // =================================================================
        // =================================================================
        // WaitGroup family (0xB6-0xBB) — delegates to the same handle-table
        // implementation the legacy name-dispatch arms use.
        // =================================================================
        // =================================================================
        // Raw byte/word leaves (0x53-0x58) — the table-authoritative route
        // for mem_raw's load/store over Int addresses (mirrors the legacy
        // name-dispatch arms in calls.rs, which remain as aliases).
        // =================================================================
        // TimeSleepMillis (0x76) — millisecond sleep; same (duration)-only
        // operand shape as TimeSleepNanos (0x73).
        // =================================================================
        // Allocator-internal realloc (0xA4) — the 4-arg
        // `cbgr_realloc(ptr, old_size, new_size, align)` form used by
        // `core/mem/allocator.vr`.  Mirrors the CbgrAlloc conventions:
        // fresh raw allocation, min(old, new) bytes copied, result
        // packaged as `Ok((ptr, generation, epoch))`.  OWNERSHIP CONTRACT
        // (T0463, matching the .vr semantic specification): once the copy
        // is safe the TRACKED old block is released; an untracked old
        // pointer keeps the historical leak-over-double-free policy —
        // never free memory this allocator does not own.
        //
        // HISTORY: this sub-op used to be EMITTED as 0x63 — which decodes
        // as PtrAdd — so every inline-sequence reallocation either
        // SIGSEGV'd (interpreter, operand mismatch) or silently computed
        // `ptr + old_size` (AOT).  See the SystemSubOpcode::CbgrRealloc
        // doc comment.
        // =================================================================
        // =================================================================
        // Public CBGR bridge (0xA5-0xA7) — the user-pointer API declared
        // in `core/intrinsics/runtime/cbgr.vr`.  The interpreter mirrors
        // the AOT runtime's 32-byte AllocationHeader model EXACTLY
        // (`verum_common::layout::ALLOCATION_HEADER_*`: size@0 u32,
        // alignment@4 u32, generation@8 u32, epoch@12 u16, type_id@16,
        // flags@20 u32, reserved@24) so `ChkRef`, `cbgr_get_generation`
        // and use-after-free flagging observe identical semantics on both
        // tiers.  The reserved word stores {base_offset:u32, total:u32}
        // making each allocation fully self-describing — deallocation
        // reconstructs the exact Layout with no side tables.
        // =================================================================
        // `cbgr_validate<T>(&T) -> Bool` — non-trapping validation.
        // ================================================================
        // Environment access (0x88-0x8A) — T0450.
        //
        // `core/base/env.vr`'s `get_env_impl` / `set_env_impl` /
        // `unset_env_impl` are `@intrinsic` bodies. When the call survives as
        // a call, `env_runtime::try_intercept_env_runtime` catches it by
        // name; when the body is INLINED it lowers to these sub-ops instead,
        // and the missing arms made that path hard-error at Tier-0 through
        // the catch-all below (the AOT tier has always implemented them).
        //
        // Both paths funnel through the same `env_runtime` authority, so the
        // `std::env` call, the permission gate and the Maybe/Result shapes
        // are defined once.
        //
        // Wire: [dst][name] for get/unset, [dst][name][value] for set, with
        // the `&[Byte]` arguments decoded the same way the name intercept
        // decodes them.
        // Unimplemented sub-opcodes
        _ => Err(InterpreterError::NotImplemented {
            feature: "ffi_extended sub-opcode",
            opcode: None,
        }),
    }
}

// ==============================================================
// Address extraction for the pointer-arithmetic family
// ==============================================================

/// Raw addresses legitimately arrive EITHER pointer-tagged
/// (`Value::from_ptr` — heap views, `as_mut_ptr` results) OR int-tagged
/// (`cbgr_allocate` bridge addresses, `as *const T` casts of integer
/// expressions, mem_raw `Int` pointers).  The atomic handlers already use
/// this dual pattern (#37); pre-fix the `PtrAdd`/`PtrSub`/`PtrDiff`/
/// `PtrIsNull` family used `as_ptr()` alone, which decodes an int-tagged
/// address as NULL — so `ptr_add(p, 1)` on a cast pointer produced address
/// 8 and every downstream atomic/deref through it null-faulted.
pub(in crate::interpreter::dispatch_table) fn value_as_addr(v: Value) -> usize {
    if v.is_regular_ptr() {
        v.as_ptr::<u8>() as usize
    } else if v.is_int() {
        v.as_i64() as usize
    } else {
        0
    }
}

// ==============================================================
// Public CBGR bridge helpers (header-model allocation)
// ==============================================================

pub(super) use crate::allocation_result::{AllocatingOperation, AllocationFailure};

pub(super) fn make_alloc_err(
    state: &mut InterpreterState,
    operation: AllocatingOperation<'_>,
    error: AllocationFailure,
    field_value: i64,
) -> InterpreterResult<Value> {
    let (owner, tag) = crate::allocation_result::error_variant(&state.module, operation, error)
        .map_err(|reason| InterpreterError::InvalidOperand { message: reason.to_string() })?;
    let payload = super::method_dispatch::alloc_variant_with_payload(
        state,
        owner,
        tag,
        Value::from_i64(field_value),
    )?;
    super::method_dispatch::make_result_variant(
        state,
        verum_common::well_known_types::result_error_tag(),
        payload,
    )
}

#[cfg(test)]
#[path = "../../../../tests/unit/allocator_error_contract.rs"]
mod allocator_error_contract;

/// Allocate `size` bytes prefixed by a 32-byte AllocationHeader, honouring
/// `align` (power-of-two, ≤ 4096) for the USER pointer.  Returns the user
/// address or 0.  Mirrors the AOT `verum_cbgr_allocate` model; the header's
/// reserved word stores `{base_offset: u32, total: u32}` so every block is
/// self-describing — dealloc/realloc reconstruct the exact Layout with no
/// side tables (this is also what lets the interpreter FREE bridge memory
/// instead of the leak-over-double-free policy the internal CbgrDealloc op
/// is forced into).
pub(super) fn cbgr_user_allocate(state: &mut InterpreterState, raw_size: i64, raw_align: i64) -> i64 {
    use verum_common::layout as l;
    const MAX_ALLOC: i64 = verum_common::layout::MAX_ALLOCATION_SIZE as i64;
    let hdr = l::ALLOCATION_HEADER_SIZE as usize;
    if raw_size <= 0 || raw_size > MAX_ALLOC || raw_align < 0 || raw_align > 4096 {
        return 0;
    }
    let size = raw_size as usize;
    let align = (raw_align.max(1) as usize).next_power_of_two().max(8);
    // Slack budget so the user pointer can be re-aligned past the header.
    let total = size + hdr + align;
    let layout = match std::alloc::Layout::from_size_align(total, 8) {
        Ok(layout) => layout,
        Err(_) => return 0,
    };
    let Some(generation) = state.try_next_cbgr_generation() else {
        return 0;
    };
    // SAFETY: total is non-zero and the alignment is valid by construction.
    // Zero-initialised so uninitialised reads behave deterministically under
    // the interpreter (AOT inherits its runtime allocator's behaviour).
    let base = unsafe { std::alloc::alloc_zeroed(layout) };
    if base.is_null() {
        return 0;
    }
    let base_addr = base as usize;
    let user = (base_addr + hdr + align - 1) & !(align - 1);
    let header_addr = user - hdr;
    // SAFETY: `[header_addr, user + size)` lies inside `[base, base + total)`
    // by construction of the slack budget above.
    unsafe {
        *((header_addr + l::ALLOCATION_HEADER_SIZE_OFFSET as usize) as *mut u32) = size as u32;
        *((header_addr + l::ALLOCATION_HEADER_ALIGNMENT_OFFSET as usize) as *mut u16) =
            align as u16;
        *((header_addr + l::ALLOCATION_HEADER_BASE_OFFSET_OFFSET as usize) as *mut u16) =
            (header_addr - base_addr) as u16;
        *((header_addr + l::ALLOCATION_HEADER_GENERATION_OFFSET as usize) as *mut u32) = generation;
        *((header_addr + l::ALLOCATION_HEADER_EPOCH_OFFSET as usize) as *mut u16) =
            state.heap.current_epoch();
        *((header_addr + l::ALLOCATION_HEADER_CAPABILITIES_OFFSET as usize) as *mut u16) =
            verum_common::cbgr::caps::ALL as u16;
        *((header_addr + l::ALLOCATION_HEADER_FLAGS_OFFSET as usize) as *mut u32) = 0;
        *((header_addr + l::ALLOCATION_HEADER_REF_COUNT_OFFSET as usize) as *mut u32) = 1;
        *((header_addr + l::ALLOCATION_HEADER_TOTAL_OFFSET as usize) as *mut u32) =
            total as u32;
    }
    state.cbgr_allocations.insert(header_addr);
    // T0108 — record the payload extent alongside the header entry.  This
    // is the ONLY place a header-model bridge block comes into existence,
    // so indexing here (and dropping it in `cbgr_user_deallocate`) keeps
    // `cbgr_bridge_extents` in lockstep with `cbgr_allocations`.
    state.cbgr_bridge_extents.insert(user, size);
    user as i64
}

/// T0451 kill-switch.  `VERUM_CBGR_LEGACY_ALLOC=1` restores the
/// pre-T0451 behaviour of the internal CBGR allocation family
/// bit-for-bit: a raw `std::alloc` block with NO `AllocationHeader`, the
/// DATA address (not the header address) registered in
/// `cbgr_allocations`, and an unconditional leak on dealloc.
///
/// This exists so a regression can be attributed to this change with ONE
/// binary — run the suite twice, once with the switch — rather than
/// requiring a second build of the unmodified tree.  Read once and cached;
/// the header model is the default.
pub(super) fn cbgr_legacy_alloc() -> bool {
    static LEGACY: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *LEGACY.get_or_init(|| {
        crate::interpreter::env_flags::get(crate::interpreter::env_flags::Flag::CbgrLegacyAlloc) == Some("1")
    })
}

/// Pre-T0451 raw allocation, retained solely as the kill-switch path (see
/// [`cbgr_legacy_alloc`]).  Returns the user address or 0.
pub(super) fn cbgr_legacy_allocate(
    state: &mut InterpreterState,
    raw_size: i64,
    raw_align: i64,
    zeroed: bool,
) -> i64 {
    let size = raw_size as usize;
    let align: usize = (raw_align as usize).next_power_of_two().max(8);
    let layout = match std::alloc::Layout::from_size_align(size, align)
        .or_else(|_| std::alloc::Layout::from_size_align(size, 8))
    {
        Ok(layout) => layout,
        Err(_) => return 0,
    };
    // SAFETY: layout has non-zero size and valid alignment by construction.
    let ptr = unsafe {
        if zeroed {
            std::alloc::alloc_zeroed(layout)
        } else {
            std::alloc::alloc(layout)
        }
    };
    if ptr.is_null() {
        return 0;
    }
    state.cbgr_allocations.insert(ptr as usize);
    ptr as i64
}

/// Read back the `(generation, epoch)` pair a `cbgr_user_allocate` block
/// actually carries, from the header at `user - ALLOCATION_HEADER_SIZE`.
///
/// Callers that report an allocation's generation/epoch to Verum code use
/// this instead of re-deriving the values they *believe* were written, so
/// the reported pair and the in-memory header cannot drift (T0451).  Field
/// offsets come from `verum_common::layout` — the same constants every
/// other header consumer reads — never magic numbers.
pub(super) fn cbgr_header_generation_epoch(user: i64) -> (i64, i64) {
    use verum_common::layout as l;
    let header_addr = user as usize - l::ALLOCATION_HEADER_SIZE as usize;
    // SAFETY: `user` is a pointer just returned by `cbgr_user_allocate`,
    // which wrote both fields into the header immediately below it.
    unsafe {
        let generation =
            *((header_addr + l::ALLOCATION_HEADER_GENERATION_OFFSET as usize) as *const u32);
        let epoch = *((header_addr + l::ALLOCATION_HEADER_EPOCH_OFFSET as usize) as *const u16);
        (generation as i64, epoch as i64)
    }
}

/// Retire new generation-checked access without releasing allocator ownership.
/// The header and bridge extent remain tracked until `cbgr_user_deallocate`
/// runs after all active hazard guards have released, while `generation = 0`
/// (SeqCst) immediately rejects any new `cbgr_validate_ref` or non-drop Heap
/// slot operation (T4534).
pub(super) fn cbgr_user_invalidate(state: &mut InterpreterState, user: i64) -> Option<usize> {
    use std::sync::atomic::{AtomicU32, Ordering};
    use verum_common::layout as l;
    let hdr = l::ALLOCATION_HEADER_SIZE as usize;
    if user <= 0 || (user as usize) < hdr {
        return None;
    }
    let header_addr = user as usize - hdr;
    if !state.cbgr_allocations.contains(&header_addr) {
        return None;
    }
    // SAFETY: exact allocator membership proves a live, aligned header. This
    // operation holds exclusive interpreter state through all retirement steps.
    unsafe {
        (&*((header_addr + l::ALLOCATION_HEADER_GENERATION_OFFSET as usize) as *const AtomicU32))
            .store(verum_common::cbgr::GEN_UNALLOCATED, Ordering::SeqCst);
    }
    // Raw projection tickets carry no generation snapshot. Retire them now
    // while retaining physical storage for outstanding guards and drop.
    state.heap.revoke_projections(user as usize);
    Some(header_addr)
}

/// Read the current `(generation, epoch)` of a live bridge allocation header,
/// or `None` if `user` is not a tracked CBGR bridge allocation.
pub(super) fn cbgr_user_header_generation(state: &InterpreterState, user: i64) -> Option<(u32, u16)> {
    use std::sync::atomic::{AtomicU32, Ordering};
    use verum_common::layout as l;
    let hdr = l::ALLOCATION_HEADER_SIZE as usize;
    if user <= 0 || (user as usize) < hdr {
        return None;
    }
    let header_addr = user as usize - hdr;
    if !state.cbgr_allocations.contains(&header_addr) {
        return None;
    }
    // SAFETY: live allocator membership proves a valid, aligned 32-byte header.
    unsafe {
        let generation = (&*((header_addr + l::ALLOCATION_HEADER_GENERATION_OFFSET as usize)
            as *const AtomicU32))
            .load(Ordering::Acquire);
        let epoch = *((header_addr + l::ALLOCATION_HEADER_EPOCH_OFFSET as usize) as *const u16);
        Some((generation, epoch))
    }
}

/// Free a `cbgr_user_allocate` block. Defensive no-op on unknown pointers and
/// double-free; retirement revokes access before allocator ownership is removed.
pub(super) fn cbgr_user_deallocate(state: &mut InterpreterState, user: i64) {
    use verum_common::layout as l;
    let Some(header_addr) = cbgr_user_invalidate(state, user) else {
        return;
    };
    state.cbgr_allocations.remove(&header_addr);
    state.heap_cell_elements.remove(&(user as usize));
    state.source_heap_slots.remove(&(user as usize));
    state.cbgr_bridge_extents.remove(&(user as usize));
    state.cbgr_mutable_ptrs.remove(&(user as usize));
    state.cbgr_ref_creation_epoch.remove(&(user as usize));
    // SAFETY: liveness gated by the tracked-set removal above; the header
    // fields were written by `cbgr_user_allocate`.
    unsafe {
        let flags_ptr = (header_addr + l::ALLOCATION_HEADER_FLAGS_OFFSET as usize) as *mut u32;
        *flags_ptr |= verum_common::cbgr::flags::FREED;
        let base_offset = *((header_addr + l::ALLOCATION_HEADER_BASE_OFFSET_OFFSET as usize)
            as *const u16) as usize;
        let total = *((header_addr + l::ALLOCATION_HEADER_TOTAL_OFFSET as usize)
            as *const u32) as usize;
        if total > 0 && base_offset <= header_addr {
            let base = (header_addr - base_offset) as *mut u8;
            if let Ok(layout) = std::alloc::Layout::from_size_align(total, 8) {
                std::alloc::dealloc(base, layout);
            }
        }
    }
}

/// A resize must copy the complete owning slot from its live base. Shared
/// storage includes the two count words even when only weak owners remain.
pub(super) fn can_relocate_heap_slot(state: &InterpreterState, old: usize, copied: i64) -> bool {
    use crate::interpreter::state::SourceHeapSlot;
    let Some((base, length)) = super::cbgr::bridge_extent(state, old) else {
        return !state.source_heap_slots.contains_key(&old);
    };
    let Some(slot) = state.source_heap_slots.get(&base) else { return true };
    if base != old { return false; }
    let Ok(copied) = usize::try_from(copied) else { return false };
    if copied > length { return false; }
    match slot {
        SourceHeapSlot::Shared(_) => {
            copied >= (crate::shared_payload::VALUE_SLOT + 1) * size_of::<Value>()
        }
        SourceHeapSlot::Heap(None) => true,
        SourceHeapSlot::Heap(Some(element)) => {
            crate::type_layout::query(&state.module, element, crate::instruction::LayoutProperty::Size)
                .is_some_and(|bytes| copied as u64 >= bytes.max(size_of::<Value>() as u64))
        }
    }
}

pub(super) fn relocate_heap_slot(state: &mut InterpreterState, old: usize, new: usize) {
    if let Some(slot) = state.source_heap_slots.remove(&old) {
        state.source_heap_slots.insert(new, slot);
    }
}

/// A failed resize leaves the original allocation and its element live.
pub(super) fn cbgr_user_realloc(state: &mut InterpreterState, user: i64, new_size: i64) -> i64 {
    use verum_common::layout as l;
    let hdr = l::ALLOCATION_HEADER_SIZE as usize;
    if user <= 0 || new_size <= 0 || (user as usize) < hdr {
        return 0;
    }
    let user_addr = user as usize;
    let header_addr = user_addr - hdr;
    if !state.cbgr_allocations.contains(&header_addr) {
        return 0;
    }
    // SAFETY: header liveness established via cbgr_allocations.
    let (old_size, align) = unsafe {
        (
            *((header_addr + l::ALLOCATION_HEADER_SIZE_OFFSET as usize) as *const u32) as i64,
            *((header_addr + l::ALLOCATION_HEADER_ALIGNMENT_OFFSET as usize) as *const u16) as i64,
        )
    };
    if !can_relocate_heap_slot(state, user_addr, old_size.min(new_size)) { return 0; }
    let new_user = cbgr_user_allocate(state, new_size, align);
    if new_user == 0 {
        return 0;
    }
    let copy = old_size.min(new_size) as usize;
    if copy > 0 {
        // SAFETY: both blocks are live; the length is bounded by both sizes.
        unsafe {
            std::ptr::copy_nonoverlapping(
                user_addr as *const u8,
                new_user as usize as *mut u8,
                copy,
            );
        }
    }
    relocate_heap_slot(state, user_addr, new_user as usize);
    cbgr_user_deallocate(state, user);
    new_user
}

// ==============================================================
// System Call Helper Functions
// ==============================================================

/// Extract MemProt flags from a struct object.
/// MemProt layout: ObjectHeader + [read: Bool, write: Bool, exec: Bool]
///
/// On Unix, returns POSIX PROT_* flags. On other platforms, returns a
/// platform-neutral bitmask (read=1, write=2, exec=4) that callers
/// translate to platform-specific constants.
pub(in super::super) fn extract_memprot_flags(_state: &InterpreterState, val: Value) -> i32 {
    // Platform-neutral protection flag constants (match POSIX values)
    const PROT_READ: i32 = 1;
    const PROT_WRITE: i32 = 2;
    const PROT_EXEC: i32 = 4;

    let mut flags: i32 = 0;
    if val.is_regular_ptr() {
        let ptr = val.as_ptr::<u8>();
        if let Some(header) = unsafe { super::super::super::heap::ObjectHeader::try_from_ptr(ptr) }
        {
            let header_size = super::super::super::heap::OBJECT_HEADER_SIZE;
            let val_size = std::mem::size_of::<Value>();
            let slot_count = header.size as usize / val_size;

            // Scan for Bool fields in declaration order.
            // MemProt fields: read, write, exec (all Bool, interned consecutively).
            // Fields are stored at their globally-interned indices, so we scan all slots.
            let flag_map: &[i32] = &[PROT_READ, PROT_WRITE, PROT_EXEC];
            let mut bool_idx = 0;
            for i in 0..slot_count {
                // SAFETY: `i < slot_count`, and `slot_count = header.size /
                // val_size`, so `header_size + i * val_size < header_size +
                // header.size`. That lies within the allocation. The Value
                // is aligned (Value = 8 bytes, matches its own alignment).
                let field_val = unsafe { *(ptr.add(header_size + i * val_size) as *const Value) };
                if field_val.is_bool() {
                    if bool_idx < flag_map.len() && field_val.as_bool() {
                        flags |= flag_map[bool_idx];
                    }
                    bool_idx += 1;
                }
            }
        }
    } else if let Some(raw) = val.try_as_i64() {
        // Scalar: treat as raw int flags
        flags = raw as i32;
    }
    flags
}

/// Extract MapFlags flags from a struct object.
/// MapFlags layout: ObjectHeader + [shared: Bool, is_private: Bool, anonymous: Bool, fixed: Bool]
///
/// Returns platform-neutral bitmask flags. On Unix, these match POSIX MAP_*
/// constants. Callers on other platforms translate as needed.
pub(in super::super) fn extract_mapflags(_state: &InterpreterState, val: Value) -> i32 {
    // Platform-neutral map flag constants (match POSIX values on Linux)
    const MAP_SHARED: i32 = 0x01;
    const MAP_PRIVATE: i32 = 0x02;
    #[cfg(target_os = "linux")]
    const MAP_ANON: i32 = 0x20;
    #[cfg(target_os = "macos")]
    const MAP_ANON: i32 = 0x1000;
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    const MAP_ANON: i32 = 0x20; // Default to Linux value
    const MAP_FIXED: i32 = 0x10;

    let mut flags: i32 = 0;
    if val.is_regular_ptr() {
        let ptr = val.as_ptr::<u8>();
        if let Some(header) = unsafe { super::super::super::heap::ObjectHeader::try_from_ptr(ptr) }
        {
            let header_size = super::super::super::heap::OBJECT_HEADER_SIZE;
            let val_size = std::mem::size_of::<Value>();
            let slot_count = header.size as usize / val_size;

            // Scan for Bool fields in declaration order.
            // MapFlags fields: shared, is_private, anonymous, fixed (all Bool).
            let flag_map: &[i32] = &[MAP_SHARED, MAP_PRIVATE, MAP_ANON, MAP_FIXED];
            let mut bool_idx = 0;
            for i in 0..slot_count {
                // SAFETY: See extract_memprot_flags — in bounds, aligned.
                let field_val = unsafe { *(ptr.add(header_size + i * val_size) as *const Value) };
                if field_val.is_bool() {
                    if bool_idx < flag_map.len() && field_val.as_bool() {
                        flags |= flag_map[bool_idx];
                    }
                    bool_idx += 1;
                }
            }
        }
    } else if let Some(raw) = val.try_as_i64() {
        // Scalar: treat as raw int flags
        flags = raw as i32;
    }
    flags
}

/// Extract file descriptor integer from a FileDesc newtype or variant.
/// FileDesc is a newtype (Int) — may be stored as a variant with tag or directly as Int.
pub(in super::super) fn extract_filedesc(state: &InterpreterState, val: Value) -> i32 {
    let _ = state;
    if val.is_regular_ptr() {
        let ptr = val.as_ptr::<u8>();
        if let Some(header) = unsafe { super::super::super::heap::ObjectHeader::try_from_ptr(ptr) }
        {
            let header_size = super::super::super::heap::OBJECT_HEADER_SIZE;
            // Check if synthetic-id variant — see
            // `verum_common::layout::is_synthetic_variant_type_id`.
            if verum_common::layout::is_synthetic_variant_type_id(header.type_id.0) {
                // Variant: extract payload[0]
                let payload_offset = header_size + 8; // skip tag + padding
                if header.size as usize >= 8 + std::mem::size_of::<Value>() {
                    let inner = unsafe { *(ptr.add(payload_offset) as *const Value) };
                    return inner.try_as_i64().unwrap_or(-1) as i32;
                }
            }
            if header.size as usize >= std::mem::size_of::<Value>() {
                // Record: field 0 is the inner Int
                let inner = unsafe { *(ptr.add(header_size) as *const Value) };
                return inner.try_as_i64().unwrap_or(-1) as i32;
            }
        }
    }
    // Scalar int
    val.as_i64() as i32
}

#[cfg(feature = "ffi")]
/// Apply error protocol checking to an FFI return value.
///
/// Mirrors the LLVM lowering's `emit_ffi_error_protocol_check` for differential
/// correctness between interpreter (Tier 0) and AOT (Tier 1).
///
/// Convention: for protocols that detect errors, the return value is negated errno
/// (negative i64) on error, or the raw return value on success.
fn apply_error_protocol(
    state: &mut InterpreterState,
    sym: &crate::module::FfiSymbol,
    ret_value: Value,
) -> InterpreterResult<Value> {
    use crate::module::ErrorProtocol;

    match sym.error_protocol {
        ErrorProtocol::None | ErrorProtocol::Exception | ErrorProtocol::_ReservedOutError => {
            Ok(ret_value)
        }

        ErrorProtocol::NegOneErrno => {
            let ret_i64 = ret_value.as_i64();
            if ret_i64 == -1 {
                let errno = read_errno(state);
                Ok(Value::from_i64(-(errno as i64)))
            } else {
                Ok(ret_value)
            }
        }

        ErrorProtocol::NullErrno => {
            let ptr = ret_value.as_i64();
            if ptr == 0 {
                let errno = read_errno(state);
                Ok(Value::from_i64(-(errno as i64)))
            } else {
                Ok(ret_value)
            }
        }

        ErrorProtocol::ZeroSuccess => {
            let ret_i64 = ret_value.as_i64();
            if ret_i64 != 0 {
                Ok(Value::from_i64(-ret_i64))
            } else {
                Ok(Value::from_i64(0))
            }
        }

        ErrorProtocol::HResult => {
            let ret_i64 = ret_value.as_i64();
            if ret_i64 < 0 {
                Ok(Value::from_i64(ret_i64))
            } else {
                Ok(Value::from_i64(0))
            }
        }

        ErrorProtocol::ReturnCodePattern => {
            let ret_i64 = ret_value.as_i64();
            if ret_i64 == sym.error_sentinel {
                let errno = read_errno(state);
                Ok(Value::from_i64(-(errno as i64)))
            } else {
                Ok(ret_value)
            }
        }

        ErrorProtocol::SentinelWithErrno => {
            let ptr = ret_value.as_i64();
            if ptr == sym.error_sentinel {
                let errno = read_errno(state);
                Ok(Value::from_i64(-(errno as i64)))
            } else {
                Ok(ret_value)
            }
        }
    }
}

#[cfg(feature = "ffi")]
/// Read errno from the FFI runtime.
#[inline]
fn read_errno(state: &mut InterpreterState) -> i32 {
    match state.get_or_create_ffi_runtime() {
        Ok(rt) => rt.get_errno(),
        Err(_) => 0,
    }
}

/// Construct a Result::Err(OSError { code, message }) variant.
/// Result::Err has tag=1, field_count=1 (the OSError).
/// OSError is a record with fields: code: Int, message: Text.
pub(in super::super) fn make_oserror_variant(
    state: &mut InterpreterState,
    errno: i32,
) -> InterpreterResult<Value> {
    let msg = errno_to_string(errno);
    make_oserror_variant_with_msg(state, errno, &msg)
}

/// Construct a Result::Err(OSError { code, message }) variant with custom message.
pub(in super::super) fn make_oserror_variant_with_msg(
    state: &mut InterpreterState,
    code: i32,
    msg: &str,
) -> InterpreterResult<Value> {
    use crate::types::TypeId;

    // Create the message string value first (before borrowing heap in alloc_with_init)
    let msg_val = if let Some(small) = Value::from_small_string(msg) {
        small
    } else {
        // Canonical heap Text record (ARCH-P5 final leg).
        let str_obj = state.heap.alloc_text(msg.as_bytes())?;
        state.record_allocation();
        Value::from_ptr(str_obj.as_ptr() as *mut u8)
    };

    let code_val = Value::from_i64(code as i64);

    // Allocate the OSError record: { code: Int, message: Text }
    // Resolve the module's declared `core.sys.common.OSError` TypeId so
    // `DropTyped` nominal-owner validation succeeds when the error drops.
    let os_error_tid = super::heap_helpers::lookup_type_id_by_name(state, "core.sys.common.OSError")
        .or_else(|| super::heap_helpers::lookup_type_id_by_name(state, "OSError"))
        .unwrap_or(TypeId(TypeId::FIRST_USER + 100));
    let os_error_size = 2 * std::mem::size_of::<Value>(); // 2 fields
    let os_error_obj = state.heap.alloc_with_init(
        os_error_tid,
        os_error_size,
        |data| {
            let ptr = data.as_mut_ptr();
            // SAFETY: `data` is a `&mut [u8]` of exactly `os_error_size`
            // bytes (2 * sizeof(Value)) provided by `alloc_with_init`; two
            // Value writes of 8 bytes each fit in-bounds and are aligned
            // (the heap returns 8-byte-aligned data).
            unsafe {
                // Field 0: code (Int)
                std::ptr::write(ptr as *mut Value, code_val);
                // Field 1: message (Text)
                std::ptr::write((ptr as *mut Value).add(1), msg_val);
            }
        },
    )?;
    state.record_allocation();

    // Wrap into `Result::Err(os_error_obj)` via the canonical Result
    // builder — tag drawn from `RESULT_VARIANT_LAYOUT`, layout
    // bit-equivalent to `MakeVariant` so user `let Err(e) = …` works.
    super::method_dispatch::make_result_variant(
        state,
        verum_common::well_known_types::result_error_tag(),
        Value::from_ptr(os_error_obj.as_ptr()),
    )
}

/// Construct a Result::Ok(ptr_value) variant for mmap.
pub(in super::super) fn make_result_ok_ptr(
    state: &mut InterpreterState,
    ptr_val: i64,
) -> InterpreterResult<Value> {
    super::method_dispatch::make_result_variant(
        state,
        verum_common::well_known_types::result_success_tag(),
        Value::from_i64(ptr_val),
    )
}

/// Construct a `Result::Ok(())` variant.
///
/// Anchored to `TypeId::RESULT` with 1 payload slot (`Value::unit()`) so the
/// allocated extent matches `Result<T, E>`'s declared `Ok(T)` layout for both
/// `DropTyped` extent verification and `Display` rendering.
pub(in super::super) fn make_result_ok_unit(
    state: &mut InterpreterState,
) -> InterpreterResult<Value> {
    super::method_dispatch::make_result_variant(
        state,
        verum_common::well_known_types::result_success_tag(),
        Value::unit(),
    )
}

/// Convert errno to a human-readable string.
pub(in super::super) fn errno_to_string(errno: i32) -> String {
    #[cfg(unix)]
    {
        // SAFETY: `strerror` returns either a null pointer or a pointer to a
        // static (or thread-local) NUL-terminated string owned by libc. The
        // returned pointer is valid until the next call to `strerror` on the
        // same thread, which cannot happen before the `CStr::from_ptr` read
        // below.
        let cstr = unsafe { libc::strerror(errno) };
        if cstr.is_null() {
            format!("errno {}", errno)
        } else {
            // SAFETY: Null was checked immediately above; libc guarantees the
            // pointer is a NUL-terminated C string valid for reads on this
            // thread. `to_string_lossy().into_owned()` immediately copies the
            // bytes, so the string is owned before libc can reuse the buffer.
            let c_str = unsafe { std::ffi::CStr::from_ptr(cstr) };
            c_str.to_string_lossy().into_owned()
        }
    }
    #[cfg(not(unix))]
    {
        // On Windows and other platforms, provide a generic message
        // since strerror is not available from libc.
        format!("OS error {}", errno)
    }
}

/// Get the current platform errno/last-error code.
#[inline]
pub(super) fn get_platform_errno() -> i32 {
    #[cfg(unix)]
    {
        // Use std::io::Error::last_os_error() which is cross-platform within Unix
        std::io::Error::last_os_error().raw_os_error().unwrap_or(0)
    }
    #[cfg(windows)]
    {
        // SAFETY: GetLastError is always safe to call.
        unsafe { windows_sys::Win32::Foundation::GetLastError() as i32 }
    }
    #[cfg(not(any(unix, windows)))]
    {
        0
    }
}

/// Convert platform-neutral MemProt flags (read=1, write=2, exec=4) to
/// Windows page protection constants.
#[cfg(windows)]
// Visible to the sibling handler modules, like `extract_memprot_flags`
// beside it: `sys_extended`'s mmap path is the only caller and it lives
// one module over. Declared private, it broke BOTH Windows targets of
// the rolling dev release with E0425 and nothing else noticed, because
// no other platform compiles this item.
pub(in super::super) fn memprot_to_win_protect(prot_flags: i32) -> u32 {
    let read = prot_flags & 1 != 0;
    let write = prot_flags & 2 != 0;
    let exec = prot_flags & 4 != 0;
    match (read, write, exec) {
        (_, _, true) if write => 0x40, // PAGE_EXECUTE_READWRITE
        (_, _, true) => 0x20,          // PAGE_EXECUTE_READ
        (_, true, _) => 0x04,          // PAGE_READWRITE
        (true, _, _) => 0x02,          // PAGE_READONLY
        _ => 0x01,                     // PAGE_NOACCESS
    }
}

/// Interpreter workers share VBC futexes by the address supplied in the instruction.
/// This process-wide table contains only registrations that can still receive a wake.
pub(super) mod futex_park {
    use crate::value::Value;
    use std::ptr;
    use std::sync::atomic::{AtomicBool, AtomicI32, AtomicU64, Ordering};
    use std::sync::{Condvar, LazyLock, Mutex};
    use std::time::Duration;
    use verum_common::{List, Map, Shared};

    #[derive(Default)]
    struct Waiter {
        signal: Condvar,
        // The queue mutex orders all reads and writes of this flag.
        woken: AtomicBool,
    }

    // Two lists form a FIFO with amortized constant-time removal at its head.
    #[derive(Default)]
    struct WaitQueue {
        incoming: List<Shared<Waiter>>,
        outgoing: List<Shared<Waiter>>,
    }

    impl WaitQueue {
        fn pop_front(&mut self) -> Option<Shared<Waiter>> {
            if self.outgoing.is_empty() {
                std::mem::swap(&mut self.incoming, &mut self.outgoing);
                self.outgoing.reverse();
            }
            self.outgoing.pop()
        }

        fn remove(&mut self, waiter: &Waiter) {
            self.incoming.retain(|entry| !ptr::eq(&**entry, waiter));
            self.outgoing.retain(|entry| !ptr::eq(&**entry, waiter));
        }

        fn is_empty(&self) -> bool {
            self.incoming.is_empty() && self.outgoing.is_empty()
        }
    }

    static QUEUES: LazyLock<Mutex<Map<usize, WaitQueue>>> =
        LazyLock::new(|| Mutex::new(Map::new()));

    /// A native word and a boxed integer can name the same logical operand
    /// through different storage representations. The queue key is its live address.
    #[derive(Clone, Copy)]
    pub enum Word {
        Native(*const i32),
        ValueSlot(*const u64),
    }

    impl Word {
        fn address(self) -> usize {
            match self {
                Self::Native(address) => address as usize,
                Self::ValueSlot(address) => address as usize,
            }
        }

        fn load(self) -> Option<i32> {
            match self {
                Self::Native(address) if !address.is_null() && address.is_aligned() => {
                    // SAFETY: the raw futex operand designates a live atomic word.
                    Some(unsafe { &*address.cast::<AtomicI32>() }.load(Ordering::Acquire))
                }
                Self::ValueSlot(address) if !address.is_null() && address.is_aligned() => {
                    // SAFETY: projection_storage validated the owner's live Value slot
                    // and its read capability. Only the pre-park comparison reads it.
                    let bits = unsafe { &*address.cast::<AtomicU64>() }.load(Ordering::Acquire);
                    let value = Value::from_bits(bits);
                    (value.is_inline_int() || value.is_boxed_int()).then(|| value.as_i64() as i32)
                }
                _ => None,
            }
        }
    }

    /// Return 0 for a wake, -EAGAIN on mismatch, or -ETIMEDOUT on expiry.
    /// A nonpositive timeout has no deadline in the interpreter ABI.
    pub fn wait(word: Word, expected: i32, timeout_ns: i64) -> i64 {
        let key = word.address();
        let mut queues = QUEUES.lock().expect("futex queue poisoned");
        // Wake acquires this same mutex, so it cannot intervene between the
        // expected-value check and publication of the waiter.
        let Some(actual) = word.load() else { return -22 };
        if actual != expected {
            return -11;
        }
        let waiter = Shared::new(Waiter::default());
        queues.entry(key).or_default().incoming.push(waiter.clone());
        let waiting = |_: &mut Map<usize, WaitQueue>| !waiter.woken.load(Ordering::Relaxed);
        if timeout_ns <= 0 {
            drop(
                waiter
                    .signal
                    .wait_while(queues, waiting)
                    .expect("futex queue poisoned"),
            );
            return 0;
        }
        let (mut queues, _) = waiter
            .signal
            .wait_timeout_while(queues, Duration::from_nanos(timeout_ns as u64), waiting)
            .expect("futex queue poisoned");
        if waiter.woken.load(Ordering::Relaxed) {
            return 0;
        }
        // Timeout won under the queue mutex. Later wakes cannot select this waiter.
        let queue = queues.get_mut(&key).expect("registered futex waiter");
        queue.remove(&waiter);
        if queue.is_empty() {
            queues.remove(&key);
        }
        -110
    }

    /// Select at most `count` current waiters and return exactly how many were selected.
    pub fn wake(word: Word, count: i64) -> i64 {
        let key = word.address();
        if key == 0 || count <= 0 {
            return 0;
        }
        let mut queues = QUEUES.lock().expect("futex queue poisoned");
        let Some(queue) = queues.get_mut(&key) else {
            return 0;
        };
        let mut woken = 0;
        while woken < count {
            let Some(waiter) = queue.pop_front() else {
                break;
            };
            waiter.woken.store(true, Ordering::Relaxed);
            waiter.signal.notify_one();
            woken += 1;
        }
        if queue.is_empty() {
            queues.remove(&key);
        }
        woken
    }
}
