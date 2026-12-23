//! `Opcode::SysExtended` — the sys family's honest home (T0852).
//! These arms lived in `ffi_extended.rs` as `SystemSubOpcode` squatters;
//! the operations have nothing to do with FFI.
//!
//! Wire: standard extended envelope via `dispatch_enveloped`.

use super::super::DispatchResult;
use super::super::super::error::InterpreterResult;
use super::super::super::state::InterpreterState;
use super::bytecode_io::read_reg;
use super::envelope::dispatch_enveloped;
use crate::instruction::{Opcode, SysSubOpcode};
use super::ffi_extended::{extract_filedesc, extract_mapflags, extract_memprot_flags, get_platform_errno, make_oserror_variant, make_oserror_variant_with_msg, make_result_ok_ptr, make_result_ok_unit};
// Windows-only: the item itself is `#[cfg(windows)]`, so the import
// must carry the same gate or every other target fails to resolve it.
#[cfg(windows)]
use super::ffi_extended::memprot_to_win_protect;
use crate::interpreter::error::InterpreterError;
use crate::value::Value;

pub(in super::super) fn handle_sys_extended(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    dispatch_enveloped(state, sys_extended_body)
}

fn sys_extended_body(
    state: &mut InterpreterState,
    sub_op_byte: u8,
) -> InterpreterResult<DispatchResult> {
    match SysSubOpcode::from_byte(sub_op_byte) {
        Some(op @ (SysSubOpcode::IoWaitReadable | SysSubOpcode::IoWaitWritable)) => {
            let pc = state.pc() as usize;
            let invalid = |message: &str| InterpreterError::InvalidBytecode {
                pc,
                message: message.to_string(),
            };
            if state.module.header.version_minor < crate::format::IO_READINESS_VERSION {
                return Err(invalid("descriptor waits require VBC 2.146"));
            }
            let [dst, fd, timeout] = super::bytecode_io::read_operand(state, |bytes, cursor| {
                let registers = crate::encoding::decode_io_wait_operands(&bytes[*cursor..])?;
                *cursor = bytes.len();
                Ok(registers)
            })?;
            let frame = state.call_stack.current().ok_or_else(|| invalid("missing descriptor wait frame"))?;
            let function = state.module.get_function(frame.function)
                .ok_or_else(|| invalid("missing descriptor wait function"))?;
            if [dst, fd, timeout].iter().any(|reg| reg.0 >= function.register_count) {
                return Err(invalid("invalid descriptor wait operands"));
            }
            let read_int = |reg| {
                state.get_reg(reg).try_as_i64().ok_or(InterpreterError::TypeMismatch {
                    expected: "Int", got: "non-Int", operation: "descriptor wait",
                })
            };
            let fd = read_int(fd)?;
            let timeout_ms = read_int(timeout)?;
            let status = if op == SysSubOpcode::IoWaitReadable {
                super::net_runtime::io_wait_readable_coop(state, fd, timeout_ms)
            } else {
                super::net_runtime::io_wait_writable_coop(state, fd, timeout_ms)
            };
            state.blocking_pools.check_dispatch()?;
            state.set_reg(dst, Value::from_i64(status));
            Ok(DispatchResult::Continue)
        }
        Some(SysSubOpcode::LinuxSignalWatch) => {
            let byte = super::bytecode_io::read_u8(state)?;
            let op = crate::signal_watch::SignalWatchOp::decode(byte).ok_or_else(|| InterpreterError::InvalidBytecode {
                pc: state.pc() as usize, message: format!("invalid Linux signal operation {byte}"),
            })?;
            let dst = read_reg(state)?;
            let operand = read_reg(state)?;
            let value = state.execute_signal_watch(op, state.get_reg(operand))?;
            state.set_reg(dst, value);
            Ok(DispatchResult::Continue)
        }
        Some(SysSubOpcode::GetPid) => {
            let dst = read_reg(state)?;
            let pid = std::process::id();
            state.set_reg(dst, Value::from_i64(pid as i64));
            Ok(DispatchResult::Continue)
        }

        Some(SysSubOpcode::GetTid) => {
            let dst = read_reg(state)?;
            #[cfg(unix)]
            let tid: u64 = {
                // On macOS the 0 init is the out-param seed; elsewhere the
                // binding is assigned exactly once below (the seed would be
                // 'never read' under -D warnings on Linux builders).
                #[cfg(target_os = "macos")]
                let mut tid: u64 = 0;
                #[cfg(not(target_os = "macos"))]
                let tid: u64;
                // SAFETY: `tid` is a live stack u64. `pthread_threadid_np` writes
                // exactly one u64 via the provided pointer when the first arg is
                // 0 (self). The Apple libc contract is well-defined.
                #[cfg(target_os = "macos")]
                unsafe {
                    libc::pthread_threadid_np(0, &mut tid);
                }
                #[cfg(not(target_os = "macos"))]
                {
                    // On other Unix, use the thread id as a hash of the thread handle
                    let id = std::thread::current().id();
                    tid = format!("{:?}", id)
                        .chars()
                        .filter(|c| c.is_ascii_digit())
                        .collect::<String>()
                        .parse()
                        .unwrap_or(0);
                }
                tid
            };
            #[cfg(windows)]
            let tid: u64 = {
                // SAFETY: GetCurrentThreadId is always safe and takes no pointer arguments.
                unsafe { windows_sys::Win32::System::Threading::GetCurrentThreadId() as u64 }
            };
            #[cfg(not(any(unix, windows)))]
            let tid: u64 = 0;
            state.set_reg(dst, Value::from_i64(tid as i64));
            Ok(DispatchResult::Continue)
        }

        Some(SysSubOpcode::Mmap) => {
            let dst = read_reg(state)?;
            let addr_reg = read_reg(state)?;
            let len_reg = read_reg(state)?;
            let prot_reg = read_reg(state)?;
            let flags_reg = read_reg(state)?;
            let fd_reg = read_reg(state)?;
            let offset_reg = read_reg(state)?;

            let addr = state.get_reg(addr_reg).as_i64();
            let len = state.get_reg(len_reg).as_i64();
            let _offset = state.get_reg(offset_reg).as_i64();

            // Extract prot flags from MemProt struct object
            // MemProt { read: Bool, write: Bool, exec: Bool }
            let prot_val = state.get_reg(prot_reg);
            let prot_flags = extract_memprot_flags(state, prot_val);

            // Extract map flags from MapFlags struct object
            // MapFlags { shared: Bool, is_private: Bool, anonymous: Bool, fixed: Bool }
            let flags_val = state.get_reg(flags_reg);
            let map_flags = extract_mapflags(state, flags_val);

            // Extract fd from FileDesc newtype (Int)
            let fd_val = state.get_reg(fd_reg);
            let fd = extract_filedesc(state, fd_val);

            #[cfg(unix)]
            {
                let offset = _offset;
                // SAFETY: `mmap` is a well-defined kernel syscall. The caller
                // supplies the same arguments the AOT path would; invalid inputs
                // return `MAP_FAILED` without corrupting our process state. No
                // Rust references are dereferenced here.
                let result = unsafe {
                    libc::mmap(
                        addr as *mut libc::c_void,
                        len as libc::size_t,
                        prot_flags,
                        map_flags,
                        fd,
                        offset as libc::off_t,
                    )
                };

                if result == libc::MAP_FAILED {
                    let errno = get_platform_errno();
                    let err_obj = make_oserror_variant(state, errno)?;
                    state.set_reg(dst, err_obj);
                } else {
                    let ok_obj = make_result_ok_ptr(state, result as i64)?;
                    state.set_reg(dst, ok_obj);
                }
            }

            #[cfg(windows)]
            {
                let _ = (fd, map_flags);
                // Translate MemProt flags to Windows page protection constants
                let win_prot = memprot_to_win_protect(prot_flags);
                let alloc_type = 0x00001000u32 | 0x00002000u32; // MEM_COMMIT | MEM_RESERVE
                // SAFETY: VirtualAlloc is a well-defined Win32 API. Invalid inputs
                // return NULL without corrupting process state.
                let result = unsafe {
                    windows_sys::Win32::System::Memory::VirtualAlloc(
                        if addr == 0 {
                            std::ptr::null()
                        } else {
                            addr as *const core::ffi::c_void
                        },
                        len as usize,
                        alloc_type,
                        win_prot,
                    )
                };
                if result.is_null() {
                    let errno = get_platform_errno();
                    let err_obj = make_oserror_variant(state, errno)?;
                    state.set_reg(dst, err_obj);
                } else {
                    let ok_obj = make_result_ok_ptr(state, result as i64)?;
                    state.set_reg(dst, ok_obj);
                }
            }

            #[cfg(not(any(unix, windows)))]
            {
                let err_obj = make_oserror_variant_with_msg(
                    state,
                    38,
                    "mmap not supported on this platform",
                )?;
                state.set_reg(dst, err_obj);
            }

            Ok(DispatchResult::Continue)
        }

        Some(SysSubOpcode::Munmap) => {
            let dst = read_reg(state)?;
            let addr_reg = read_reg(state)?;
            let len_reg = read_reg(state)?;

            let addr = state.get_reg(addr_reg).as_i64();
            let len = state.get_reg(len_reg).as_i64();

            #[cfg(unix)]
            {
                // SAFETY: `munmap` is a well-defined kernel syscall that fails
                // with a negative result on invalid inputs. No Rust references
                // are dereferenced; correctness is the caller's responsibility.
                let result =
                    unsafe { libc::munmap(addr as *mut libc::c_void, len as libc::size_t) };

                if result < 0 {
                    let errno = get_platform_errno();
                    let err_obj = make_oserror_variant(state, errno)?;
                    state.set_reg(dst, err_obj);
                } else {
                    let ok_obj = make_result_ok_unit(state)?;
                    state.set_reg(dst, ok_obj);
                }
            }

            #[cfg(windows)]
            {
                let _ = len;
                // SAFETY: VirtualFree with MEM_RELEASE (0x00008000) is well-defined.
                // The size parameter must be 0 when using MEM_RELEASE.
                let result = unsafe {
                    windows_sys::Win32::System::Memory::VirtualFree(
                        addr as *mut core::ffi::c_void,
                        0,
                        0x00008000u32, // MEM_RELEASE
                    )
                };
                if result == 0 {
                    let errno = get_platform_errno();
                    let err_obj = make_oserror_variant(state, errno)?;
                    state.set_reg(dst, err_obj);
                } else {
                    let ok_obj = make_result_ok_unit(state)?;
                    state.set_reg(dst, ok_obj);
                }
            }

            #[cfg(not(any(unix, windows)))]
            {
                let _ = (addr, len);
                let err_obj = make_oserror_variant_with_msg(
                    state,
                    38,
                    "munmap not supported on this platform",
                )?;
                state.set_reg(dst, err_obj);
            }

            Ok(DispatchResult::Continue)
        }

        Some(SysSubOpcode::Madvise) => {
            let dst = read_reg(state)?;
            let addr_reg = read_reg(state)?;
            let len_reg = read_reg(state)?;
            let advice_reg = read_reg(state)?;

            let _addr = state.get_reg(addr_reg).as_i64();
            let _len = state.get_reg(len_reg).as_i64();
            let _advice = state.get_reg(advice_reg).as_i64();

            #[cfg(unix)]
            {
                // SAFETY: `madvise` is a kernel syscall that validates the
                // supplied address range and returns `-1` on invalid input.
                let result = unsafe {
                    libc::madvise(
                        _addr as *mut libc::c_void,
                        _len as libc::size_t,
                        _advice as i32,
                    )
                };

                if result < 0 {
                    let errno = get_platform_errno();
                    let err_obj = make_oserror_variant(state, errno)?;
                    state.set_reg(dst, err_obj);
                } else {
                    let ok_obj = make_result_ok_unit(state)?;
                    state.set_reg(dst, ok_obj);
                }
            }

            #[cfg(not(unix))]
            {
                // madvise is advisory-only; no-op on Windows and other platforms
                let ok_obj = make_result_ok_unit(state)?;
                state.set_reg(dst, ok_obj);
            }

            Ok(DispatchResult::Continue)
        }

        Some(SysSubOpcode::GetEntropy) => {
            let dst = read_reg(state)?;
            let buf_reg = read_reg(state)?;
            let len_reg = read_reg(state)?;

            // `buf` arrives as a Verum `&unsafe Byte` reference whose
            // runtime representation is a Pointer-tagged Value (the
            // common case — `tail.as_mut_ptr() as &unsafe Byte`). A
            // small minority of callers fabricate a raw address as
            // an Int and cast — handle that too. `as_i64()` on a
            // Pointer-tagged value extracts the sign-extended payload
            // bits, which silently misreads high-address pointers as
            // negative offsets, making the draw fault with EFAULT and
            // the whole CSPRNG chain return Err.
            let buf_val = state.get_reg(buf_reg);
            let buf = if buf_val.is_ptr() {
                buf_val.as_ptr::<u8>() as usize as u64
            } else {
                buf_val.as_i64() as u64
            };
            let len = state.get_reg(len_reg).as_i64();

            if len < 0 || len > 256 {
                // getentropy has a [0, 256]-byte limit
                let err_obj = make_oserror_variant_with_msg(state, 5, "getentropy: max 256 bytes")?;
                state.set_reg(dst, err_obj);
            } else if len == 0 {
                let ok_obj = make_result_ok_unit(state)?;
                state.set_reg(dst, ok_obj);
            } else if buf == 0 {
                let err_obj = make_oserror_variant_with_msg(state, 14, "getentropy: null buffer")?;
                state.set_reg(dst, err_obj);
            } else {
                // ONE entropy implementation (crate::entropy). This
                // shim keeps the REPORTING contract — a syscall shim
                // relays the kernel's answer — while
                // `entropy::fill_secure` carries the abort contract
                // the language needs.
                //
                // SAFETY: `len` was bounded to <= 256 above and `buf`
                // is the caller's address; building a slice over it is
                // the same trust boundary the direct call had, and the
                // kernel still validates the pointer (EFAULT).
                let result: i32 = {
                    let slice =
                        unsafe { std::slice::from_raw_parts_mut(buf as *mut u8, len as usize) };
                    match crate::entropy::try_fill_secure(slice) {
                        Ok(()) => 0,
                        Err(_) => -1,
                    }
                };

                if result < 0 {
                    let errno = get_platform_errno();
                    let err_obj = make_oserror_variant(state, errno)?;
                    state.set_reg(dst, err_obj);
                } else {
                    let ok_obj = make_result_ok_unit(state)?;
                    state.set_reg(dst, ok_obj);
                }
            }
            Ok(DispatchResult::Continue)
        }

        Some(SysSubOpcode::DebugDisassemble) => {
            let pc = state.pc() as usize;
            if state.module.header.version_minor < crate::format::DISASSEMBLY_VERSION {
                return Err(InterpreterError::InvalidBytecode {
                    pc, message: "DEBUG_DISASSEMBLE requires VBC 2.153".into(),
                });
            }
            let [dst, source] = super::bytecode_io::read_operand(state, crate::encoding::decode_disassembly)?;
            if state.call_stack.current().is_none_or(|frame| dst.0 >= frame.reg_count || source.0 >= frame.reg_count) {
                return Err(InterpreterError::InvalidOperand {
                    message: "invalid DEBUG_DISASSEMBLE register".into(),
                });
            }
            let missing = || InterpreterError::Panic {
                message: crate::disassemble::INVALID_FUNCTION.into(),
            };
            let id = state.get_reg(source).try_as_u64_bits()
                .and_then(|n| u32::try_from(n).ok())
                .ok_or_else(missing)?;
            let text = crate::disassemble::runtime_listing(&state.module, crate::module::FunctionId(id))
                .map_err(|error| InterpreterError::InvalidBytecode { pc, message: error.to_string() })?
                .ok_or_else(missing)?;
            let result = super::string_helpers::alloc_string_value(state, &text)?;
            state.set_reg(dst, result);
            Ok(DispatchResult::Continue)
        }
        Some(op @ (SysSubOpcode::DebugInstructionCount | SysSubOpcode::DebugResetInstructionCount)) => {
            if state.module.header.version_minor < crate::format::INSTRUCTION_COUNTER_VERSION {
                return Err(InterpreterError::InvalidBytecode {
                    pc: state.pc() as usize,
                    message: "instruction counter requires VBC 2.152".into(),
                });
            }
            let dst = super::bytecode_io::read_operand(state, crate::encoding::decode_instruction_counter_destination)?;
            if state.call_stack.current().is_none_or(|frame| dst.0 >= frame.reg_count) {
                return Err(InterpreterError::InvalidOperand {
                    message: "invalid instruction counter destination register".into(),
                });
            }
            // Dispatch charged this instruction before entering its handler.
            let value = if op == SysSubOpcode::DebugInstructionCount {
                let elapsed = state.global_instruction_count.wrapping_sub(state.instruction_count_origin);
                Value::from_i64(elapsed as i64)
            } else {
                state.instruction_count_origin = state.global_instruction_count;
                Value::unit()
            };
            state.set_reg(dst, value);
            Ok(DispatchResult::Continue)
        }
        Some(SysSubOpcode::BacktraceFrames) => {
            let dst = read_reg(state)?;
            let frames = super::backtrace_runtime::capture_frames(state)?;
            state.set_reg(dst, frames);
            Ok(DispatchResult::Continue)
        }
        Some(SysSubOpcode::ExecutionTier) => {
            let dst = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0));
            Ok(DispatchResult::Continue)
        }

        Some(SysSubOpcode::IsInterpreted) => {
            let dst = read_reg(state)?;
            state.set_reg(dst, Value::from_bool(true));
            Ok(DispatchResult::Continue)
        }

        Some(operation @ (SysSubOpcode::ContextSlotGet | SysSubOpcode::ContextSlotSet | SysSubOpcode::ContextSlotClear
            | SysSubOpcode::ContextSlotPresent | SysSubOpcode::ContextSlotBind
            | SysSubOpcode::ContextSlotGetPointer | SysSubOpcode::ContextSlotSetPointer)) => {
            let dst = read_reg(state)?;
            let slot = read_reg(state)?;
            let slot = state.get_reg(slot).try_as_i64().ok_or(InterpreterError::TypeMismatch {
                expected: "Int", got: "non-Int", operation: "context slot",
            })?;
            let result = match operation {
                SysSubOpcode::ContextSlotPresent => Value::from_i64(i64::from(
                    super::ctx_runtime::ctx_slot_value(&state.context_stack, slot).is_some(),
                )),
                SysSubOpcode::ContextSlotBind => {
                    let register = read_reg(state)?;
                    let value = state.get_reg(register);
                    if !value.is_int() {
                        return Err(InterpreterError::TypeMismatch {
                            expected: "Int", got: "non-Int", operation: "bind scalar context",
                        });
                    }
                    let bound = super::ctx_runtime::ctx_slot_bind(&mut state.context_stack, slot, value);
                    Value::from_i64(i64::from(!bound))
                }
                SysSubOpcode::ContextSlotSet => {
                    let value = read_reg(state)?;
                    let value = state.get_reg(value).try_as_i64().ok_or(InterpreterError::TypeMismatch {
                        expected: "Int", got: "non-Int", operation: "context slot value",
                    })?;
                    // A raw slot may reinstall a lexical provider. Restore the
                    // VM object carrier only for an exact, live heap allocation.
                    let pointer = value as usize as *mut super::super::super::heap::ObjectHeader;
                    let binding = if state.heap.contains(pointer) {
                        Value::from_ptr(pointer)
                    } else {
                        Value::from_i64(value)
                    };
                    super::ctx_runtime::ctx_slot_write(&mut state.context_stack, slot, binding,
                        super::ctx_runtime::EXPLICIT_LIFETIME_DEPTH);
                    Value::from_i64(0)
                }
                SysSubOpcode::ContextSlotSetPointer => {
                    let value = read_reg(state)?;
                    let pointer = context_pointer(state.get_reg(value))?;
                    // Reinstalling the visible provider in the same slot
                    // is a no-op. A new explicit entry would hide its
                    // checked method table. Never transplant that table.
                    let unchanged = (0..super::ctx_runtime::CTX_SLOT_COUNT).contains(&slot)
                        && !pointer.is_nil()
                        && pointer.try_as_i64() != Some(0)
                        && state.context_stack.context_methods(slot as u32, pointer).is_some();
                    if !unchanged {
                        super::ctx_runtime::ctx_slot_write(&mut state.context_stack, slot, pointer,
                            super::ctx_runtime::EXPLICIT_LIFETIME_DEPTH);
                    }
                    Value::from_i64(0)
                }
                SysSubOpcode::ContextSlotGetPointer => {
                    let stored = super::ctx_runtime::ctx_slot_value(&state.context_stack, slot);
                    context_pointer(stored.unwrap_or_else(|| Value::from_i64(0)))?
                }
                SysSubOpcode::ContextSlotClear => {
                    super::ctx_runtime::ctx_slot_clear(&mut state.context_stack, slot);
                    Value::from_i64(0)
                }
                _ => Value::from_i64(super::ctx_runtime::ctx_slot_get(&state.context_stack, slot)),
            };
            state.set_reg(dst, result);
            Ok(DispatchResult::Continue)
        }
        Some(SysSubOpcode::ContextFramePush | SysSubOpcode::ContextFramePop) => {
            let dst = read_reg(state)?;
            let result = if sub_op_byte == SysSubOpcode::ContextFramePush.to_byte() {
                state.context_stack.push_context_frame().unwrap_or(0) as i64
            } else {
                i64::from(state.context_stack.pop_context_frame())
            };
            state.set_reg(dst, Value::from_i64(result));
            Ok(DispatchResult::Continue)
        }
        Some(SysSubOpcode::ArgumentCount) => {
            let dst = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(state.config.program_arguments.len() as i64));
            Ok(DispatchResult::Continue)
        }
        Some(SysSubOpcode::ArgumentBytes) => {
            use crate::interpreter::error::InterpreterError;
            let dst = read_reg(state)?;
            let src = read_reg(state)?;
            let index = state.get_reg(src).try_as_i64().ok_or(InterpreterError::TypeMismatch {
                expected: "Int", got: "non-Int", operation: "process argument index",
            })?;
            let argv = &state.config.program_arguments;
            let argument = usize::try_from(index).ok().and_then(|i| argv.get(i))
                .ok_or(InterpreterError::IndexOutOfBounds { index, length: argv.len() })?;
            let span = state.heap.alloc_byte_literal(argument.as_bytes())?;
            state.record_allocation();
            state.set_reg(dst, Value::from_ptr(span.as_ptr()));
            Ok(DispatchResult::Continue)
        }
        Some(SysSubOpcode::EnvironmentBytes) => {
            let dst = read_reg(state)?;
            let mut bytes = verum_common::List::new();
            let enforce_env = state.permission_router.has_policy();
            for (key, value) in std::env::vars_os() {
                if enforce_env {
                    let key_str = key.to_string_lossy();
                    if state.check_permission_target(
                        crate::interpreter::permission::PermissionScope::EnvRead,
                        &key_str,
                    ) == crate::interpreter::permission::PermissionDecision::Deny
                    {
                        continue;
                    }
                }
                #[cfg(unix)]
                {
                    use std::os::unix::ffi::OsStrExt;
                    bytes.extend_from_slice(key.as_bytes());
                    bytes.push(b'=');
                    bytes.extend_from_slice(value.as_bytes());
                }
                #[cfg(not(unix))]
                {
                    bytes.extend_from_slice(key.to_string_lossy().as_bytes());
                    bytes.push(b'=');
                    bytes.extend_from_slice(value.to_string_lossy().as_bytes());
                }
                bytes.push(0);
            }
            let snapshot = super::heap_helpers::alloc_byte_list(state, bytes.as_slice())?;
            state.set_reg(dst, snapshot);
            Ok(DispatchResult::Continue)
        }
        Some(SysSubOpcode::EnvGet) => {
            let dst = read_reg(state)?;
            let name_reg = read_reg(state)?;
            let base = state.reg_base();
            let name = super::file_runtime::extract_byte_list_arg(state, name_reg.0, base)?;
            let key = String::from_utf8_lossy(&name).into_owned();
            let value = super::env_runtime::env_get_maybe(state, &key)?
                .expect("env_get_maybe always yields a Maybe value");
            state.set_reg(dst, value);
            Ok(DispatchResult::Continue)
        }

        Some(SysSubOpcode::EnvSet) => {
            let dst = read_reg(state)?;
            let name_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;
            let base = state.reg_base();
            let name = super::file_runtime::extract_byte_list_arg(state, name_reg.0, base)?;
            let val = super::file_runtime::extract_byte_list_arg(state, value_reg.0, base)?;
            let key = String::from_utf8_lossy(&name).into_owned();
            let value = String::from_utf8_lossy(&val).into_owned();
            super::env_runtime::env_set_raw(state, &key, &value)?;
            let ok = super::env_runtime::env_unit_ok(state)?;
            state.set_reg(dst, ok);
            Ok(DispatchResult::Continue)
        }

        Some(SysSubOpcode::EnvUnset) => {
            let dst = read_reg(state)?;
            let name_reg = read_reg(state)?;
            let base = state.reg_base();
            let name = super::file_runtime::extract_byte_list_arg(state, name_reg.0, base)?;
            let key = String::from_utf8_lossy(&name).into_owned();
            super::env_runtime::env_unset_raw(state, &key)?;
            let ok = super::env_runtime::env_unit_ok(state)?;
            state.set_reg(dst, ok);
            Ok(DispatchResult::Continue)
        }

        Some(SysSubOpcode::RandomU64) => {
            // Format: dst:reg
            let dst = read_reg(state)?;
            // ONE entropy authority (crate::entropy): every return
            // code is checked, and it aborts rather than yielding
            // predictable bytes. The per-platform draw used to be
            // inline here AND in RandomFloat, discarding the syscall
            // result in both.
            let random_value = crate::entropy::secure_random_u64();
            state.set_reg(dst, Value::from_i64(random_value as i64));
            Ok(DispatchResult::Continue)
        }

        Some(SysSubOpcode::RandomFloat) => {
            // Format: dst:reg
            let dst = read_reg(state)?;
            let float_value = crate::entropy::secure_random_unit_f64();
            state.set_reg(dst, Value::from_f64(float_value));
            Ok(DispatchResult::Continue)
        }

        _ => Err(InterpreterError::NotImplemented {
            feature: "sys_extended sub-opcode",
            opcode: Some(Opcode::SysExtended),
        }),
    }
}

/// A raw pointer may hold a machine address or a checked VM reference. Passing
/// it through a context neither dereferences it nor grants additional rights.
fn context_pointer(value: Value) -> InterpreterResult<Value> {
    if value.is_int() || value.is_nil() || value.is_regular_ptr() || value.is_cbgr_ref() || value.is_cbgr_regref()
    {
        Ok(value)
    } else {
        Err(InterpreterError::TypeMismatch {
            expected: "raw pointer", got: "non-pointer", operation: "context slot pointer",
        })
    }
}
