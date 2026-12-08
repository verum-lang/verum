//! GPU extended opcode handlers for VBC interpreter dispatch.

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::super::dispatch_loop_table_with_entry_depth;
use super::bytecode_io::*;
use super::envelope::dispatch_enveloped;
use crate::instruction::Reg;
use crate::module::FunctionId;
use crate::value::Value;

// ============================================================================
// GPU Extended Handler (0xF8)
// ============================================================================

/// Validate a GPU buffer pointer operand before extracting its raw pointer (T0379).
/// Nil is permitted and maps to null (preserving no-op semantics); non-pointers
/// return `InterpreterError::TypeMismatch` instead of triggering `as_ptr` UB.
#[inline]
fn checked_gpu_ptr(val: Value, op: &'static str) -> InterpreterResult<*mut u8> {
    if val.is_nil() {
        Ok(std::ptr::null_mut())
    } else if val.is_regular_ptr() {
        Ok(val.as_ptr::<u8>())
    } else {
        Err(InterpreterError::TypeMismatch {
            expected: "GPU buffer pointer",
            got: "non-pointer",
            operation: op,
        })
    }
}

/// Handler for GpuExtended opcode (0xF8).
///
/// This dispatches to GPU operations based on the GpuSubOpcode byte.
/// Most operations return stubs since the interpreter uses CPU fallbacks.
pub(in super::super) fn handle_gpu_extended(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    dispatch_enveloped(state, gpu_extended_body)
}

/// The VM records sizes for simulated device allocations and accepts interior pointers.
fn gpu_buffer_room(state: &InterpreterState, address: usize) -> Option<usize> {
    let buffers = &state.gpu_context.allocated_buffers;
    buffers.get(&address).copied().or_else(|| {
        buffers.iter().find_map(|(&start, &len)| {
            let offset = address.checked_sub(start)?;
            (offset < len).then(|| len - offset)
        })
    })
}

/// The CBGR bridge returns an integer address, while a foreign ABI can supply a
/// raw pointer directly. Only a live allocation witnesses an integer address.
fn transfer_address(
    state: &InterpreterState,
    value: Value,
    bytes: usize,
    host: bool,
) -> InterpreterResult<usize> {
    let invalid = || InterpreterError::InvalidOperand {
        message: "GPU transfer exceeds a live buffer or has an invalid address".into(),
    };
    if !(value.is_int() || value.is_regular_ptr()) {
        return Err(invalid());
    }
    let address = super::ffi_extended::value_as_addr(value);
    if address == 0 { return Err(invalid()); }
    let room = if host {
        super::cbgr::bridge_extent_room(state, address).or_else(|| gpu_buffer_room(state, address))
    } else {
        gpu_buffer_room(state, address)
    };
    match room {
        Some(room) if bytes <= room => Ok(address),
        // Preserve the host raw-pointer ABI for storage owned outside the VM.
        // The foreign caller supplies a readable/writable range of `bytes`.
        None if host && value.is_regular_ptr() && !state.heap.contains(address as *const _) => Ok(address),
        _ => Err(invalid()),
    }
}

/// `GpuExtended` sub-op arms. Invoked through
/// [`dispatch_enveloped`](super::envelope::dispatch_enveloped), which owns the
/// sub-op byte, the operand-length envelope and the pc reposition — the
/// hardening that retired the `gpu_memset` SIGSEGV of T0177.
///
/// Unlike the previous tail-local correction, the authority now lives in the
/// caller, so an arm that exits early on a non-error path can no longer bypass
/// it. `KernelLaunch` depends on that: it drives a nested dispatch loop per
/// simulated GPU thread, and the reposition afterwards is what restores pc.
fn gpu_extended_body(
    state: &mut InterpreterState,
    sub_op_byte: u8,
) -> InterpreterResult<DispatchResult> {
    use super::super::super::kernel::device::{Vendor, get_registry};
    use crate::instruction::GpuSubOpcode;

    let sub_op = GpuSubOpcode::from_byte(sub_op_byte);

    match sub_op {
        // ================================================================
        // Device Enumeration (0x90-0x93)
        // ================================================================
        Some(GpuSubOpcode::EnumerateCuda) => {
            // CUDA not supported in interpreter - return empty list
            let dst = read_reg(state)?;
            // Return an empty list as Value
            let empty_list: Vec<Value> = Vec::new();
            let ptr = Box::into_raw(Box::new(empty_list));
            state.set_reg(dst, Value::from_ptr(ptr));
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::EnumerateMetal) => {
            // Return detected Metal devices on macOS
            let dst = read_reg(state)?;
            let registry = get_registry();
            let metal_devices: Vec<Value> = registry
                .gpus()
                .filter(|(_, info)| info.vendor == Vendor::Apple)
                .map(|(id, _)| Value::from_i64(id.0 as i64))
                .collect();
            let ptr = Box::into_raw(Box::new(metal_devices));
            state.set_reg(dst, Value::from_ptr(ptr));
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::EnumerateRocm) => {
            // ROCm not supported in interpreter - return empty list
            let dst = read_reg(state)?;
            let empty_list: Vec<Value> = Vec::new();
            let ptr = Box::into_raw(Box::new(empty_list));
            state.set_reg(dst, Value::from_ptr(ptr));
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::EnumerateVulkan) => {
            // Vulkan not supported in interpreter - return empty list
            let dst = read_reg(state)?;
            let empty_list: Vec<Value> = Vec::new();
            let ptr = Box::into_raw(Box::new(empty_list));
            state.set_reg(dst, Value::from_ptr(ptr));
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Device Management (0x50-0x5F) - Stubs
        // ================================================================
        Some(GpuSubOpcode::GetDevice) => {
            let dst = read_reg(state)?;
            // Return current device ID from GPU context
            state.set_reg(dst, Value::from_i64(state.gpu_context.device_id as i64));
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::SetDevice) => {
            let dst = read_reg(state)?;
            let device_reg = read_reg(state)?;
            // Set the active device in the GPU context
            let device_id = state.get_reg(device_reg).as_i64() as u32;
            state.gpu_context.device_id = device_id;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::GetDeviceCount) => {
            let dst = read_reg(state)?;
            let registry = get_registry();
            let gpu_count = registry.gpus().count();
            state.set_reg(dst, Value::from_i64(gpu_count as i64));
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::GetMemoryInfo) => {
            let dst = read_reg(state)?;
            let device_reg = read_reg(state)?;
            // Report actual registry-reported memory if a real device is
            // registered; otherwise return (0, 0) so callers can detect
            // the absence of a usable GPU instead of assuming 8GB exists.
            let device_id = state.get_reg(device_reg).as_i64() as u16;
            let registry = get_registry();
            let mem_info: (u64, u64) = registry
                .gpus()
                .find(|(id, _)| id.0 == device_id)
                .map(|(_, info)| (info.memory_bytes as u64, info.memory_bytes as u64))
                .unwrap_or((0, 0));
            let ptr = Box::into_raw(Box::new(mem_info));
            state.set_reg(dst, Value::from_ptr(ptr));
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::DeviceReset) => {
            let dst = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Synchronization (0x10-0x1F) - Stubs
        // ================================================================
        Some(GpuSubOpcode::SyncStream) => {
            // gpu_sync(stream) -> Int : wire [dst][stream]
            let dst = read_reg(state)?;
            let _stream = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::SyncDevice) => {
            // gpu_sync_all() -> Int : wire [dst] (no args) — distinct arity from
            // SyncStream; a shared arm here read one register too many and
            // desynced the operand stream (T0177 / GPU-OPERAND-SHAPE-1).
            let dst = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::SyncEvent) => {
            let dst = read_reg(state)?;
            let _event = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::QueryStream) => {
            let dst = read_reg(state)?;
            let _stream = read_reg(state)?;
            // Always complete in interpreter
            state.set_reg(dst, Value::from_bool(true));
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Stream/Event Management - Stubs
        // ================================================================
        Some(GpuSubOpcode::StreamCreate) | Some(GpuSubOpcode::StreamCreateNonBlocking) => {
            let dst = read_reg(state)?;
            // Allocate a new stream handle from the GPU context
            let stream_id = state.gpu_context.next_stream_id;
            state.gpu_context.next_stream_id += 1;
            state.gpu_context.streams.insert(stream_id, true);
            state.set_reg(dst, Value::from_i64(stream_id as i64));
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::StreamCreateWithPriority) => {
            let dst = read_reg(state)?;
            let _priority = read_reg(state)?; // Read priority register (ignored in CPU fallback)
            let stream_id = state.gpu_context.next_stream_id;
            state.gpu_context.next_stream_id += 1;
            state.gpu_context.streams.insert(stream_id, true);
            state.set_reg(dst, Value::from_i64(stream_id as i64));
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::StreamDestroy) => {
            let dst = read_reg(state)?;
            let stream_reg = read_reg(state)?;
            let stream_id = state.get_reg(stream_reg).as_i64() as u32;
            // Remove stream from GPU context
            state.gpu_context.streams.remove(&stream_id);
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::StreamWaitEvent) => {
            let dst = read_reg(state)?;
            let _stream = read_reg(state)?;
            let _event = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::StreamAddCallback) => {
            let dst = read_reg(state)?;
            let _stream = read_reg(state)?;
            let _callback_id = read_varint(state)?;
            let _user_data = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::StreamGetPriority) => {
            let dst = read_reg(state)?;
            let _stream = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // Default priority
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::StreamQuery) => {
            let dst = read_reg(state)?;
            let stream_reg = read_reg(state)?;
            let stream_id = state.get_reg(stream_reg).as_i64() as u32;
            // Check if stream exists in the GPU context
            let exists = state.gpu_context.streams.contains_key(&stream_id);
            state.set_reg(dst, Value::from_bool(exists));
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::EventCreate) | Some(GpuSubOpcode::EventCreateWithFlags) => {
            let dst = read_reg(state)?;
            // Allocate a real event with timestamp tracking
            let event_id = state.gpu_context.next_event_id;
            state.gpu_context.next_event_id += 1;
            state.set_reg(dst, Value::from_i64(event_id as i64));
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::EventDestroy) => {
            let dst = read_reg(state)?;
            let event_reg = read_reg(state)?;
            let event_id = state.get_reg(event_reg).as_i64() as u32;
            state.gpu_context.events.remove(&event_id);
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::EventRecord) => {
            let dst = read_reg(state)?;
            let event_reg = read_reg(state)?;
            let _stream_reg = read_reg(state)?;
            let event_id = state.get_reg(event_reg).as_i64() as u32;
            // Record current timestamp for this event
            state
                .gpu_context
                .events
                .insert(event_id, std::time::Instant::now());
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::EventRecordWithFlags) => {
            let dst = read_reg(state)?;
            let event_reg = read_reg(state)?;
            let _stream_reg = read_reg(state)?;
            let _flags = read_u8(state)?;
            let event_id = state.get_reg(event_reg).as_i64() as u32;
            state
                .gpu_context
                .events
                .insert(event_id, std::time::Instant::now());
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::EventSynchronize) => {
            let dst = read_reg(state)?;
            let _event_reg = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::EventQuery) => {
            let dst = read_reg(state)?;
            let _event = read_reg(state)?;
            // Always complete in interpreter
            state.set_reg(dst, Value::from_bool(true));
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::EventElapsed) => {
            let dst = read_reg(state)?;
            let start_reg = read_reg(state)?;
            let end_reg = read_reg(state)?;
            let start_id = state.get_reg(start_reg).as_i64() as u32;
            let end_id = state.get_reg(end_reg).as_i64() as u32;
            // Compute real elapsed time between events in milliseconds
            let elapsed_ms = match (
                state.gpu_context.events.get(&start_id),
                state.gpu_context.events.get(&end_id),
            ) {
                (Some(start), Some(end)) => {
                    let duration = end.duration_since(*start);
                    duration.as_secs_f64() * 1000.0
                }
                _ => 0.0, // Events not recorded
            };
            state.set_reg(dst, Value::from_f64(elapsed_ms));
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Memory Operations - Stubs (interpreter uses CPU memory)
        // ================================================================
        Some(GpuSubOpcode::Alloc) => {
            let dst = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let _device_reg = read_reg(state)?; // memory_space arg (CPU fallback ignores)
            let size = state.get_reg(size_reg).as_i64() as usize;
            let alloc_size = if size == 0 { 1 } else { size };
            // Layout-construction failure means the requested size
            // exceeds isize::MAX once aligned. The previous
            // `unwrap_or(Layout::new::<u8>())` fallback silently
            // downgraded to a 1-byte allocation while leaving the
            // caller believing they got `alloc_size` bytes — a heap
            // overflow waiting to happen the first time the caller
            // wrote past byte 0. Treat as null pointer (allocation
            // failure), matching the standard malloc-fail contract.
            let ptr = match std::alloc::Layout::from_size_align(alloc_size, 8) {
                Ok(layout) => unsafe { std::alloc::alloc(layout) },
                Err(_) => std::ptr::null_mut(),
            };
            if !ptr.is_null() {
                state
                    .gpu_context
                    .allocated_buffers
                    .insert(ptr as usize, alloc_size);
            }
            state.set_reg(dst, Value::from_ptr(ptr));
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::MallocManaged) => {
            let dst = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let size = state.get_reg(size_reg).as_i64() as usize;
            let alloc_size = if size == 0 { 1 } else { size };
            // Same heap-overflow class as GpuSubOpcode::Alloc — never
            // silently downgrade an oversize layout to 1 byte.
            let ptr = match std::alloc::Layout::from_size_align(alloc_size, 8) {
                Ok(layout) => unsafe { std::alloc::alloc(layout) },
                Err(_) => std::ptr::null_mut(),
            };
            if !ptr.is_null() {
                state
                    .gpu_context
                    .allocated_buffers
                    .insert(ptr as usize, alloc_size);
            }
            state.set_reg(dst, Value::from_ptr(ptr));
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::Free) => {
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let ptr = checked_gpu_ptr(state.get_reg(ptr_reg), "GpuFree")?;
            let ptr_addr = ptr as usize;
            // Look up the allocation size and deallocate properly.
            //

            // Layout-construction failure on the dealloc path is
            // architecturally impossible — `allocated_buffers` only
            // contains `alloc_size` values that successfully
            // constructed a layout above, so the matching call here
            // cannot fail. If it ever does, leak the allocation
            // rather than dealloc with a wrong (1-byte) layout —
            // dealloc with mismatched layout is undefined behaviour
            // in std::alloc; the leak is strictly the safer
            // failure mode.
            if let Some(size) = state.gpu_context.allocated_buffers.remove(&ptr_addr)
                && let Ok(layout) = std::alloc::Layout::from_size_align(size, 8)
            {
                unsafe {
                    std::alloc::dealloc(ptr, layout);
                }
            }
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::PinMemory) => {
            // gpu_pin_memory(ptr, size) -> Int : wire [dst][ptr][size]
            let dst = read_reg(state)?;
            let _ptr = read_reg(state)?;
            let _size = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::UnpinMemory) => {
            // gpu_unpin_memory(ptr) -> Int : wire [dst][ptr] — one fewer arg
            // than PinMemory; a shared arm read one register too many (T0177).
            let dst = read_reg(state)?;
            let _ptr = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::Prefetch) | Some(GpuSubOpcode::PrefetchAsync) => {
            let dst = read_reg(state)?;
            let _ptr = read_reg(state)?;
            let _size = read_reg(state)?;
            let _device = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::MemAdvise) => {
            let dst = read_reg(state)?;
            let _ptr = read_reg(state)?;
            let _size = read_reg(state)?;
            let _advice = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        // gpu_memcpy(dst, src, size) -> Int : wire [dst][dst_ptr][src_ptr][size].
        // Memcpy2D / Memcpy2DAsync are not on the core/intrinsics/gpu.vr surface
        // (never emitted); they ride this 3-arg arm only to keep the match total.
        Some(GpuSubOpcode::Memcpy)
        | Some(GpuSubOpcode::Memcpy2D)
        | Some(GpuSubOpcode::Memcpy2DAsync) => {
            let dst = read_reg(state)?;
            let dst_ptr_reg = read_reg(state)?;
            let src_ptr_reg = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let dst_ptr = checked_gpu_ptr(state.get_reg(dst_ptr_reg), "GpuMemcpy")?;
            let src_ptr = checked_gpu_ptr(state.get_reg(src_ptr_reg), "GpuMemcpy")?;
            let size = state
                .get_reg(size_reg)
                .try_as_i64()
                .and_then(|n| usize::try_from(n).ok())
                .ok_or_else(|| InterpreterError::InvalidOperand {
                    message: "GpuMemcpy size must be a nonnegative Int".into(),
                })?;
            if !dst_ptr.is_null() && !src_ptr.is_null() && size > 0 {
                unsafe {
                    std::ptr::copy_nonoverlapping(src_ptr, dst_ptr, size);
                }
            }
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        // gpu_memcpy_async(dst, src, size, stream) -> Int : wire
        // [dst][dst_ptr][src_ptr][size][stream] — one more register than the
        // synchronous form; a shared arm read one too few and desynced (T0177).
        Some(GpuSubOpcode::MemcpyAsync) => {
            let dst = read_reg(state)?;
            let dst_ptr_reg = read_reg(state)?;
            let src_ptr_reg = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let _stream_reg = read_reg(state)?;
            let dst_ptr = checked_gpu_ptr(state.get_reg(dst_ptr_reg), "GpuMemcpyAsync")?;
            let src_ptr = checked_gpu_ptr(state.get_reg(src_ptr_reg), "GpuMemcpyAsync")?;
            let size = state
                .get_reg(size_reg)
                .try_as_i64()
                .and_then(|n| usize::try_from(n).ok())
                .ok_or_else(|| InterpreterError::InvalidOperand {
                    message: "GpuMemcpyAsync size must be a nonnegative Int".into(),
                })?;
            if !dst_ptr.is_null() && !src_ptr.is_null() && size > 0 {
                unsafe {
                    std::ptr::copy_nonoverlapping(src_ptr, dst_ptr, size);
                }
            }
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        // A stream argument is present only in the two asynchronous forms. The
        // interpreter completes these copies synchronously on its CPU backing.
        Some(op @ (GpuSubOpcode::MemcpyH2D | GpuSubOpcode::MemcpyD2H | GpuSubOpcode::MemcpyD2D
            | GpuSubOpcode::MemcpyAsyncH2D | GpuSubOpcode::MemcpyAsyncD2H)) => {
            let dst = read_reg(state)?;
            let destination = read_reg(state)?;
            let source = read_reg(state)?;
            let length = read_reg(state)?;
            if matches!(op, GpuSubOpcode::MemcpyAsyncH2D | GpuSubOpcode::MemcpyAsyncD2H) {
                let _stream = read_reg(state)?;
            }
            let bytes = state.get_reg(length).try_as_i64().and_then(|n| usize::try_from(n).ok())
                .ok_or_else(|| InterpreterError::InvalidOperand { message: "GPU transfer length must be nonnegative".into() })?;
            if bytes != 0 {
                let dst_host = matches!(op, GpuSubOpcode::MemcpyD2H | GpuSubOpcode::MemcpyAsyncD2H);
                let src_host = matches!(op, GpuSubOpcode::MemcpyH2D | GpuSubOpcode::MemcpyAsyncH2D);
                let destination = transfer_address(state, state.get_reg(destination), bytes, dst_host)?;
                let source = transfer_address(state, state.get_reg(source), bytes, src_host)?;
                // SAFETY: both VM-owned spans were checked, and a raw foreign
                // host span is supplied under the host pointer ABI above. The
                // byte copy also permits overlapping regions of one allocation.
                unsafe { std::ptr::copy(source as *const u8, destination as *mut u8, bytes) };
            }
            state.set_reg(dst, Value::from_i64(0));
            Ok(DispatchResult::Continue)
        }

        // gpu_memset(ptr, value, size) -> Int : wire [dst][ptr][value][size]
        Some(GpuSubOpcode::Memset) => {
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let ptr = checked_gpu_ptr(state.get_reg(ptr_reg), "GpuMemset")?;
            let value = state.get_reg(value_reg).as_i64() as u8;
            let size = state
                .get_reg(size_reg)
                .try_as_i64()
                .and_then(|n| usize::try_from(n).ok())
                .ok_or_else(|| InterpreterError::InvalidOperand {
                    message: "GpuMemset size must be a nonnegative Int".into(),
                })?;
            if !ptr.is_null() && size > 0 {
                unsafe {
                    std::ptr::write_bytes(ptr, value, size);
                }
            }
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        // gpu_memset_async(ptr, value, size, stream) -> Int : wire
        // [dst][ptr][value][size][stream] — one more register than the
        // synchronous form; a shared arm read one too few and desynced (T0177).
        Some(GpuSubOpcode::MemsetAsync) => {
            let dst = read_reg(state)?;
            let ptr_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let _stream_reg = read_reg(state)?;
            let ptr = checked_gpu_ptr(state.get_reg(ptr_reg), "GpuMemsetAsync")?;
            let value = state.get_reg(value_reg).as_i64() as u8;
            let size = state
                .get_reg(size_reg)
                .try_as_i64()
                .and_then(|n| usize::try_from(n).ok())
                .ok_or_else(|| InterpreterError::InvalidOperand {
                    message: "GpuMemsetAsync size must be a nonnegative Int".into(),
                })?;
            if !ptr.is_null() && size > 0 {
                unsafe {
                    std::ptr::write_bytes(ptr, value, size);
                }
            }
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::MemGetAttribute) => {
            let dst = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0));
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Graph API - with capture tracking
        // ================================================================
        Some(GpuSubOpcode::GraphCreate) => {
            let dst = read_reg(state)?;
            // Return a graph handle (index into graph_ops log)
            let graph_id = state.gpu_context.graph_ops.len() as i64;
            state.set_reg(dst, Value::from_i64(graph_id));
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::GraphInstantiate) => {
            let dst = read_reg(state)?;
            let _graph = read_reg(state)?;
            // Return a graph exec handle
            let graph_exec_id = state.gpu_context.graph_ops.len() as i64;
            state.set_reg(dst, Value::from_i64(graph_exec_id));
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::GraphBeginCapture) => {
            let dst = read_reg(state)?;
            let _stream = read_reg(state)?;
            state.gpu_context.graph_capturing = true;
            state
                .gpu_context
                .graph_ops
                .push((0, "begin_capture".to_string()));
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::GraphEndCapture) => {
            let dst = read_reg(state)?;
            let _stream = read_reg(state)?;
            state.gpu_context.graph_capturing = false;
            state
                .gpu_context
                .graph_ops
                .push((0, "end_capture".to_string()));
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::GraphLaunch) => {
            let dst = read_reg(state)?;
            let _graph_exec = read_reg(state)?;
            let _stream = read_reg(state)?;
            state
                .gpu_context
                .graph_ops
                .push((0, "graph_launch".to_string()));
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::GraphDestroy) | Some(GpuSubOpcode::GraphExecDestroy) => {
            let dst = read_reg(state)?;
            let _graph = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::GraphExecUpdate) => {
            let dst = read_reg(state)?;
            let _graph_exec = read_reg(state)?;
            let _graph = read_reg(state)?;
            state
                .gpu_context
                .graph_ops
                .push((0, "graph_exec_update".to_string()));
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Profiling - Stubs
        // ================================================================
        Some(GpuSubOpcode::ProfileRangeStart) => {
            let dst = read_reg(state)?;
            let _name = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::ProfileRangeEnd) => {
            let dst = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::ProfileMarkerPush) => {
            let dst = read_reg(state)?;
            let _name = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::ProfileMarkerPop) => {
            let dst = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Kernel Launch - CPU-fallback stub (flat .vr ABI)
        // ================================================================
        //
        // gpu_launch / gpu_launch_coop take six flat scalar Int args
        // (kernel_id, grid, block, shared_mem, stream, args) and return a
        // status Int — see core/intrinsics/gpu.vr. The carrier wire shape is
        // [dst][kernel_id][grid][block][shared_mem][stream][args]; consume
        // exactly those seven registers (matching emit_intrinsic_gpu_extended
        // and the AOT lowering) and return 0. The interpreter is a CPU
        // fallback with no real device, so no kernel is dispatched. The richer
        // 3-D thread-model simulation in gpu_simulator::GpuThreadContext is
        // only reachable from the structured GpuLaunch encoding (varint
        // kernel_id + [Reg;3] dims + varint arg-count), which no codegen path
        // emits; reviving it needs a dedicated structured-launch intrinsic.
        Some(GpuSubOpcode::Launch) | Some(GpuSubOpcode::LaunchCooperative) => {
            // Flat scalar ABI: [dst][kernel_id][grid][block][shared_mem][stream][args].
            let dst = read_reg(state)?;
            let _kernel_id = read_reg(state)?;
            let _grid = read_reg(state)?;
            let _block = read_reg(state)?;
            let _shared_mem = read_reg(state)?;
            let _stream = read_reg(state)?;
            let _args = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::LaunchMultiDevice) => {
            use super::super::super::gpu_simulator::{
                GpuThreadContext, KernelLaunchParams, SharedMemoryBlock,
            };

            // Read kernel_id (varint)
            let kernel_id = read_varint(state)? as u32;
            // Read devices register (ignored for CPU fallback)
            let _devices = read_reg(state)?;
            // Read grid dimensions (3 registers)
            let grid_x_reg = read_reg(state)?;
            let grid_y_reg = read_reg(state)?;
            let grid_z_reg = read_reg(state)?;
            // Read block dimensions (3 registers)
            let block_x_reg = read_reg(state)?;
            let block_y_reg = read_reg(state)?;
            let block_z_reg = read_reg(state)?;
            // Read shared memory size register
            let shared_mem_reg = read_reg(state)?;
            // Read argument registers (varint count + regs)
            let arg_count = read_varint(state)? as usize;
            let mut arg_regs = Vec::with_capacity(arg_count);
            for _ in 0..arg_count {
                arg_regs.push(read_reg(state)?);
            }

            let caller_base = state.reg_base();

            let grid_dim = [
                state.registers.get(caller_base, grid_x_reg).as_i64().max(1) as u32,
                state.registers.get(caller_base, grid_y_reg).as_i64().max(1) as u32,
                state.registers.get(caller_base, grid_z_reg).as_i64().max(1) as u32,
            ];
            let block_dim = [
                state
                    .registers
                    .get(caller_base, block_x_reg)
                    .as_i64()
                    .max(1) as u32,
                state
                    .registers
                    .get(caller_base, block_y_reg)
                    .as_i64()
                    .max(1) as u32,
                state
                    .registers
                    .get(caller_base, block_z_reg)
                    .as_i64()
                    .max(1) as u32,
            ];
            let shared_mem_size = state
                .registers
                .get(caller_base, shared_mem_reg)
                .as_i64()
                .max(0) as usize;

            let mut arg_values = Vec::with_capacity(arg_count);
            for &reg in &arg_regs {
                arg_values.push(state.registers.get(caller_base, reg));
            }

            let func_id = FunctionId(kernel_id);
            // Unknown kernel function: no-op fall-through (legacy sim path,
            // never emitted by live codegen) — the envelope repositioning
            // below the match keeps the stream coherent either way.
            if let Some(func) = state.module.get_function(func_id) {
                let reg_count = func.register_count;

                let params = KernelLaunchParams {
                    kernel_id,
                    grid_dim,
                    block_dim,
                    shared_mem_size,
                    args: arg_values.iter().map(|v| v.as_i64()).collect(),
                };

                let return_pc = state.pc();
                let prev_gpu_ctx = state.gpu_thread_ctx.take();
                let prev_shared_mem = state.gpu_shared_memory.take();
                let prev_shared_offset = state.gpu_shared_mem_offset;

                let mut current_block: Option<[u32; 3]> = None;
                for (block_id, thread_id) in params.thread_iter() {
                    if current_block.as_ref() != Some(&block_id) {
                        current_block = Some(block_id);
                        state.gpu_shared_memory = Some(SharedMemoryBlock::new(shared_mem_size));
                        state.gpu_shared_mem_offset = 0;
                    }

                    let smem = match state.gpu_shared_memory.as_ref() {
                        Some(m) => m,
                        None => {
                            return Err(InterpreterError::InvalidOperand {
                                message: "GPU shared memory not initialized for kernel launch"
                                    .to_string(),
                            });
                        }
                    };
                    state.gpu_thread_ctx = Some(GpuThreadContext::new(
                        thread_id, block_id, block_dim, grid_dim, smem,
                    ));

                    let entry_depth = state.call_stack.depth();
                    let new_base =
                        state
                            .call_stack
                            .push_frame(func_id, reg_count, return_pc, Reg(0))?;
                    state.registers.push_frame(reg_count);

                    for (i, val) in arg_values.iter().enumerate() {
                        state.registers.set(new_base, Reg(i as u16), *val);
                    }

                    state.set_pc(0);
                    state.record_call();
                    let _result = dispatch_loop_table_with_entry_depth(state, entry_depth)?;
                }

                state.gpu_thread_ctx = prev_gpu_ctx;
                state.gpu_shared_memory = prev_shared_mem;
                state.gpu_shared_mem_offset = prev_shared_offset;
            }
            // PC (frame-pop restored inside the sim) is superseded by the
            // envelope-authoritative repositioning after the match.
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Thread Intrinsics (0xA0-0xAF)
        // ================================================================
        Some(GpuSubOpcode::ThreadIdX) => {
            let dst = read_reg(state)?;
            let val = state
                .gpu_thread_ctx
                .as_ref()
                .map_or(0, |ctx| ctx.thread_id[0] as i64);
            state.set_reg(dst, Value::from_i64(val));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::ThreadIdY) => {
            let dst = read_reg(state)?;
            let val = state
                .gpu_thread_ctx
                .as_ref()
                .map_or(0, |ctx| ctx.thread_id[1] as i64);
            state.set_reg(dst, Value::from_i64(val));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::ThreadIdZ) => {
            let dst = read_reg(state)?;
            let val = state
                .gpu_thread_ctx
                .as_ref()
                .map_or(0, |ctx| ctx.thread_id[2] as i64);
            state.set_reg(dst, Value::from_i64(val));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::BlockIdX) => {
            let dst = read_reg(state)?;
            let val = state
                .gpu_thread_ctx
                .as_ref()
                .map_or(0, |ctx| ctx.block_id[0] as i64);
            state.set_reg(dst, Value::from_i64(val));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::BlockIdY) => {
            let dst = read_reg(state)?;
            let val = state
                .gpu_thread_ctx
                .as_ref()
                .map_or(0, |ctx| ctx.block_id[1] as i64);
            state.set_reg(dst, Value::from_i64(val));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::BlockIdZ) => {
            let dst = read_reg(state)?;
            let val = state
                .gpu_thread_ctx
                .as_ref()
                .map_or(0, |ctx| ctx.block_id[2] as i64);
            state.set_reg(dst, Value::from_i64(val));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::BlockDimX) => {
            let dst = read_reg(state)?;
            let val = state
                .gpu_thread_ctx
                .as_ref()
                .map_or(1, |ctx| ctx.block_dim[0] as i64);
            state.set_reg(dst, Value::from_i64(val));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::BlockDimY) => {
            let dst = read_reg(state)?;
            let val = state
                .gpu_thread_ctx
                .as_ref()
                .map_or(1, |ctx| ctx.block_dim[1] as i64);
            state.set_reg(dst, Value::from_i64(val));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::BlockDimZ) => {
            let dst = read_reg(state)?;
            let val = state
                .gpu_thread_ctx
                .as_ref()
                .map_or(1, |ctx| ctx.block_dim[2] as i64);
            state.set_reg(dst, Value::from_i64(val));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::GridDimX) => {
            let dst = read_reg(state)?;
            let val = state
                .gpu_thread_ctx
                .as_ref()
                .map_or(1, |ctx| ctx.grid_dim[0] as i64);
            state.set_reg(dst, Value::from_i64(val));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::GridDimY) => {
            let dst = read_reg(state)?;
            let val = state
                .gpu_thread_ctx
                .as_ref()
                .map_or(1, |ctx| ctx.grid_dim[1] as i64);
            state.set_reg(dst, Value::from_i64(val));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::GridDimZ) => {
            let dst = read_reg(state)?;
            let val = state
                .gpu_thread_ctx
                .as_ref()
                .map_or(1, |ctx| ctx.grid_dim[2] as i64);
            state.set_reg(dst, Value::from_i64(val));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::SyncThreads) => {
            // No-op in CPU fallback: threads execute sequentially within a block.
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::SyncWarp) => {
            // Read optional mask register
            let _mask = read_reg(state)?;
            // No-op in CPU fallback.
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::WarpSize) => {
            let dst = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(32));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::LinearThreadId) => {
            let dst = read_reg(state)?;
            let val = state
                .gpu_thread_ctx
                .as_ref()
                .map_or(0, |ctx| ctx.linear_thread_id() as i64);
            state.set_reg(dst, Value::from_i64(val));
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Shared Memory Operations (0xB0-0xBF)
        // ================================================================
        Some(GpuSubOpcode::SharedMemAlloc) => {
            let dst = read_reg(state)?;
            let size_reg = read_reg(state)?;
            let caller_base = state.reg_base();
            let size = state.registers.get(caller_base, size_reg).as_i64() as usize;
            let offset = state.gpu_shared_mem_offset;
            state.gpu_shared_mem_offset += size;
            state.set_reg(dst, Value::from_i64(offset as i64));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::SharedMemLoadI64) => {
            let dst = read_reg(state)?;
            let offset_reg = read_reg(state)?;
            let caller_base = state.reg_base();
            let offset = state.registers.get(caller_base, offset_reg).as_i64() as usize;
            let val = state
                .gpu_shared_memory
                .as_ref()
                .and_then(|smem| smem.read_i64(offset))
                .unwrap_or(0);
            state.set_reg(dst, Value::from_i64(val));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::SharedMemStoreI64) => {
            let offset_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;
            let caller_base = state.reg_base();
            let offset = state.registers.get(caller_base, offset_reg).as_i64() as usize;
            let value = state.registers.get(caller_base, value_reg).as_i64();
            if let Some(smem) = state.gpu_shared_memory.as_mut() {
                smem.write_i64(offset, value);
            }
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::SharedMemLoadF64) => {
            let dst = read_reg(state)?;
            let offset_reg = read_reg(state)?;
            let caller_base = state.reg_base();
            let offset = state.registers.get(caller_base, offset_reg).as_i64() as usize;
            let val = state
                .gpu_shared_memory
                .as_ref()
                .and_then(|smem| smem.read_f64(offset))
                .unwrap_or(0.0);
            state.set_reg(dst, Value::from_f64(val));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::SharedMemStoreF64) => {
            let offset_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;
            let caller_base = state.reg_base();
            let offset = state.registers.get(caller_base, offset_reg).as_i64() as usize;
            let value = state.registers.get(caller_base, value_reg).as_f64();
            if let Some(smem) = state.gpu_shared_memory.as_mut() {
                smem.write_f64(offset, value);
            }
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::SharedMemAtomicAddI64) => {
            let dst = read_reg(state)?;
            let offset_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;
            let caller_base = state.reg_base();
            let offset = state.registers.get(caller_base, offset_reg).as_i64() as usize;
            let value = state.registers.get(caller_base, value_reg).as_i64();
            let old = state
                .gpu_shared_memory
                .as_mut()
                .and_then(|smem| smem.atomic_add_i64(offset, value))
                .unwrap_or(0);
            state.set_reg(dst, Value::from_i64(old));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::SharedMemAtomicAddF64) => {
            let dst = read_reg(state)?;
            let offset_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;
            let caller_base = state.reg_base();
            let offset = state.registers.get(caller_base, offset_reg).as_i64() as usize;
            let value = state.registers.get(caller_base, value_reg).as_f64();
            let old = state
                .gpu_shared_memory
                .as_mut()
                .and_then(|smem| smem.atomic_add_f64(offset, value))
                .unwrap_or(0.0);
            state.set_reg(dst, Value::from_f64(old));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::SharedMemAtomicCasI64) => {
            let dst = read_reg(state)?;
            let offset_reg = read_reg(state)?;
            let expected_reg = read_reg(state)?;
            let desired_reg = read_reg(state)?;
            let caller_base = state.reg_base();
            let offset = state.registers.get(caller_base, offset_reg).as_i64() as usize;
            let expected = state.registers.get(caller_base, expected_reg).as_i64();
            let desired = state.registers.get(caller_base, desired_reg).as_i64();
            let old = state
                .gpu_shared_memory
                .as_mut()
                .and_then(|smem| smem.atomic_cas_i64(offset, expected, desired))
                .unwrap_or(0);
            state.set_reg(dst, Value::from_i64(old));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::SharedMemAtomicMaxI64) => {
            let dst = read_reg(state)?;
            let offset_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;
            let caller_base = state.reg_base();
            let offset = state.registers.get(caller_base, offset_reg).as_i64() as usize;
            let value = state.registers.get(caller_base, value_reg).as_i64();
            let old = state
                .gpu_shared_memory
                .as_mut()
                .and_then(|smem| smem.atomic_max_i64(offset, value))
                .unwrap_or(0);
            state.set_reg(dst, Value::from_i64(old));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::SharedMemAtomicMinI64) => {
            let dst = read_reg(state)?;
            let offset_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;
            let caller_base = state.reg_base();
            let offset = state.registers.get(caller_base, offset_reg).as_i64() as usize;
            let value = state.registers.get(caller_base, value_reg).as_i64();
            let old = state
                .gpu_shared_memory
                .as_mut()
                .and_then(|smem| smem.atomic_min_i64(offset, value))
                .unwrap_or(0);
            state.set_reg(dst, Value::from_i64(old));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::SharedMemLoadU32) => {
            let dst = read_reg(state)?;
            let offset_reg = read_reg(state)?;
            let caller_base = state.reg_base();
            let offset = state.registers.get(caller_base, offset_reg).as_i64() as usize;
            let val = state
                .gpu_shared_memory
                .as_ref()
                .and_then(|smem| smem.read_u32(offset))
                .unwrap_or(0);
            state.set_reg(dst, Value::from_i64(val as i64));
            Ok(DispatchResult::Continue)
        }
        Some(GpuSubOpcode::SharedMemStoreU32) => {
            let offset_reg = read_reg(state)?;
            let value_reg = read_reg(state)?;
            let caller_base = state.reg_base();
            let offset = state.registers.get(caller_base, offset_reg).as_i64() as usize;
            let value = state.registers.get(caller_base, value_reg).as_i64() as u32;
            if let Some(smem) = state.gpu_shared_memory.as_mut() {
                smem.write_u32(offset, value);
            }
            Ok(DispatchResult::Continue)
        }

        // ================================================================
        // Peer Access - Stubs
        // ================================================================
        Some(GpuSubOpcode::CanAccessPeer) => {
            let dst = read_reg(state)?;
            let _src_device = read_reg(state)?;
            let _peer_device = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // no peer access in interpreter
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::EnablePeerAccess) | Some(GpuSubOpcode::DisablePeerAccess) => {
            let dst = read_reg(state)?;
            let _src_device = read_reg(state)?;
            let _peer_device = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0)); // success
            Ok(DispatchResult::Continue)
        }

        Some(GpuSubOpcode::GetDeviceProperty) | Some(GpuSubOpcode::SetDeviceFlags) => {
            let dst = read_reg(state)?;
            state.set_reg(dst, Value::from_i64(0));
            Ok(DispatchResult::Continue)
        }

        None => Err(InterpreterError::NotImplemented {
            feature: "unknown GPU sub-opcode",
            opcode: Some(crate::instruction::Opcode::GpuExtended),
        }),
    }
}

// ============================================================================

/// Handler for GpuSync opcode (0xF9).
/// Synchronizes a GPU stream. No-op in interpreter (everything is synchronous).
///
/// Format: `stream:reg`
pub(in super::super) fn handle_gpu_sync(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let _stream = read_reg(state)?;
    // No-op in interpreter - all operations are synchronous
    Ok(DispatchResult::Continue)
}

/// Handler for GpuMemcpy opcode (0xFA).
/// GPU memory copy with direction. Falls back to CPU memcpy in interpreter.
///
/// Format: `dst:reg, src:reg, direction:u8`
pub(in super::super) fn handle_gpu_memcpy(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst_reg = read_reg(state)?;
    let src_reg = read_reg(state)?;
    let _direction = read_u8(state)?; // 0=H2D, 1=D2H, 2=D2D - ignored, all CPU memory

    // In interpreter, dst and src are tensor handles - just copy reference
    let src_val = state.get_reg(src_reg);
    state.set_reg(dst_reg, src_val);
    Ok(DispatchResult::Continue)
}

/// Handler for GpuAlloc opcode (0xFB).
/// GPU memory allocation. Falls back to CPU heap allocation in interpreter.
///
/// Format: `dst:reg, size:reg, device:reg`
pub(in super::super) fn handle_gpu_alloc(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let size_reg = read_reg(state)?;
    let _device_reg = read_reg(state)?; // Ignored in CPU fallback

    let size = state.get_reg(size_reg).as_i64() as usize;
    let alloc_size = if size == 0 { 1 } else { size };
    // Layout-construction failure means the requested size exceeds
    // isize::MAX once aligned. Treat as null pointer (allocation
    // failure) — never silently downgrade to a 1-byte layout, since
    // that would lie about the size to the caller and produce a
    // heap overflow on the first write.
    let layout = match std::alloc::Layout::from_size_align(alloc_size, 8) {
        Ok(l) => l,
        Err(_) => {
            state.set_reg(dst, Value::from_ptr::<u8>(std::ptr::null_mut()));
            return Ok(DispatchResult::Continue);
        }
    };
    let ptr = unsafe { std::alloc::alloc(layout) };
    if !ptr.is_null() {
        state
            .gpu_context
            .allocated_buffers
            .insert(ptr as usize, alloc_size);
    }
    state.set_reg(dst, Value::from_ptr(ptr));
    Ok(DispatchResult::Continue)
}
