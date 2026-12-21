//! System operation handlers for VBC interpreter dispatch.
//!
//! Handles: SyscallLinux (0xE0), Mmap (0xE1), Munmap (0xE2),
//! AtomicLoad (0xE3), AtomicStore (0xE4), AtomicCas (0xE5), AtomicFence (0xE6),
//! IoSubmit (0xE7), IoPoll (0xE8), TlsGet (0xE9), TlsSet (0xEA),
//! GradBegin (0xEB), GradEnd (0xEC), GradCheckpoint (0xED),
//! GradAccumulate (0xEE), GradStop (0xEF)

use super::super::super::autodiff::GradMode as AutodiffGradMode;
use super::super::super::autodiff_record::{begin_recording, finish_recording, reverse_error};
use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use super::super::DispatchResult;
use super::bytecode_io::*;
use crate::types::TypeId;
use crate::value::{Capabilities, Value};

// ============================================================================
// Syscall (0xE0)
// ============================================================================

/// SyscallLinux (0xE0) - Raw syscall with up to 6 arguments.
pub(in super::super) fn handle_syscall(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let mut read_word = || {
        let reg = read_reg(state)?;
        state.get_reg(reg).try_as_i64().ok_or(InterpreterError::TypeMismatch {
            expected: "Int",
            got: "non-integer",
            operation: "raw syscall word",
        })
    };
    let num = read_word()?;
    let mut args = [0usize; 6];
    for arg in &mut args {
        *arg = read_word()? as usize;
    }
    let [a1, a2, a3, a4, a5, a6] = args;

    #[cfg(target_os = "linux")]
    {
        // clone/clone3 would resume the same VM stack and mutable interpreter
        // state in another host thread. Never invoke them without isolation.
        let thread_operation = if num == libc::SYS_clone {
            Some("clone")
        } else if num == libc::SYS_clone3 {
            Some("clone3")
        } else {
            None
        };
        if let Some(operation) = thread_operation {
            return Err(InterpreterError::UnsupportedRuntimeOperation {
                operation: operation.into(),
                reason: "native threads require isolated concurrent VM execution".into(),
            });
        }
        // SAFETY: the raw syscall intrinsic supplies the host ABI words; its
        // caller owns pointer validity. Read the calling thread's errno before
        // performing any further host operation on the failure path.
        let result = unsafe {
            match libc::syscall(num, a1, a2, a3, a4, a5, a6) {
                -1 => -i64::from(*libc::__errno_location()),
                value => value as i64,
            }
        };
        state.set_reg(dst, Value::from_i64(result));
        Ok(DispatchResult::Continue)
    }

    #[cfg(target_os = "macos")]
    {
        let result = unsafe { libc::syscall(num as i32, a1, a2, a3, a4, a5, a6) };
        state.set_reg(dst, Value::from_i64(result as i64));
        Ok(DispatchResult::Continue)
    }

    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        let _ = (dst, num, a1, a2, a3, a4, a5, a6);
        Err(InterpreterError::NotImplemented {
            feature: "syscall: platform not supported",
            opcode: Some(crate::instruction::Opcode::SyscallLinux),
        })
    }
}

// ============================================================================
// Atomic Operations (0xE3-0xE6)
// ============================================================================

/// AtomicLoad (0xE3)
pub(in super::super) fn handle_atomic_load(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let ptr_reg = read_reg(state)?;
    let ordering = read_u8(state)?;
    let size = read_u8(state)?;

    let reference = state.get_reg(ptr_reg);
    let (ptr, storage) = atomic_cell(state, reference, size, Capabilities::READ)?;

    use std::sync::atomic::Ordering;
    let ord = match ordering {
        0 => Ordering::Relaxed,
        1 => Ordering::Acquire,
        2 | 4 => Ordering::SeqCst,
        _ => Ordering::SeqCst,
    };

    // SAFETY: atomic_cell checked the carrier, access, size and alignment.
    let value = unsafe {
        match storage.atomic_width(size) {
            1 => {
                let atomic = &*(ptr as *const std::sync::atomic::AtomicU8);
                atomic.load(ord) as i64
            }
            2 => {
                let atomic = &*(ptr as *const std::sync::atomic::AtomicU16);
                atomic.load(ord) as i64
            }
            4 => {
                let atomic = &*(ptr as *const std::sync::atomic::AtomicU32);
                atomic.load(ord) as i64
            }
            8 => {
                let atomic = &*(ptr as *const std::sync::atomic::AtomicU64);
                IntegerWordStorage::low_bits(storage.decode(atomic.load(ord))?, size)
            }
            _ => {
                return Err(InterpreterError::InvalidOperand {
                    message: format!("invalid atomic size: {}", size),
                });
            }
        }
    };

    state.set_reg(dst, Value::from_i64(value));
    Ok(DispatchResult::Continue)
}

/// A declared record field stores a Value. Static, native and raw allocation
/// cells store machine words, including words whose bits resemble Value tags.
#[derive(Clone, Copy)]
pub(super) enum IntegerWordStorage {
    ValueField,
    MachineWord,
}

impl IntegerWordStorage {
    // A managed slot owns its whole tagged word. Use that same physical
    // atomic width for loads, stores, CAS and RMW, even for narrow payloads.
    fn atomic_width(self, size: u8) -> u8 {
        match self { Self::ValueField => 8, Self::MachineWord => size }
    }

    fn low_bits(value: i64, size: u8) -> i64 {
        (value as u64 & (u64::MAX >> (64 - size * 8))) as i64
    }

    fn stored_operand(self, operand: Value, value: i64, size: u8) -> u64 {
        if size == 8 { return self.encode_operand(operand, value); }
        let payload = Self::low_bits(value, size);
        let shift = 64 - size * 8;
        let signed = (payload << shift) >> shift;
        self.encode(if signed == value { signed } else { payload })
    }

    fn at(state: &InterpreterState, address: usize) -> Self {
        if state.heap.is_exposed_value_field(address) {
            Self::ValueField
        } else {
            Self::MachineWord
        }
    }

    pub(super) fn decode(self, bits: u64) -> InterpreterResult<i64> {
        match self {
            Self::MachineWord => Ok(bits as i64),
            Self::ValueField => {
                Value::from_bits(bits)
                    .try_as_i64()
                    .ok_or(InterpreterError::TypeMismatch {
                        expected: "64-bit integer",
                        got: "non-integer record field",
                        operation: "integer word access",
                    })
            }
        }
    }

    fn encode(self, value: i64) -> u64 {
        match self {
            Self::MachineWord => value as u64,
            Self::ValueField => Value::from_i64(value).bits(),
        }
    }

    pub(super) fn encode_operand(self, operand: Value, integer: i64) -> u64 {
        match self {
            Self::MachineWord => integer as u64,
            Self::ValueField if operand.is_inline_int() || operand.is_boxed_int() => operand.bits(),
            Self::ValueField => Value::from_i64(integer).bits(),
        }
    }
}

/// Resolve native bytes or an initialized VM slot from the reference that owns them.
/// A projection ticket names a live VM slot. Only raw addresses already
/// identify native storage. The returned pointer is used by this instruction
/// before allocating, invoking a callback, or changing the register file.
pub(super) fn integer_cell(
    state: &mut InterpreterState,
    reference: Value,
    size: u8,
    required: u16,
) -> InterpreterResult<(usize, IntegerWordStorage)> {
    scalar_cell(state, reference, size, required, false)
}

fn scalar_cell(
    state: &mut InterpreterState,
    reference: Value,
    size: u8,
    required: u16,
    boolean: bool,
) -> InterpreterResult<(usize, IntegerWordStorage)> {
    use super::cbgr_helpers::{live_register_slot, require_reference_capability};
    use crate::interpreter::heap::ProjectionEncoding;

    if !matches!(size, 1 | 2 | 4 | 8) {
        return Err(InterpreterError::InvalidOperand {
            message: format!("invalid integer cell width: {size}"),
        });
    }
    let (address, storage) =
        if let Some((pointer, encoding)) = state.heap.projection_storage(reference, required)? {
            let storage = match encoding {
                ProjectionEncoding::Value => IntegerWordStorage::ValueField,
                ProjectionEncoding::Native(layout) if if boolean {
                    Some(layout) == crate::interpreter::registers::NativeScalarLayout::declared(TypeId::BOOL)
                } else { layout.is_integer_of_width(size) } => {
                    IntegerWordStorage::MachineWord
                }
                _ if encoding.width() == usize::from(size)
                    && encoding.packed_type().is_some_and(|id| if boolean { id == TypeId::BOOL } else { id.is_integer() }) =>
                {
                    IntegerWordStorage::MachineWord
                }
                _ => {
                    return Err(InterpreterError::InvalidOperand {
                        message: "integer width or type does not match the projected element".into(),
                    });
                }
            };
            (pointer as usize, storage)
        } else if let Some(index) = live_register_slot(state, reference)? {
            require_reference_capability(state, reference, required)?;
            if let Some((ptr, kind, bytes)) = state.registers.exposed_scalar(index) {
                if bytes != size || (kind == crate::module::CType::Bool) != boolean
                    || matches!(kind, crate::module::CType::F32 | crate::module::CType::F64) {
                    return Err(InterpreterError::InvalidOperand {
                        message: "integer width or type differs from the addressed scalar".into(),
                    });
                }
                (ptr as usize, IntegerWordStorage::MachineWord)
            } else {
                let slot = state.registers.live_slot_mut(index).ok_or(InterpreterError::NullPointer)?;
                (std::ptr::from_mut(slot) as usize, IntegerWordStorage::ValueField)
            }
        } else if let Some(slice) = reference.try_as_fat_ref() {
            state.heap.slice_access(slice, required)?;
            if slice.is_empty() {
                return Err(InterpreterError::IndexOutOfBounds { index: 0, length: 0 });
            }
            let storage = match slice.reserved {
                0 if size == 8 => IntegerWordStorage::ValueField,
                width @ (1 | 2 | 4 | 8) if width == u32::from(size) => IntegerWordStorage::MachineWord,
                _ => return Err(InterpreterError::InvalidOperand {
                    message: "integer width or type differs from the slice element".into(),
                }),
            };
            (slice.ptr() as usize, storage)
        } else if reference.is_thin_ref() {
            let snapshot = state.heap.thin_ref(reference)?;
            let address = snapshot.ptr as usize;
            let actual = super::cbgr_helpers::bridge_reference_capabilities(state, snapshot)?;
            if actual.0 & required != required {
                return Err(InterpreterError::CapabilityDenied {
                    required: u64::from(required),
                    actual: u64::from(actual.0),
                });
            }
            if super::cbgr::bridge_extent_room(state, address)
                .is_none_or(|room| room < usize::from(size))
            {
                return Err(InterpreterError::InvalidOperand {
                    message: "integer access exceeds its live allocation".into(),
                });
            }
            (address, IntegerWordStorage::at(state, address))
        } else {
            let address = if reference.is_regular_ptr() {
                let raw_ptr = reference.as_ptr::<u8>();
                if state
                    .heap
                    .contains(raw_ptr as *const crate::interpreter::heap::ObjectHeader)
                {
                    return Err(InterpreterError::TypeMismatch {
                        expected: "integer cell address",
                        got: "managed heap object",
                        operation: "integer cell access",
                    });
                }
                raw_ptr as usize
            } else if reference.is_nil() {
                return Err(InterpreterError::NullPointer);
            } else {
                let raw = reference.try_as_i64().ok_or(InterpreterError::TypeMismatch {
                    expected: "integer cell address",
                    got: "non-address",
                    operation: "integer cell access",
                })?;
                let addr = usize::try_from(raw).map_err(|_| InterpreterError::InvalidOperand {
                    message: "integer cell address is outside the native address range".into(),
                })?;
                if addr >= 0x1000
                    && addr.is_multiple_of(std::mem::align_of::<crate::interpreter::heap::ObjectHeader>())
                    && state
                        .heap
                        .contains(addr as *const crate::interpreter::heap::ObjectHeader)
                {
                    return Err(InterpreterError::TypeMismatch {
                        expected: "integer cell address",
                        got: "managed heap object",
                        operation: "integer cell access",
                    });
                }
                addr
            };
            if let Some((kind, bytes)) = state.registers.exposed_scalar_at(address) {
                if bytes != size
                    || (kind == crate::module::CType::Bool) != boolean
                    || matches!(kind, crate::module::CType::F32 | crate::module::CType::F64)
                {
                    return Err(InterpreterError::InvalidOperand {
                        message: "integer width or type differs from the addressed scalar".into(),
                    });
                }
                (address, IntegerWordStorage::MachineWord)
            } else if state.registers.is_retired_scalar_address(address) {
                return Err(InterpreterError::CbgrViolation {
                    kind: crate::interpreter::error::CbgrViolationKind::UseAfterFree,
                    ptr: address,
                });
            } else {
                (address, IntegerWordStorage::at(state, address))
            }
        };
    if address < 0x1000 {
        return Err(InterpreterError::NullPointer);
    }
    Ok((address, storage))
}

fn atomic_cell(
    state: &mut InterpreterState,
    reference: Value,
    size: u8,
    required: u16,
) -> InterpreterResult<(usize, IntegerWordStorage)> {
    atomic_scalar_cell(state, reference, size, required, false)
}

fn atomic_scalar_cell(
    state: &mut InterpreterState,
    reference: Value,
    size: u8,
    required: u16,
    boolean: bool,
) -> InterpreterResult<(usize, IntegerWordStorage)> {
    let (address, storage) = scalar_cell(state, reference, size, required, boolean)?;
    if !address.is_multiple_of(usize::from(storage.atomic_width(size))) {
        return Err(InterpreterError::InvalidOperand {
            message: format!("misaligned atomic access: ptr=0x{address:x}, size={size}"),
        });
    }
    if matches!(storage, IntegerWordStorage::ValueField) {
        // SAFETY: this live managed cell owns a complete aligned Value.
        // Validate its tag atomically at the same width as all updates.
        let slot = unsafe { &*(address as *const std::sync::atomic::AtomicU64) };
        let value = Value::from_bits(slot.load(std::sync::atomic::Ordering::Relaxed));
        let compatible = if boolean {
            value.is_bool()
        } else if size < 8 {
            value.is_inline_int()
        } else {
            value.try_as_i64().is_some()
        };
        if !compatible {
            return Err(InterpreterError::TypeMismatch {
                expected: if boolean {
                    "Bool"
                } else if size < 8 {
                    "narrow inline integer"
                } else {
                    "64-bit integer"
                },
                got: "incompatible managed slot",
                operation: "atomic access",
            });
        }
    }
    Ok((address, storage))
}

fn atomic_int_operand(
    state: &InterpreterState,
    value: Value,
    size: u8,
    got: &'static str,
    operation: &'static str,
) -> InterpreterResult<i64> {
    if let Some(integer) = value.try_as_i64() {
        return Ok(integer);
    }
    if size == 8 && value.is_regular_ptr() && !value.is_nil() {
        let raw_ptr = value.as_ptr::<u8>();
        if !state
            .heap
            .contains(raw_ptr as *const crate::interpreter::heap::ObjectHeader)
        {
            return Ok(raw_ptr as usize as i64);
        }
    }
    Err(InterpreterError::TypeMismatch {
        expected: "integer",
        got,
        operation,
    })
}

/// AtomicStore (0xE4)
pub(in super::super) fn handle_atomic_store(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let ptr_reg = read_reg(state)?;
    let val_reg = read_reg(state)?;
    let ordering = read_u8(state)?;
    let size = read_u8(state)?;

    let reference = state.get_reg(ptr_reg);
    let operand = state.get_reg(val_reg);
    let val = atomic_int_operand(state, operand, size, "non-integer operand", "atomic store")?;

    let (ptr, storage) = atomic_cell(state, reference, size, Capabilities::WRITE)?;

    use std::sync::atomic::Ordering;
    let ord = match ordering {
        0 => Ordering::Relaxed,
        1 => Ordering::Release,
        2 | 4 => Ordering::SeqCst,
        _ => Ordering::SeqCst,
    };

    // SAFETY: atomic_cell resolved a live cell of the requested width.
    unsafe {
        match storage.atomic_width(size) {
            1 => {
                let atomic = &*(ptr as *const std::sync::atomic::AtomicU8);
                atomic.store(val as u8, ord);
            }
            2 => {
                let atomic = &*(ptr as *const std::sync::atomic::AtomicU16);
                atomic.store(val as u16, ord);
            }
            4 => {
                let atomic = &*(ptr as *const std::sync::atomic::AtomicU32);
                atomic.store(val as u32, ord);
            }
            8 => {
                let atomic = &*(ptr as *const std::sync::atomic::AtomicU64);
                atomic.store(storage.stored_operand(operand, val, size), ord);
            }
            _ => {
                return Err(InterpreterError::InvalidOperand {
                    message: format!("invalid atomic size: {}", size),
                });
            }
        }
    }

    Ok(DispatchResult::Continue)
}

/// AtomicCas (0xE5)
pub(in super::super) fn handle_atomic_cas(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let ptr_reg = read_reg(state)?;
    let expected_reg = read_reg(state)?;
    let desired_reg = read_reg(state)?;
    let ordering = read_u8(state)?;
    let size = read_u8(state)?;

    let reference = state.get_reg(ptr_reg);
    let expected = atomic_int_operand(
        state,
        state.get_reg(expected_reg),
        size,
        "non-integer expected operand",
        "atomic compare-exchange",
    )?;
    let desired_value = state.get_reg(desired_reg);
    let desired = atomic_int_operand(
        state,
        desired_value,
        size,
        "non-integer desired operand",
        "atomic compare-exchange",
    )?;

    let (ptr, storage) = atomic_cell(state, reference, size, Capabilities::READ | Capabilities::WRITE)?;

    use std::sync::atomic::Ordering;
    let (success_ord, failure_ord) = match ordering {
        0 => (Ordering::Relaxed, Ordering::Relaxed),
        1 => (Ordering::Acquire, Ordering::Acquire),
        2 => (Ordering::Release, Ordering::Relaxed),
        3 => (Ordering::AcqRel, Ordering::Acquire),
        4 => (Ordering::SeqCst, Ordering::SeqCst),
        _ => (Ordering::SeqCst, Ordering::SeqCst),
    };

    // SAFETY: atomic_cell resolved a live cell of the requested width.
    let (old_value, success) = unsafe {
        match storage.atomic_width(size) {
            1 => {
                let atomic = &*(ptr as *const std::sync::atomic::AtomicU8);
                match atomic.compare_exchange(
                    expected as u8,
                    desired as u8,
                    success_ord,
                    failure_ord,
                ) {
                    Ok(old) => (old as i64, true),
                    Err(old) => (old as i64, false),
                }
            }
            2 => {
                let atomic = &*(ptr as *const std::sync::atomic::AtomicU16);
                match atomic.compare_exchange(
                    expected as u16,
                    desired as u16,
                    success_ord,
                    failure_ord,
                ) {
                    Ok(old) => (old as i64, true),
                    Err(old) => (old as i64, false),
                }
            }
            4 => {
                let atomic = &*(ptr as *const std::sync::atomic::AtomicU32);
                match atomic.compare_exchange(
                    expected as u32,
                    desired as u32,
                    success_ord,
                    failure_ord,
                ) {
                    Ok(old) => (old as i64, true),
                    Err(old) => (old as i64, false),
                }
            }
            8 => {
                // Equal wide integers can have distinct Value encodings.
                // Compare their complete values, then swap the observed bits.
                let atomic = &*(ptr as *const std::sync::atomic::AtomicU64);
                let replacement = storage.stored_operand(desired_value, desired, size);
                let expected = IntegerWordStorage::low_bits(expected, size);
                let mut raw = atomic.load(failure_ord);
                loop {
                    let observed = IntegerWordStorage::low_bits(storage.decode(raw)?, size);
                    if observed != expected {
                        break (observed, false);
                    }
                    match atomic.compare_exchange(
                        raw,
                        replacement,
                        success_ord,
                        failure_ord,
                    ) {
                        Ok(_) => break (expected, true),
                        Err(actual) => raw = actual,
                    }
                }
            }
            _ => {
                return Err(InterpreterError::InvalidOperand {
                    message: format!("invalid atomic size: {}", size),
                });
            }
        }
    };

    // Pack (old_value, success) as a 2-slot Tuple heap object so
    // the destructuring `let (actual, did_swap) = atomic_cas_*` in
    // user code can Unpack it correctly. The previous convention
    // wrote dst (i64) and dst+1 (Bool) directly, but the codegen
    // for intrinsic call sites doesn't allocate a paired register
    // pair — it allocates ONE dst — so the dst+1 write was
    // unreachable and `did_swap` arrived as nil. Discovered while
    // validating task #39's NaN-box CAS fix: the underlying CAS
    // succeeded but the result tuple destructure read garbage.
    let data_size = 2 * std::mem::size_of::<Value>();
    let obj = state
        .heap
        .alloc_with_init(TypeId::TUPLE, data_size, |_| {})?;
    let data_ptr = obj.data_ptr();
    unsafe {
        let slot_ptr = data_ptr as *mut Value;
        std::ptr::write(slot_ptr, Value::from_i64(old_value));
        std::ptr::write(slot_ptr.add(1), Value::from_bool(success));
    }
    state.set_reg(dst, Value::from_ptr(obj.as_ptr()));
    Ok(DispatchResult::Continue)
}

/// One indivisible operation, returning the old bit pattern. Native
/// subwords use a single hardware operation. An entire managed Value or
/// a wide machine word is updated by retrying against the bits observed.
pub(in super::super) fn handle_atomic_rmw(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    use crate::instruction::AtomicRmwOp;
    use std::sync::atomic::{AtomicI8, AtomicI16, AtomicI32, AtomicU8, AtomicU16, AtomicU32, AtomicU64, Ordering::SeqCst};

    let minor = state.module.header.version_minor;
    let rmw = super::bytecode_io::read_operand(state, |data, offset| {
        let decoded = crate::atomic_rmw::decode(&data[*offset..], minor)?;
        *offset = data.len();
        Ok(decoded)
    })?;
    let crate::atomic_rmw::Operands { dst, ptr, value, op, cell } = rmw;
    let reference = state.get_reg(ptr);
    let incoming = state.get_reg(value);
    let operand = if cell.boolean() {
        incoming
            .try_as_bool()
            .map(i64::from)
            .ok_or(InterpreterError::TypeMismatch {
                expected: "Bool",
                got: "incompatible scalar",
                operation: "atomic RMW",
            })?
    } else {
        atomic_int_operand(state, incoming, cell.width(), "incompatible scalar", "atomic RMW")?
    };
    let (ptr, storage) = atomic_scalar_cell(state, reference, cell.width(),
        Capabilities::READ | Capabilities::WRITE, cell.boolean())?;

    macro_rules! narrow {
        ($atomic:ty, $signed:ty, $word:ty) => {{
            let a = &*(ptr as *const $atomic);
            let v = operand as $word;
            let old = match op {
                AtomicRmwOp::Add => a.fetch_add(v, SeqCst),
                AtomicRmwOp::Sub => a.fetch_sub(v, SeqCst),
                AtomicRmwOp::And => a.fetch_and(v, SeqCst),
                AtomicRmwOp::Or => a.fetch_or(v, SeqCst),
                AtomicRmwOp::Xor => a.fetch_xor(v, SeqCst),
                AtomicRmwOp::Nand => a.fetch_nand(v, SeqCst),
                AtomicRmwOp::Xchg => a.swap(v, SeqCst),
                AtomicRmwOp::UMax => a.fetch_max(v, SeqCst),
                AtomicRmwOp::UMin => a.fetch_min(v, SeqCst),
                AtomicRmwOp::Max => (&*(ptr as *const $signed)).fetch_max(v as _, SeqCst) as $word,
                AtomicRmwOp::Min => (&*(ptr as *const $signed)).fetch_min(v as _, SeqCst) as $word,
            };
            i64::from(old)
        }};
    }

    // SAFETY: atomic_scalar_cell checked access, live storage, width and
    // alignment. Both forms of each narrow atomic have identical layout.
    let old = unsafe {
        match storage.atomic_width(cell.width()) {
            1 => narrow!(AtomicU8, AtomicI8, u8),
            2 => narrow!(AtomicU16, AtomicI16, u16),
            4 => narrow!(AtomicU32, AtomicI32, u32),
            8 => {
                let a = &*(ptr as *const AtomicU64);
                let mut raw = a.load(SeqCst);
                loop {
                    let (current, next) = if cell.boolean() {
                        let current = Value::from_bits(raw).try_as_bool().ok_or(
                            InterpreterError::TypeMismatch {
                                expected: "Bool", got: "non-boolean slot", operation: "atomic exchange",
                            })?;
                        (i64::from(current), incoming.bits())
                    } else {
                        let current = storage.decode(raw)?;
                        (cell.bits(current), storage.encode(cell.update(op, current, operand)))
                    };
                    match a.compare_exchange_weak(raw, next, SeqCst, SeqCst) {
                        Ok(_) => break current,
                        Err(actual) => raw = actual,
                    }
                }
            }
            _ => unreachable!("checked atomic RMW width"),
        }
    };
    state.set_reg(dst, if cell.boolean() { Value::from_bool(old != 0) } else { Value::from_i64(old) });
    Ok(DispatchResult::Continue)
}

/// AtomicFence (0xE6)
pub(in super::super) fn handle_atomic_fence(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let immediate = read_u8(state)?;
    if immediate == 0xff {
        std::hint::spin_loop();
    } else {
        let order = crate::instruction::MemoryOrdering::from_immediate(immediate)
            .ok_or_else(|| invalid_fence_order(i64::from(immediate)))?;
        execute_fence(order, false);
    }
    Ok(DispatchResult::Continue)
}

pub(super) fn invalid_fence_order(value: i64) -> InterpreterError {
    InterpreterError::Panic { message: format!("invalid memory fence ordering {value}") }
}

pub(super) fn execute_fence(order: crate::instruction::MemoryOrdering, compiler_only: bool) {
    use crate::instruction::MemoryOrdering;
    use std::sync::atomic::{Ordering, compiler_fence, fence};
    let ordering = match order {
        MemoryOrdering::Relaxed => return,
        MemoryOrdering::Acquire => Ordering::Acquire,
        MemoryOrdering::Release => Ordering::Release,
        MemoryOrdering::AcqRel => Ordering::AcqRel,
        MemoryOrdering::SeqCst => Ordering::SeqCst,
    };
    if compiler_only { compiler_fence(ordering); } else { fence(ordering); }
}

// ============================================================================
// TLS Operations (0xE9-0xEA)
// ============================================================================

/// TlsGet (0xE9) - Get thread-local storage value
pub(in super::super) fn handle_tls_get(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let slot_reg = read_reg(state)?;

    let slot = state.get_reg(slot_reg).as_i64() as usize;
    let value = state.tls_get(slot).unwrap_or_default();

    state.set_reg(dst, value);
    Ok(DispatchResult::Continue)
}

/// TlsSet (0xEA) - Set thread-local storage value
pub(in super::super) fn handle_tls_set(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let slot_reg = read_reg(state)?;
    let val_reg = read_reg(state)?;

    let slot = state.get_reg(slot_reg).as_i64() as usize;
    let value = state.get_reg(val_reg);

    state.tls_set(slot, value)?;

    Ok(DispatchResult::Continue)
}

// ============================================================================
// Autodiff Operations (0xEB-0xEF)
// ============================================================================

/// GradBegin (0xEB) - Begin a gradient computation scope
///
/// The `wrt` registers name the values being differentiated with respect to.
/// Each becomes a leaf node on the tape, and forward arithmetic records against
/// them until the matching `GradEnd`.
pub(in super::super) fn handle_grad_begin(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    // scope_id and the wrt count are varint-encoded by the serializer
    // (encode_varint / encode_reg_vec at bytecode.rs GradBegin); read them at
    // the same width or the stream desyncs (a 1-byte varint read as 4-byte u32
    // shifted the stream and surfaced as "invalid TypeRef tag" — this handler
    // was never exercised until grad() was wired end-to-end).
    let scope_id = read_varint(state)? as u32;
    let mode_byte = read_u8(state)?;
    let num_wrt = read_varint(state)? as usize;

    let mut wrt = Vec::with_capacity(num_wrt);
    for _ in 0..num_wrt {
        wrt.push(read_reg(state)?);
    }

    let mode = match mode_byte {
        0 => AutodiffGradMode::Reverse,
        1 => AutodiffGradMode::Forward,
        2 => AutodiffGradMode::Auto,
        _ => return Err(reverse_error("invalid gradient mode")),
    };

    begin_recording(state, scope_id, mode, &wrt)?;

    Ok(DispatchResult::Continue)
}

/// GradEnd (0xEC) - Stop recording and hand back a pullback handle
///
/// Reverse mode separates the forward recording from the backward sweep, so
/// this does not run backward. It closes the scope, retains the tape, and
/// writes the handle that reaches it into `handle_reg`; the pullback closure
/// carries that handle to `GRAD_BACKWARD` when it is finally applied to a
/// cotangent seed.
///
/// When the caller supplied explicit gradient destinations, the eager form
/// applies the pullback immediately with a unit seed instead.
pub(in super::super) fn handle_grad_end(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    // Same varint contract as GradBegin (bytecode.rs GradEnd serializer).
    let scope_id = read_varint(state)? as u32;
    let output_reg = read_reg(state)?;
    let handle_reg = read_reg(state)?;
    let num_grads = read_varint(state)? as usize;

    let mut grad_regs = Vec::with_capacity(num_grads);
    for _ in 0..num_grads {
        grad_regs.push(read_reg(state)?);
    }

    let handle = finish_recording(state, scope_id, output_reg, grad_regs.len())?;

    if grad_regs.is_empty() {
        state.set_reg(handle_reg, Value::from_i64(handle as i64));
        return Ok(DispatchResult::Continue);
    }
    let Some(grads) = state.grad_tape.run_pullback(handle, 1.0) else {
        state.grad_tape.release_tape(handle);
        return Err(reverse_error("cannot evaluate the recorded pullback"));
    };
    state.set_reg(handle_reg, Value::from_i64(handle as i64));
    for (reg, value) in grad_regs.into_iter().zip(grads) {
        state.set_reg(reg, Value::from_f64(value));
    }
    Ok(DispatchResult::Continue)
}

/// GradCheckpoint (0xED) - Create a gradient checkpoint
pub(in super::super) fn handle_grad_checkpoint(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    // Varint-encoded by the serializer (bytecode.rs GradCheckpoint), like the
    // other grad scope-ops.
    let _checkpoint_id = read_varint(state)? as u32;
    let num_tensors = read_varint(state)? as usize;

    for _ in 0..num_tensors {
        let _reg = read_reg(state)?;
    }

    let _cp_id = state.grad_tape.checkpoint_all();

    Ok(DispatchResult::Continue)
}

/// GradAccumulate (0xEE) - Accumulate gradients
pub(in super::super) fn handle_grad_accumulate(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;

    let dst_val = state.get_reg(dst);
    let src_val = state.get_reg(src);

    if dst_val.is_int() && src_val.is_int() {
        let dst_i = dst_val.as_i64();
        let src_i = src_val.as_i64();
        state.set_reg(dst, Value::from_i64(dst_i + src_i));
    } else {
        let dst_f = dst_val.as_f64();
        let src_f = src_val.as_f64();
        state.set_reg(dst, Value::from_f64(dst_f + src_f));
    }

    Ok(DispatchResult::Continue)
}

/// GradStop (0xEF) - Stop gradient flow (detach tensor)
pub(in super::super) fn handle_grad_stop(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let src = read_reg(state)?;

    let src_val = state.get_reg(src);
    state.set_reg(dst, src_val);

    Ok(DispatchResult::Continue)
}

// ============================================================================
// Memory Mapping Operations (0xE1-0xE2)
// ============================================================================

/// Mmap (0xE1) - Memory map a region.
#[cfg(target_os = "linux")]
pub(in super::super) fn handle_mmap(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let _addr = read_varint(state)?;
    let _len = read_varint(state)?;
    let _prot = read_varint(state)?;
    let _flags = read_varint(state)?;
    let _fd = read_signed_varint(state)?;
    let _offset = read_varint(state)?;
    state.set_reg(dst, Value::from_i64(0));
    Ok(DispatchResult::Continue)
}

#[cfg(not(target_os = "linux"))]
pub(in super::super) fn handle_mmap(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let _ = read_varint(state)?;
    let _ = read_varint(state)?;
    let _ = read_varint(state)?;
    let _ = read_varint(state)?;
    let _ = read_signed_varint(state)?;
    let _ = read_varint(state)?;
    state.set_reg(dst, Value::from_i64(0));
    Ok(DispatchResult::Continue)
}

/// Munmap (0xE2) - Unmap a memory region.
#[cfg(target_os = "linux")]
pub(in super::super) fn handle_munmap(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let _addr = read_varint(state)?;
    let _len = read_varint(state)?;
    state.set_reg(dst, Value::from_i64(0));
    Ok(DispatchResult::Continue)
}

#[cfg(not(target_os = "linux"))]
pub(in super::super) fn handle_munmap(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let _ = read_varint(state)?;
    let _ = read_varint(state)?;
    state.set_reg(dst, Value::from_i64(0));
    Ok(DispatchResult::Continue)
}

// ============================================================================
// IO Operations (0xE7-0xE8)
// ============================================================================

/// IoSubmit (0xE7) - Submit I/O operation to IOEngine.
pub(in super::super) fn handle_io_submit(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let _ops_reg = read_reg(state)?;
    state.set_reg(dst, Value::from_i64(0));
    Ok(DispatchResult::Continue)
}

/// IoPoll (0xE8) - Poll IOEngine for completions.
pub(in super::super) fn handle_io_poll(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    let dst = read_reg(state)?;
    let _timeout_reg = read_reg(state)?;
    let list_obj = state
        .heap
        .alloc(TypeId::UNIT, 2 * std::mem::size_of::<Value>())?;
    state.record_allocation();
    unsafe {
        let base = list_obj.as_ptr() as *mut Value;
        base.write(Value::from_i64(0));
        base.add(1).write(Value::from_i64(0));
    }
    state.set_reg(dst, Value::from_ptr(list_obj.as_ptr() as *mut u8));
    Ok(DispatchResult::Continue)
}
