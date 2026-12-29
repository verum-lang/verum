//! Checked byte ranges shared by the memory opcodes and first-class calls.

use super::{
    cbgr, cbgr_helpers,
    ffi_extended::{MAX_FFI_ALLOCATION_SIZE, cbgr_user_header_generation},
    mem_extended::raw_word_access,
    system::{IntegerWordStorage, integer_cell},
};
use crate::{
    instruction::{MemSubOpcode, SystemSubOpcode},
    interpreter::{InterpreterError, InterpreterResult, InterpreterState},
    value::{Capabilities, ThinRef, Value},
};

pub(super) fn accepts_declaration(declaration: &crate::module::FunctionDescriptor) -> bool {
    let int = crate::TypeRef::Concrete(crate::TypeId::INT);
    declaration.requires_intrinsic_implementation()
        && !declaration.is_generic
        && !declaration.is_generator
        && !declaration
            .properties
            .contains(crate::types::PropertySet::ASYNC)
        && declaration.contexts.is_empty()
        && declaration.params.len() == 3
        && declaration.params.iter().all(|param| param.type_ref == int)
        && declaration.return_type == int
        && declaration
            .semantic_return
            .as_ref()
            .is_none_or(|ty| ty == &int)
        && declaration.semantic_params.as_ref().is_none_or(|params| {
            params.len() == 3 && params.iter().all(|ty| ty.as_ref() == Some(&int))
        })
}

fn invalid(message: &str) -> InterpreterError {
    InterpreterError::InvalidOperand {
        message: message.into(),
    }
}

struct Span {
    original: Value,
    address: usize,
    packed: bool,
}

impl Span {
    fn byte(&self, offset: usize) -> Value {
        // Preserve the reference's capabilities and storage encoding. A
        // multi-byte span has already been checked against its whole grant.
        if offset == 0 {
            self.original
        } else {
            Value::from_ptr((self.address + offset) as *mut u8)
        }
    }
}

pub(super) fn require(actual: u16, required: u16) -> InterpreterResult<()> {
    if actual & required != required {
        return Err(InterpreterError::CapabilityDenied {
            required: required.into(),
            actual: actual.into(),
        });
    }
    Ok(())
}

/// A descriptor's byte bounds do not imply permission to access the
/// allocation. Check the current CBGR owner, including for interior bytes.
pub(super) fn check_bridge_access(
    state: &InterpreterState,
    base: usize,
    required: u16,
) -> InterpreterResult<()> {
    if let Some((generation, epoch)) = cbgr_user_header_generation(state, base as i64) {
        let owner = ThinRef::new(base as *mut u8, generation, epoch, Capabilities::FULL);
        let access = cbgr_helpers::bridge_reference_capabilities(state, owner)?;
        require(access.0, required)?;
        cbgr::validate_reference(state, Value::from_ptr(owner.ptr))?;
    }
    Ok(())
}

fn extent(room: usize, count: usize) -> InterpreterResult<()> {
    if room < count {
        return Err(invalid("byte span exceeds live storage"));
    }
    Ok(())
}

/// Resolve the actual carrier, never the integer stored *in* a borrowed
/// scalar. Only a complete live native byte range authorizes a bulk transfer.
fn span(
    state: &mut InterpreterState,
    original: Value,
    count: usize,
    required: u16,
) -> InterpreterResult<Span> {
    if original.is_boxed_i128() {
        return Err(invalid("byte span requires a native address"));
    }
    let (address, storage) = integer_cell(state, original, 1, required)?;
    let end = address
        .checked_add(count)
        .filter(|end| Value::from_exposed_address((end - 1) as u128).is_some())
        .ok_or_else(|| invalid("byte span address overflow"))?;
    let pointer = address as *mut u8;
    let mut packed = false;
    let managed = matches!(storage, IntegerWordStorage::ValueField);
    if managed
        || original.is_projected_slot()
        || original.is_cbgr_regref()
        || state.registers.exposed_scalar_at(address).is_some()
    {
        // Element tickets and register references grant one logical scalar.
        // A tagged slot must be decoded and re-encoded even for a single byte.
        extent(1, count)?;
    }
    if let Some(slice) = original.try_as_fat_ref() {
        // integer_cell validated the byte stride, owner and requested grant.
        if slice.len() < count as u64 {
            return Err(invalid("byte span exceeds the slice length"));
        }
        packed = slice.offset != 0;
    }
    if let Some(cell) = state.static_scalars.at_address(pointer) {
        extent(cell.native_layout().width(), count)?;
        packed = true;
    }
    if let Some(object) = state.heap.get_object(pointer) {
        let header = object.header();
        require(header.capabilities, required)?;
        extent(header.size as usize, count)?;
        packed = crate::interpreter::heap::typed_array_element_spec(header.type_id).is_some();
    }
    if let Some((base, len)) = cbgr::bridge_extent(state, address) {
        extent(len - (address - base), count)?;
        check_bridge_access(state, base, required)?;
        packed = !state.heap.has_projections(base) && !state.source_heap_slots.contains_key(&base);
    } else {
        if let Some((&base, &len)) = state.cbgr_bridge_extents.entries().range(..=address).next_back()
            && address - base == len
        {
            return Err(invalid("byte span begins one past live storage"));
        }
        if let Some((&next, _)) = state.cbgr_bridge_extents.entries().range(address..).next() {
            let header = if cbgr_user_header_generation(state, next as i64).is_some() {
                verum_common::layout::ALLOCATION_HEADER_SIZE as usize
            } else {
                0
            };
            if end > next.saturating_sub(header) {
                return Err(invalid("byte span crosses an allocation boundary"));
            }
        }
    }
    Ok(Span {
        original,
        address,
        packed: packed && !managed,
    })
}

pub(super) fn execute(
    state: &mut InterpreterState,
    op: SystemSubOpcode,
    [destination, operand, length]: [Value; 3],
) -> InterpreterResult<Value> {
    use SystemSubOpcode::{CMemcpy, CMemmove, CMemset};
    let size = length
        .try_as_u64_bits()
        .ok_or_else(|| invalid("byte span size requires a machine integer"))? as i64;
    if size < 0 || size as u64 > MAX_FFI_ALLOCATION_SIZE as u64 {
        return Err(InterpreterError::InvalidOperand {
            message: format!(
                "{op:?}: size {size} exceeds maximum {MAX_FFI_ALLOCATION_SIZE} or is negative"
            ),
        });
    }
    let count = size as usize;
    if count == 0 {
        return Ok(destination);
    }
    let source = match op {
        CMemcpy | CMemmove => Some(span(state, operand, count, Capabilities::READ)?),
        CMemset => None,
        _ => return Err(invalid("invalid byte span operation")),
    };
    let fill = if source.is_none() {
        operand
            .try_as_u64_bits()
            .ok_or_else(|| invalid("byte fill requires an integer"))? as u8
    } else {
        0
    };
    let dst = span(state, destination, count, Capabilities::WRITE)?;
    if op == CMemcpy
        && source
            .as_ref()
            .is_some_and(|src| dst.address.abs_diff(src.address) < count)
    {
        return Err(invalid("CMemcpy requires non-overlapping byte spans"));
    }
    if op == CMemcpy && let Some(src) = source.as_ref() {
        super::memory_collections::Locals::text_copied(state, src.address, dst.address, count);
    }
    if dst.packed && source.as_ref().is_none_or(|src| src.packed) {
        // SAFETY: both complete byte ranges have been validated with their
        // respective permissions. No call or allocation can retire either
        // before use. copy handles all memmove overlap directions.
        unsafe {
            let out = dst.address as *mut u8;
            if let Some(src) = source {
                std::ptr::copy(src.address as *const u8, out, count);
            } else {
                out.write_bytes(fill, count);
            }
        }
    } else {
        // A foreign raw buffer has no VM extent. Its validity is still the
        // unsafe caller's contract. Retain the exact per-byte checks and
        // representation rules of the fixed-width operations in this case.
        let backwards =
            op == CMemmove && source.as_ref().is_some_and(|src| dst.address > src.address);
        for step in 0..count {
            let index = if backwards { count - step - 1 } else { step };
            let value = if let Some(src) = &source {
                raw_word_access(
                    state,
                    MemSubOpcode::RawLoadU8.to_byte(),
                    src.byte(index),
                    None,
                )?
            } else {
                Value::from_i64(i64::from(fill))
            };
            raw_word_access(
                state,
                MemSubOpcode::RawStoreU8.to_byte(),
                dst.byte(index),
                Some(value),
            )?;
        }
    }
    Ok(destination)
}
