//! Bytecode reading helpers for VBC interpreter dispatch.

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use crate::encoding;
use crate::error::VbcResult;
use crate::instruction::{Reg, RegRange};
use crate::types::TypeId;
use crate::value::Value;
use verum_common::List;

// ============================================================================
// Bytecode Reading Helpers (inlined for performance)
// ============================================================================

/// Decode against the active function and publish the new PC only on success.
#[inline(always)]
pub(super) fn read_operand<T>(
    state: &mut InterpreterState,
    decode: impl FnOnce(&[u8], &mut usize) -> VbcResult<T>,
) -> InterpreterResult<T> {
    let pc = state.pc() as usize;
    let bytes = state.operand_bytecode().ok_or_else(|| InterpreterError::InvalidBytecode {
        pc,
        message: "missing current function bytecode".to_string(),
    })?;
    let mut next = pc;
    let value = decode(bytes, &mut next).map_err(|error| InterpreterError::InvalidBytecode {
        pc,
        message: error.to_string(),
    })?;
    // A function descriptor bounds the slice length to u32.
    state.set_pc(next as u32);
    Ok(value)
}

/// Reads a register index from bytecode.
#[inline(always)]
pub(super) fn read_reg(state: &mut InterpreterState) -> InterpreterResult<Reg> {
    read_operand(state, encoding::decode_reg)
}

/// Reads a single byte from bytecode.
#[inline(always)]
pub(super) fn read_u8(state: &mut InterpreterState) -> InterpreterResult<u8> {
    read_operand(state, encoding::decode_u8)
}

/// Reads a signed byte from bytecode.
#[inline(always)]
pub(super) fn read_i8(state: &mut InterpreterState) -> InterpreterResult<i8> {
    Ok(read_u8(state)? as i8)
}

/// Reads a 16-bit unsigned integer from bytecode (little-endian).
#[inline(always)]
pub(super) fn read_u16(state: &mut InterpreterState) -> InterpreterResult<u16> {
    read_operand(state, encoding::decode_u16)
}

/// Reads a 32-bit unsigned integer from bytecode (little-endian).
#[inline(always)]
pub(super) fn read_u32(state: &mut InterpreterState) -> InterpreterResult<u32> {
    read_operand(state, encoding::decode_u32)
}

/// Reads a variable-length unsigned integer (varint) from bytecode.
#[inline(always)]
pub(super) fn read_varint(state: &mut InterpreterState) -> InterpreterResult<u64> {
    read_operand(state, encoding::decode_varint)
}

/// Reads a variable-length signed integer (signed varint) from bytecode.
#[inline(always)]
pub(super) fn read_signed_varint(state: &mut InterpreterState) -> InterpreterResult<i64> {
    read_operand(state, encoding::decode_signed_varint)
}

/// Reads a 64-bit float from bytecode.
#[inline(always)]
pub(super) fn read_f64(state: &mut InterpreterState) -> InterpreterResult<f64> {
    read_operand(state, encoding::decode_f64)
}

/// Reads a register range from bytecode.
#[inline(always)]
pub(super) fn read_reg_range(state: &mut InterpreterState) -> InterpreterResult<RegRange> {
    read_operand(state, encoding::decode_reg_range)
}

/// Decode the full witness using the same structural reader as archive/mono.
/// Runtime dispatch may project a head at its own boundary; witness transport
/// must not erase reference, array, callable, or associated-type structure.
pub(super) fn read_type_ref(state: &mut InterpreterState) -> InterpreterResult<crate::types::TypeRef> {
    read_operand(state, crate::bytecode::decode_type_ref)
}

// ============================================================================
// Tensor Register Helpers
// ============================================================================

/// Shape and index operands read initialized elements through their actual storage owner.
#[derive(Clone, Copy)]
enum TensorIntegerSequence {
    Shape,
    Indices,
}

impl TensorIntegerSequence {
    fn element(self, value: Value) -> InterpreterResult<usize> {
        let n = match self {
            Self::Shape if value.is_int() => usize::try_from(value.as_i128_raw()).ok(),
            // A typed USize occupies the register's integer bits. A negative signed
            // dimension has a different contract and is refused by the shape arm.
            Self::Indices if value.is_int() && !value.is_boxed_i128() => {
                usize::try_from(value.as_i64() as u64).ok()
            }
            _ => None,
        };
        n.ok_or_else(|| InterpreterError::InvalidOperand {
            message: match self {
                Self::Shape => "tensor shape requires nonnegative integer dimensions",
                Self::Indices => "index tensor requires USize elements",
            }.into(),
        })
    }

    fn check_length(self, len: usize) -> InterpreterResult<()> {
        use crate::interpreter::tensor::MAX_DIMS;
        match self {
            Self::Shape if len > MAX_DIMS => Err(InterpreterError::InvalidOperand {
                message: format!("tensor rank exceeds {MAX_DIMS}"),
            }),
            Self::Indices if len > verum_common::layout::MAX_ALLOCATION_SIZE / size_of::<u64>() => {
                Err(InterpreterError::InvalidOperand { message: "index tensor exceeds allocation limit".into() })
            }
            _ => Ok(()),
        }
    }

    fn read(self, state: &InterpreterState, reg: Reg) -> InterpreterResult<List<usize>> {
        use super::{cbgr_helpers::read_live_reference, list_storage, memory_collections};
        let value = read_live_reference(state, state.get_reg(reg))?;
        if matches!(self, Self::Shape) && value.is_int() {
            return Ok(List::from_iter([self.element(value)?]));
        }
        if let Some(len) = state.heap.projection_len(value)? {
            self.check_length(len)?;
            return (0..len).map(|i| self.element(state.heap.read_projected_index(value, i)?)).collect();
        }
        if let Some(slice) = value.try_as_fat_ref() {
            state.heap.readable_slice_access(slice)?;
            let len = usize::try_from(slice.len()).map_err(|_| InterpreterError::InvalidOperand {
                message: "tensor sequence length exceeds addressable storage".into(),
            })?;
            self.check_length(len)?;
            if len != 0 && slice.ptr().is_null() { return Err(InterpreterError::NullPointer); }
            return (0..len).map(|i| self.element(memory_collections::fat_ref_read_element(&slice, i))).collect();
        }
        if !value.is_regular_ptr() || !state.heap.contains(value.as_ptr()) {
            return Err(InterpreterError::InvalidOperand {
                message: match self {
                    Self::Shape => "expected a tensor shape sequence or a single dimension",
                    Self::Indices => "expected a live USize sequence for an index tensor",
                }.into(),
            });
        }
        if let Some((data, len, encoding)) = state.heap.array_copy_view(value)? {
            self.check_length(len)?;
            return (0..len).map(|i| {
                // SAFETY: the live owner established the encoding and initialized extent.
                self.element(unsafe { encoding.read(data, i) })
            }).collect();
        }
        let mut elements = List::new();
        while let Some(element) = list_storage::iteration_element(state, value, elements.len())? {
            self.check_length(elements.len() + 1)?;
            elements.push(self.element(element)?);
        }
        Ok(elements)
    }
}

pub(super) fn extract_shape_from_register(state: &InterpreterState, reg: Reg) -> InterpreterResult<List<usize>> {
    TensorIntegerSequence::Shape.read(state, reg)
}

pub(super) fn extract_indices_from_register(state: &InterpreterState, reg: Reg) -> InterpreterResult<List<usize>> {
    TensorIntegerSequence::Indices.read(state, reg)
}

/// Extracts a list of f64 values from a register.
/// If the register contains an integer, returns a single-element list.
pub(super) fn extract_f64_list_from_register(
    state: &InterpreterState,
    reg: Reg,
) -> InterpreterResult<Vec<f64>> {
    let val = state.get_reg(reg);

    if val.is_int() {
        return Ok(vec![val.as_i64() as f64]);
    }
    if val.is_float() {
        return Ok(vec![val.as_f64()]);
    }

    if val.is_ptr() {
        let ptr = val.as_ptr::<u8>();
        if ptr.is_null() {
            return Ok(vec![]);
        }
        let header = unsafe { &*(ptr as *const crate::interpreter::heap::ObjectHeader) };
        if header.type_id == TypeId::LIST {
            let data_ptr =
                unsafe { ptr.add(crate::interpreter::heap::OBJECT_HEADER_SIZE) as *const Value };
            let len = unsafe { (*data_ptr).as_i64() } as usize;
            let backing_ptr = unsafe { (*data_ptr.add(2)).as_ptr::<u8>() };
            if !backing_ptr.is_null() {
                let backing_header =
                    unsafe { &*(backing_ptr as *const crate::interpreter::heap::ObjectHeader) };
                let elem_ptr = unsafe {
                    backing_ptr.add(crate::interpreter::heap::OBJECT_HEADER_SIZE) as *const Value
                };
                let max_len = len.min(backing_header.size as usize / std::mem::size_of::<Value>());
                let mut values = Vec::with_capacity(max_len);
                for i in 0..max_len {
                    let elem = unsafe { *elem_ptr.add(i) };
                    if !elem.is_int() {
                        values.push(elem.as_f64());
                    } else {
                        values.push(elem.as_i64() as f64);
                    }
                }
                return Ok(values);
            }
        }
    }

    Ok(vec![])
}
