//! Bytecode reading helpers for VBC interpreter dispatch.

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::state::InterpreterState;
use crate::encoding;
use crate::error::VbcResult;
use crate::instruction::{Reg, RegRange};
use crate::value::Value;
use verum_common::List;

// ============================================================================
// Bytecode Reading Helpers (inlined for performance)
// ============================================================================

/// Decode against the active function and publish the new PC only on success.
///
/// Uses `InterpreterState::cached_function_bytecode` to avoid repeated `Arc`
/// derefs and `FunctionDescriptor` lookups across operands of an instruction.
#[inline(always)]
pub(super) fn read_operand<T>(
    state: &mut InterpreterState,
    decode: impl FnOnce(&[u8], &mut usize) -> VbcResult<T>,
) -> InterpreterResult<T> {
    read_operand_group(state, |bytes, next, _| decode(bytes, next))
}

/// Read adjacent operands from a single bounded slice. The third argument
/// tracks the beginning of the current operand, so a partial decode leaves
/// the frame and the diagnostic at the same PC as individual reads.
#[inline(always)]
pub(super) fn read_operand_group<T>(
    state: &mut InterpreterState,
    decode: impl FnOnce(&[u8], &mut usize, &mut usize) -> VbcResult<T>,
) -> InterpreterResult<T> {
    let (func_id, pc, operand_end) = match state.call_stack.current() {
        Some(frame) => (frame.function, frame.pc as usize, frame.operand_end as usize),
        None => {
            return Err(InterpreterError::InvalidBytecode {
                pc: 0,
                message: "missing current function bytecode".to_string(),
            });
        }
    };
    let bytes = state.cached_function_bytecode(func_id).ok_or_else(|| {
        InterpreterError::InvalidBytecode {
            pc,
            message: "missing current function bytecode".to_string(),
        }
    })?;
    let limit = operand_end.min(bytes.len());
    let mut next = pc;
    let mut operand_pc = pc;
    let value = match decode(&bytes[..limit], &mut next, &mut operand_pc) {
        Ok(value) => value,
        Err(error) => {
            if operand_pc != pc {
                state.call_stack.set_pc(operand_pc as u32);
            }
            return Err(InterpreterError::InvalidBytecode {
                pc: operand_pc,
                message: error.to_string(),
            });
        }
    };
    // A function descriptor bounds the slice length to u32.
    state.call_stack.set_pc(next as u32);
    Ok(value)
}

/// Decode a direct Call, including wide registers and multi-byte function IDs.
#[inline]
pub(super) fn read_call_operands(
    state: &mut InterpreterState,
) -> InterpreterResult<(Reg, crate::module::FunctionId, RegRange)> {
    read_operand_group(state, |bytes, next, operand_pc| {
        let dst = encoding::decode_reg(bytes, next)?;
        *operand_pc = *next;
        let function = crate::module::FunctionId(crate::bytecode::decode_call_target(bytes, next)?);
        *operand_pc = *next;
        let args = encoding::decode_reg_range(bytes, next)?;
        Ok((dst, function, args))
    })
}

/// Reads two consecutive register indices with a single cached-slice check.
///
/// Fast-paths 1-byte register indices (`r0..r127`) and falls back to `read_reg`
/// for 2-byte registers or boundary/error cases (preserving exact error PCs).
#[inline(always)]
pub(super) fn read_reg2(state: &mut InterpreterState) -> InterpreterResult<(Reg, Reg)> {
    if let Some(pair) = read_reg2_fast(state) {
        return Ok(pair);
    }
    let r0 = read_reg(state)?;
    let r1 = read_reg(state)?;
    Ok((r0, r1))
}

/// Zero-Result fast decoder for a single 1-byte register (`r0..r127`) used by
/// native 1-byte [`DispatchStatus`] hot handlers (T6604). Returns `None` on
/// wide registers or truncated bytecode without advancing `pc`.
#[inline(always)]
pub(super) fn read_reg1_fast(state: &mut InterpreterState) -> Option<Reg> {
    let frame = state.call_stack.current()?;
    let func_id = frame.function;
    let pc = frame.pc as usize;
    let operand_end = frame.operand_end as usize;
    let bytes = state.cached_function_bytecode(func_id)?;
    let limit = operand_end.min(bytes.len());
    if pc < limit {
        let b0 = bytes[pc];
        if b0 & 0x80 == 0 {
            state.call_stack.set_pc((pc + 1) as u32);
            return Some(Reg(b0 as u16));
        }
    }
    None
}

/// Zero-Result fast decoder for two 1-byte registers (`r0..r127`) (T6604).
#[inline(always)]
pub(super) fn read_reg2_fast(state: &mut InterpreterState) -> Option<(Reg, Reg)> {
    let frame = state.call_stack.current()?;
    let func_id = frame.function;
    let pc = frame.pc as usize;
    let operand_end = frame.operand_end as usize;
    let bytes = state.cached_function_bytecode(func_id)?;
    let limit = operand_end.min(bytes.len());
    if pc + 2 <= limit {
        let b0 = bytes[pc];
        let b1 = bytes[pc + 1];
        if (b0 | b1) & 0x80 == 0 {
            state.call_stack.set_pc((pc + 2) as u32);
            return Some((Reg(b0 as u16), Reg(b1 as u16)));
        }
    }
    None
}

/// Zero-Result fast decoder for three 1-byte registers (`r0..r127`) (T6604).
#[inline(always)]
pub(super) fn read_reg3_fast(state: &mut InterpreterState) -> Option<(Reg, Reg, Reg)> {
    let frame = state.call_stack.current()?;
    let func_id = frame.function;
    let pc = frame.pc as usize;
    let operand_end = frame.operand_end as usize;
    let bytes = state.cached_function_bytecode(func_id)?;
    let limit = operand_end.min(bytes.len());
    if pc + 3 <= limit {
        let b0 = bytes[pc];
        let b1 = bytes[pc + 1];
        let b2 = bytes[pc + 2];
        if (b0 | b1 | b2) & 0x80 == 0 {
            state.call_stack.set_pc((pc + 3) as u32);
            return Some((Reg(b0 as u16), Reg(b1 as u16), Reg(b2 as u16)));
        }
    }
    None
}

/// Zero-Result fast decoder for `(1-byte reg, i8)` (`LoadSmallI`) (T6604).
#[inline(always)]
pub(super) fn read_reg_i8_fast(state: &mut InterpreterState) -> Option<(Reg, i8)> {
    let frame = state.call_stack.current()?;
    let func_id = frame.function;
    let pc = frame.pc as usize;
    let operand_end = frame.operand_end as usize;
    let bytes = state.cached_function_bytecode(func_id)?;
    let limit = operand_end.min(bytes.len());
    if pc + 2 <= limit {
        let b0 = bytes[pc];
        if b0 & 0x80 == 0 {
            let imm = bytes[pc + 1] as i8;
            state.call_stack.set_pc((pc + 2) as u32);
            return Some((Reg(b0 as u16), imm));
        }
    }
    None
}

/// Zero-Result fast decoder for `(1-byte reg, le f64 bits)` (`LoadF`) (T6604).
#[inline(always)]
pub(super) fn read_reg_f64_bits_fast(state: &mut InterpreterState) -> Option<(Reg, u64)> {
    let frame = state.call_stack.current()?;
    let func_id = frame.function;
    let pc = frame.pc as usize;
    let operand_end = frame.operand_end as usize;
    let bytes = state.cached_function_bytecode(func_id)?;
    let limit = operand_end.min(bytes.len());
    if pc + 9 <= limit {
        let b0 = bytes[pc];
        if b0 & 0x80 == 0 {
            let mut raw = [0u8; 8];
            raw.copy_from_slice(&bytes[pc + 1..pc + 9]);
            state.call_stack.set_pc((pc + 9) as u32);
            return Some((Reg(b0 as u16), u64::from_le_bytes(raw)));
        }
    }
    None
}

/// Zero-Result fast decoder for `(u8 sub_op/mode, 1-byte dst, 1-byte src)` (T6604).
#[inline(always)]
pub(super) fn read_u8_reg2_fast(state: &mut InterpreterState) -> Option<(u8, Reg, Reg)> {
    let frame = state.call_stack.current()?;
    let func_id = frame.function;
    let pc = frame.pc as usize;
    let operand_end = frame.operand_end as usize;
    let bytes = state.cached_function_bytecode(func_id)?;
    let limit = operand_end.min(bytes.len());
    if pc + 3 <= limit {
        let sub = bytes[pc];
        let b1 = bytes[pc + 1];
        let b2 = bytes[pc + 2];
        if (b1 | b2) & 0x80 == 0 {
            state.call_stack.set_pc((pc + 3) as u32);
            return Some((sub, Reg(b1 as u16), Reg(b2 as u16)));
        }
    }
    None
}

/// Zero-Result fast decoder for `(1-byte reg, 1-byte signed zigzag varint)` (`LoadI`) (T6604).
#[inline(always)]
pub(super) fn read_reg_svarint1_fast(state: &mut InterpreterState) -> Option<(Reg, i64)> {
    let frame = state.call_stack.current()?;
    let func_id = frame.function;
    let pc = frame.pc as usize;
    let operand_end = frame.operand_end as usize;
    let bytes = state.cached_function_bytecode(func_id)?;
    let limit = operand_end.min(bytes.len());
    if pc + 2 <= limit {
        let b0 = bytes[pc];
        let b1 = bytes[pc + 1];
        if (b0 | b1) & 0x80 == 0 {
            let zz = b1 as u64;
            let val = ((zz >> 1) as i64) ^ -((zz & 1) as i64);
            state.call_stack.set_pc((pc + 2) as u32);
            return Some((Reg(b0 as u16), val));
        }
    }
    None
}

/// Decode a 1-byte signed zigzag branch offset (`-64..=63`) without touching `Result` (T6604).
#[inline(always)]
pub(super) fn read_branch_offset1_fast(state: &mut InterpreterState) -> Option<i32> {
    let frame = state.call_stack.current()?;
    let func_id = frame.function;
    let pc = frame.pc as usize;
    let operand_end = frame.operand_end as usize;
    let bytes = state.cached_function_bytecode(func_id)?;
    let limit = operand_end.min(bytes.len());
    if pc < limit {
        let b0 = bytes[pc];
        if b0 & 0x80 == 0 {
            let zz = b0 as u32;
            let off = ((zz >> 1) as i32) ^ -((zz & 1) as i32);
            state.call_stack.set_pc((pc + 1) as u32);
            return Some(off);
        }
    }
    None
}

/// Decode `(1-byte reg, 1-byte signed zigzag branch offset)` (`JmpIf`, `JmpIfNot`) (T6604).
#[inline(always)]
pub(super) fn read_reg_branch1_fast(state: &mut InterpreterState) -> Option<(Reg, i32)> {
    let frame = state.call_stack.current()?;
    let func_id = frame.function;
    let pc = frame.pc as usize;
    let operand_end = frame.operand_end as usize;
    let bytes = state.cached_function_bytecode(func_id)?;
    let limit = operand_end.min(bytes.len());
    if pc + 2 <= limit {
        let b0 = bytes[pc];
        let b1 = bytes[pc + 1];
        if (b0 | b1) & 0x80 == 0 {
            let zz = b1 as u32;
            let off = ((zz >> 1) as i32) ^ -((zz & 1) as i32);
            state.call_stack.set_pc((pc + 2) as u32);
            return Some((Reg(b0 as u16), off));
        }
    }
    None
}

/// Decode `(1-byte reg, 1-byte reg, 1-byte signed zigzag branch offset)` (`JmpEq`..`JmpGe`) (T6604).
#[inline(always)]
pub(super) fn read_reg2_branch1_fast(state: &mut InterpreterState) -> Option<(Reg, Reg, i32)> {
    let frame = state.call_stack.current()?;
    let func_id = frame.function;
    let pc = frame.pc as usize;
    let operand_end = frame.operand_end as usize;
    let bytes = state.cached_function_bytecode(func_id)?;
    let limit = operand_end.min(bytes.len());
    if pc + 3 <= limit {
        let b0 = bytes[pc];
        let b1 = bytes[pc + 1];
        let b2 = bytes[pc + 2];
        if (b0 | b1 | b2) & 0x80 == 0 {
            let zz = b2 as u32;
            let off = ((zz >> 1) as i32) ^ -((zz & 1) as i32);
            state.call_stack.set_pc((pc + 3) as u32);
            return Some((Reg(b0 as u16), Reg(b1 as u16), off));
        }
    }
    None
}

/// The first operand is always a register. Keep these decoders independent
/// of the frame so a prepared instruction can use the same bounded slice.
#[inline(always)]
fn decode_triple<B, C>(
    bytes: &[u8],
    next: &mut usize,
    operand_pc: &mut usize,
    second: impl FnOnce(&[u8], &mut usize) -> VbcResult<B>,
    third: impl FnOnce(&[u8], &mut usize) -> VbcResult<C>,
) -> VbcResult<(Reg, B, C)> {
    *operand_pc = *next;
    let a = encoding::decode_reg(bytes, next)?;
    *operand_pc = *next;
    let b = second(bytes, next)?;
    *operand_pc = *next;
    let c = third(bytes, next)?;
    Ok((a, b, c))
}

#[inline]
pub(super) fn decode_get_field(
    bytes: &[u8],
    next: &mut usize,
    operand_pc: &mut usize,
) -> VbcResult<(Reg, Reg, usize)> {
    let (dst, obj, field) = decode_triple(
        bytes, next, operand_pc, encoding::decode_reg, crate::bytecode::decode_field_index,
    )?;
    Ok((dst, obj, field as usize))
}

#[inline]
pub(super) fn decode_set_field(
    bytes: &[u8],
    next: &mut usize,
    operand_pc: &mut usize,
) -> VbcResult<(Reg, usize, Reg)> {
    let (obj, field, value) = decode_triple(
        bytes, next, operand_pc, crate::bytecode::decode_field_index, encoding::decode_reg,
    )?;
    Ok((obj, field as usize, value))
}

/// The short form needs one bounds check. A wide or incomplete triple
/// still reports the start of the exact operand that failed.
#[inline(always)]
pub(super) fn decode_reg3(
    bytes: &[u8],
    next: &mut usize,
    operand_pc: &mut usize,
) -> VbcResult<(Reg, Reg, Reg)> {
    if let Some(&[a, b, c]) = bytes.get(*next..).and_then(|tail| tail.first_chunk::<3>())
        && (a | b | c) & 0x80 == 0
    {
        *next += 3;
        return Ok((Reg(a.into()), Reg(b.into()), Reg(c.into())));
    }
    decode_triple(bytes, next, operand_pc, encoding::decode_reg, encoding::decode_reg)
}

#[inline(always)]
pub(super) fn read_reg3(state: &mut InterpreterState) -> InterpreterResult<(Reg, Reg, Reg)> {
    read_operand_group(state, decode_reg3)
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

/// Read the full unsigned count before reserving space for CallG or its sidecar.
#[inline]
pub(super) fn read_witness_count(state: &mut InterpreterState) -> InterpreterResult<usize> {
    let count = read_varint(state)?;
    crate::mono::checked_witness_count(count).map_err(|error| InterpreterError::InvalidBytecode {
        pc: state.pc() as usize,
        message: error.to_string(),
    })
}

/// Cached `SetCallWitness` reader: closed concrete witness lists (e.g.
/// `[Text, Int]` for `Map.get`/`Map.insert`) are linked in `typed_sites` on
/// first visit so subsequent visits clone the shared `Arc<[TypeRef]>` in O(1)
/// with zero bytecode decoding or `List<TypeRef>` heap allocation.
pub(super) fn read_set_call_witnesses(
    state: &mut InterpreterState,
) -> InterpreterResult<crate::interpreter::WitnessTable> {
    use super::typed_sites::{Action, Site};
    use crate::interpreter::{WitnessTable, bound_cache::prefix::Site as BoundSite};
    use crate::types::{TypeId, TypeRef};

    let site = Site::current(state);
    if let Some((next, _, Action::CallWitness(table))) = site.and_then(|s| s.lookup(state)) {
        state.set_pc(next);
        return Ok(WitnessTable::Shared(table));
    }

    let count = read_witness_count(state)?;
    let is_cacheable = |ty: &TypeRef| {
        BoundSite::accepts(ty) && !matches!(ty, TypeRef::Instantiated { base: TypeId::ARRAY, .. })
    };
    if count == 1 {
        let ty = read_type_ref(state)?;
        if let Some(table) = forwarded_witness(state, &ty) {
            return Ok(table);
        }
        let cacheable = is_cacheable(&ty);
        let resolved = state.resolve_generic_witness(&ty)?;
        if cacheable && let Some(site) = site {
            let arc: std::sync::Arc<[TypeRef]> = std::sync::Arc::from([resolved]);
            site.link(state, Reg(0), Action::CallWitness(arc.clone()));
            return Ok(WitnessTable::Shared(arc));
        }
        return Ok([resolved].into());
    }
    let mut resolved = List::with_capacity(count.min(16));
    let mut all_cacheable = count <= 8 && site.is_some();
    for _ in 0..count {
        let ty = read_type_ref(state)?;
        if all_cacheable && !is_cacheable(&ty) {
            all_cacheable = false;
        }
        resolved.push(state.resolve_generic_witness(&ty)?);
    }
    if all_cacheable && let Some(site) = site {
        let arc: std::sync::Arc<[TypeRef]> = std::sync::Arc::from(resolved.into_boxed_slice());
        site.link(state, Reg(0), Action::CallWitness(arc.clone()));
        return Ok(WitnessTable::Shared(arc));
    }
    Ok(WitnessTable::Owned(resolved.into_boxed_slice()))
}

/// Resolve CallG and SetCallWitness in the caller. Sharing only applies to
/// an exact forwarding of the whole live argument table, never a cached type
/// from another instantiation. The ordinary decoder still owns all PC changes.
pub(super) fn read_call_witnesses(
    state: &mut InterpreterState,
) -> InterpreterResult<crate::interpreter::WitnessTable> {
    use crate::interpreter::WitnessTable;
    let count = read_witness_count(state)?;
    if count == 1 {
        let ty = read_type_ref(state)?;
        if let Some(table) = forwarded_witness(state, &ty) {
            return Ok(table);
        }
        return Ok([state.resolve_generic_witness(&ty)?].into());
    }
    let mut resolved = List::with_capacity(count.min(16));
    for _ in 0..count {
        let ty = read_type_ref(state)?;
        resolved.push(state.resolve_generic_witness(&ty)?);
    }
    Ok(WitnessTable::Owned(resolved.into_boxed_slice()))
}

fn forwarded_witness(
    state: &InterpreterState,
    ty: &crate::TypeRef,
) -> verum_common::Maybe<crate::interpreter::WitnessTable> {
    use crate::interpreter::{WitnessTable, bound_cache::prefix::Site, env_flags, transient};
    use crate::types::{TypeId, TypeRef};

    let TypeRef::Generic(id) = ty else { return None };
    let WitnessTable::Shared(table) = state.call_stack.current_witness_table()? else {
        return None;
    };
    let [argument] = table.as_ref() else { return None };
    let frame = state.call_stack.current()?;
    let [binder] = state.get_function(frame.function)?.type_params.as_slice() else {
        return None;
    };
    // Compact, single-parameter declaration. No partial, positional, or
    // shadowed environment can satisfy this check. Array application can
    // require extent validation or rewriting even when nominally closed.
    if binder.id != *id
        || !Site::accepts(argument)
        || matches!(argument, TypeRef::Instantiated { base: TypeId::ARRAY, .. })
        || !frame.parameter_convention_checked
        || frame.operand_end != u32::MAX
        || state.pending_call_witness.is_some()
        || state.pending_deref_receiver.is_some()
        || state.method_profile.is_some()
        || !transient::verified_operands(state, frame.function)
        || super::method_dispatch::callm_trace_active()
        || env_flags::is_set(env_flags::Flag::TraceCalls)
    {
        return None;
    }
    Some(WitnessTable::Shared(table.clone()))
}

/// Publish the end of a branch operand only after checking its signed width.
#[inline(always)]
pub(super) fn read_branch_offset(state: &mut InterpreterState) -> InterpreterResult<i32> {
    read_operand(state, crate::bytecode::decode_branch_offset)
}

/// Reads a variable-length signed integer (signed varint) from bytecode.
#[inline(always)]
pub(super) fn read_signed_varint(state: &mut InterpreterState) -> InterpreterResult<i64> {
    if let Some(frame) = state.call_stack.current() {
        let func_id = frame.function;
        let pc = frame.pc as usize;
        let operand_end = frame.operand_end as usize;
        if let Some(bytes) = state.cached_function_bytecode(func_id) {
            let limit = operand_end.min(bytes.len());
            if pc < limit {
                let b = bytes[pc];
                if b & 0x80 == 0 {
                    state.call_stack.set_pc((pc + 1) as u32);
                    let zz = b as u64;
                    return Ok(((zz >> 1) as i64) ^ -((zz & 1) as i64));
                }
            }
        }
    }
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
        let value = super::cbgr_helpers::read_live_reference(state, state.get_reg(reg))?;
        if matches!(self, Self::Shape) && value.is_int() {
            return Ok(List::from_iter([self.element(value)?]));
        }
        let expected = match self {
            Self::Shape => "expected a tensor shape sequence or a single dimension",
            Self::Indices => "expected a live USize sequence for an index tensor",
        };
        read_tensor_sequence(state, value, expected, |len| self.check_length(len), |element| self.element(element))
    }
}

/// Read initialized elements of a live slice, fixed array, List or indexed projection.
pub(super) fn read_tensor_sequence<T>(
    state: &InterpreterState,
    value: Value,
    expected: &str,
    check_length: impl Fn(usize) -> InterpreterResult<()>,
    element: impl Fn(Value) -> InterpreterResult<T>,
) -> InterpreterResult<List<T>> {
    use super::{list_storage, memory_collections};
    if let Some(len) = state.heap.projection_len(value)? {
        check_length(len)?;
        return (0..len)
            .map(|index| element(state.heap.read_projected_index(value, index)?))
            .collect();
    }
    if let Some(slice) = value.try_as_fat_ref() {
        state.heap.readable_slice_access(slice)?;
        let len = usize::try_from(slice.len()).map_err(|_| InterpreterError::InvalidOperand {
            message: "tensor sequence length exceeds addressable storage".into(),
        })?;
        check_length(len)?;
        memory_collections::check_raw_fat_view(state, &slice, "tensor sequence")?;
        return (0..len)
            .map(|index| element(memory_collections::fat_ref_read_element(&slice, index)))
            .collect();
    }
    if !value.is_regular_ptr() || !state.heap.contains(value.as_ptr()) {
        return Err(InterpreterError::InvalidOperand { message: expected.into() });
    }
    if let Some((data, len, encoding)) = state.heap.array_copy_view(value)? {
        check_length(len)?;
        return (0..len).map(|index| {
            // SAFETY: the live owner established the encoding and initialized extent.
            element(unsafe { encoding.read(data, index) })
        }).collect();
    }
    let mut result = List::new();
    while let Some(value) = list_storage::iteration_element(state, value, result.len())? {
        check_length(result.len() + 1)?;
        result.push(element(value)?);
    }
    Ok(result)
}

pub(super) fn check_tensor_sequence_length<T>(len: usize) -> InterpreterResult<()> {
    if len > verum_common::layout::MAX_ALLOCATION_SIZE / size_of::<T>() {
        return Err(InterpreterError::InvalidOperand { message: "tensor sequence exceeds allocation limit".into() });
    }
    Ok(())
}

pub(super) fn extract_shape_from_register(state: &InterpreterState, reg: Reg) -> InterpreterResult<List<usize>> {
    TensorIntegerSequence::Shape.read(state, reg)
}

pub(super) fn extract_indices_from_register(state: &InterpreterState, reg: Reg) -> InterpreterResult<List<usize>> {
    TensorIntegerSequence::Indices.read(state, reg)
}

/// A tensor's numeric operand accepts integer values and both IEEE float encodings.
pub(super) fn tensor_numeric_value(value: Value) -> Option<f64> {
    if let Some(number) = value.try_as_f64() {
        return Some(number);
    }
    if !value.is_int() {
        return None;
    }
    let bits = value.as_i128_raw();
    Some(if value.boxed_i128_is_signed() { (bits as i128) as f64 } else { bits as f64 })
}

/// A scalar also represents a one-element numeric operand.
pub(super) fn extract_f64_list_from_register(
    state: &InterpreterState,
    reg: Reg,
) -> InterpreterResult<List<f64>> {
    let value = super::cbgr_helpers::read_live_reference(state, state.get_reg(reg))?;
    let numeric = |element| tensor_numeric_value(element).ok_or_else(|| {
        InterpreterError::InvalidOperand { message: "tensor data requires numeric elements".into() }
    });
    if let Some(scalar) = tensor_numeric_value(value) {
        return Ok(List::from_iter([scalar]));
    }
    read_tensor_sequence(state, value, "expected a live numeric tensor sequence", check_tensor_sequence_length::<f64>, numeric)
}
