//! A byte fold carries a machine word for the entire loan. No intermediate
//! state, pointer, or register update escapes before the final byte.
use super::super::{cbgr, list_storage, memory_collections, method_dispatch};
use super::*;
use crate::interpreter::heap;

fn invalid(message: &str) -> InterpreterError {
    InterpreterError::InvalidOperand {
        message: message.into(),
    }
}

fn byte(value: Value) -> InterpreterResult<u8> {
    if !value.is_boxed_i128()
        && let Some(n) = value.try_as_i64()
        && let Ok(b) = u8::try_from(n)
    {
        return Ok(b);
    }
    Err(invalid("fxhash_bytes expects a Byte element"))
}

fn length(len: u64, stride: usize) -> InterpreterResult<usize> {
    usize::try_from(len)
        .ok()
        .filter(|n| *n <= verum_common::layout::MAX_ALLOCATION_SIZE as usize / stride)
        .ok_or_else(|| invalid("fxhash_bytes exceeds the byte view limit"))
}

fn projection_length(len: usize, encoding: heap::ProjectionEncoding) -> InterpreterResult<usize> {
    use heap::ProjectionEncoding::{Byte, Value};
    match encoding {
        Byte | Value => length(len as u64, encoding.width()),
        _ => Err(invalid("fxhash_bytes requires a byte projection")),
    }
}

fn fold(state: &InterpreterState, mut seed: i64, src: Value) -> InterpreterResult<i64> {
    let src = memory_collections::index_receiver(state, src)?;
    if src.is_projected_slot() {
        // Validate the complete projection, including its current backing link
        // and READ authority, even when the visible sequence is empty.
        let (data, len, encoding) = state
            .heap
            .array_copy_view(src)?
            .ok_or_else(|| invalid("fxhash_bytes requires a sequence projection"))?;
        let n = projection_length(len, encoding)?;
        if n == 0 {
            return Ok(seed);
        }
        if data.is_null() || data.addr().checked_add(n * encoding.width()).is_none() {
            return Err(invalid("fxhash_bytes invalid projection address"));
        }
        if encoding == heap::ProjectionEncoding::Byte {
            // SAFETY: the live projection spans n contiguous initialized bytes.
            // The immutable state loan permits no retirement during the fold.
            let bytes = unsafe { std::slice::from_raw_parts(data, n) };
            return Ok(method_dispatch::fxhash_bytes(seed, bytes));
        }
        for index in 0..n {
            // SAFETY: array_copy_view checked alignment and the complete Value
            // extent. No callback or mutation intervenes between these reads.
            let item = unsafe { encoding.read(data, index) };
            seed = method_dispatch::fxhash_byte(seed, byte(item)?);
        }
        return Ok(seed);
    }
    if let Some(view) = src.try_as_fat_ref() {
        state.heap.readable_slice_access(view)?;
        let stride = match view.reserved {
            0 => size_of::<Value>(),
            1 => 1,
            _ => return Err(invalid("fxhash_bytes requires a byte slice")),
        };
        let n = length(view.len(), stride)?;
        if n == 0 {
            return Ok(seed);
        }
        if view.ptr().is_null() || (view.ptr() as usize).checked_add(n * stride).is_none() {
            return Err(invalid("fxhash_bytes invalid slice address"));
        }
        // A projected view has already passed its owner's generation and
        // extent check. Raw views additionally need a live backing range.
        if view.offset == 0 {
            require_extent(state, view.ptr(), n * stride)?;
        }
        if stride == 1 {
            // SAFETY: read authority, byte stride and the whole live extent
            // were established above. No mutation is possible during fold.
            let data = unsafe { std::slice::from_raw_parts(view.ptr(), n) };
            return Ok(method_dispatch::fxhash_bytes(seed, data));
        }
        if !(view.ptr() as usize).is_multiple_of(align_of::<Value>()) {
            return Err(invalid("fxhash_bytes unaligned Value slice"));
        }
        for i in 0..n {
            let item = memory_collections::fat_ref_read_element(&view, i);
            seed = method_dispatch::fxhash_byte(seed, byte(item)?);
        }
        return Ok(seed);
    }
    if let Some((ptr, len)) = heap::value_as_byte_slice(&src) {
        let n = length(len, 1)?;
        if n == 0 {
            return Ok(seed);
        }
        require_extent(state, ptr, n)?;
        // SAFETY: the typed descriptor and live backing were checked
        // independently, with a nonempty range wholly inside that backing.
        let data = unsafe { std::slice::from_raw_parts(ptr, n) };
        return Ok(method_dispatch::fxhash_bytes(seed, data));
    }
    list_storage::visit_live_elements(state, src, |item| {
        seed = method_dispatch::fxhash_byte(seed, byte(item)?);
        Ok(())
    })?;
    Ok(seed)
}

fn require_extent(state: &InterpreterState, ptr: *mut u8, n: usize) -> InterpreterResult<()> {
    let address = ptr as usize;
    if !ptr.is_null() && address.checked_add(n).is_some() {
        if let Some((base, len)) = cbgr::bridge_projection_extent(state, address)? {
            if n <= len - (address - base) {
                return Ok(());
            }
        } else if state.heap.covers_byte_view(ptr, n) {
            return Ok(());
        }
    }
    Err(invalid(
        "fxhash_bytes has no live backing for the complete range",
    ))
}

pub(super) fn execute(state: &mut InterpreterState) -> InterpreterResult<DispatchResult> {
    let start = state.pc();
    let (dst, seed, input) = read_reg3(state)?;
    let registers = [dst, seed, input];
    let width = registers
        .into_iter()
        .map(crate::encoding::reg_size)
        .sum::<usize>();
    let last = dst.0.max(seed.0).max(input.0);
    if !state.call_stack.current().is_some_and(|frame| {
        frame.pc == frame.operand_end
            && frame.pc.checked_sub(start) == Some(width as u32)
            && last <= crate::instruction::Reg::MAX
            && last < frame.reg_count
    }) {
        return Err(invalid("fxhash_bytes requires three canonical registers"));
    }
    let word = state.get_reg(seed);
    let seed = word
        .try_as_i64()
        .filter(|_| !word.is_boxed_i128())
        .ok_or_else(|| invalid("fxhash_bytes expects an Int seed"))?;
    let result = fold(state, seed, state.get_reg(input))?;
    state.set_reg(dst, Value::from_i64(result));
    Ok(DispatchResult::Continue)
}

#[cfg(test)]
#[path = "../../../../../tests/interpreter/byte_fold_extent.rs"]
mod tests;
