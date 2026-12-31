//! Checked cross-tier byte-range search (`BytesFindByte`, 0x38) and unsigned
//! lexicographic comparison (`BytesCmp`, 0x39) for `Opcode::MemExtended` (T6609).
//!
//! Both operations validate every operand register, carrier representation,
//! CBGR READ capability, live backing extent, and subrange bound
//! (`0 <= start && 0 <= len && start + len <= actual_len`) BEFORE reading any
//! byte. Contiguous `u8` views execute directly on Rust slices (overlapping
//! buffers are valid for read-only comparison); `Value`-slot views validate
//! every element as a `Byte` (`0..=255`).

use super::super::DispatchResult;
use super::super::super::error::{InterpreterError, InterpreterResult};
use super::super::super::heap;
use super::super::super::state::InterpreterState;
use super::{bytecode_io::*, cbgr, list_storage, memory_collections};
use crate::instruction::Reg;
use crate::value::Value;
use std::cmp::Ordering;

mod borrowed;
pub(super) use borrowed::{BorrowedBytes, TextReads};

fn invalid(message: &str) -> InterpreterError {
    InterpreterError::InvalidOperand {
        message: message.into(),
    }
}

fn as_nonneg_usize(value: Value, name: &str) -> InterpreterResult<usize> {
    if !value.is_boxed_i128()
        && let Some(n) = value.try_as_i64()
        && let Ok(u) = usize::try_from(n)
    {
        return Ok(u);
    }
    Err(invalid(&format!("{name} must be a non-negative Int")))
}

fn as_byte(value: Value, op: &str) -> InterpreterResult<u8> {
    if !value.is_boxed_i128()
        && let Some(n) = value.try_as_i64()
        && let Ok(b) = u8::try_from(n)
    {
        return Ok(b);
    }
    Err(invalid(&format!("{op} expects a Byte (0..=255)")))
}

fn check_view_length(len: u64, stride: usize, op: &str) -> InterpreterResult<usize> {
    usize::try_from(len)
        .ok()
        .filter(|n| *n <= verum_common::layout::MAX_ALLOCATION_SIZE as usize / stride)
        .ok_or_else(|| invalid(&format!("{op} exceeds the byte view limit")))
}

fn require_extent(state: &InterpreterState, ptr: *mut u8, n: usize, op: &str) -> InterpreterResult<()> {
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
    Err(invalid(&format!(
        "{op} has no live backing for the complete range"
    )))
}

/// Validated read-only byte view over a live VM container.
enum ByteView<'a> {
    /// Contiguous packed `u8` slice already verified for live extent & READ authority.
    Packed(&'a [u8]),
    /// Contiguous `Value` elements (stride 8) extracted into owned bytes after validation.
    Owned(Vec<u8>),
}

impl<'a> ByteView<'a> {
    #[inline]
    fn as_bytes(&self) -> &[u8] {
        match self {
            Self::Packed(s) => s,
            Self::Owned(v) => v.as_slice(),
        }
    }
}

fn check_subrange(total: usize, start: usize, len: usize, op: &str) -> InterpreterResult<usize> {
    let end = start
        .checked_add(len)
        .ok_or_else(|| invalid(&format!("{op} subrange start + len overflow")))?;
    if end > total {
        return Err(invalid(&format!(
            "{op} subrange [{start}..{end}] out of bounds for length {total}"
        )));
    }
    Ok(end)
}

/// Resolve and validate a checked subrange `[start .. start + len]` of a byte-slice carrier.
fn resolve_checked_subrange<'a>(
    state: &'a InterpreterState,
    raw_src: Value,
    start: usize,
    len: usize,
    op: &str,
) -> InterpreterResult<ByteView<'a>> {
    let src = memory_collections::index_receiver(state, raw_src)?;
    if src.is_projected_slot() {
        let (data, total, encoding) = state
            .heap
            .array_copy_view(src)?
            .ok_or_else(|| invalid(&format!("{op} requires a sequence projection")))?;
        let n = match encoding {
            heap::ProjectionEncoding::Byte | heap::ProjectionEncoding::Value => {
                check_view_length(total as u64, encoding.width(), op)?
            }
            _ => return Err(invalid(&format!("{op} requires a byte projection"))),
        };
        let end = check_subrange(n, start, len, op)?;
        if n == 0 || len == 0 {
            return Ok(ByteView::Packed(&[]));
        }
        if data.is_null() || data.addr().checked_add(n * encoding.width()).is_none() {
            return Err(invalid(&format!("{op} invalid projection address")));
        }
        if encoding == heap::ProjectionEncoding::Byte {
            // SAFETY: live projection verified for full `[0..n]` byte extent.
            let bytes = unsafe { std::slice::from_raw_parts(data, n) };
            return Ok(ByteView::Packed(&bytes[start..end]));
        }
        let mut out = Vec::with_capacity(len);
        for index in start..end {
            // SAFETY: `array_copy_view` validated alignment and full Value extent.
            let item = unsafe { encoding.read(data, index) };
            out.push(as_byte(item, op)?);
        }
        return Ok(ByteView::Owned(out));
    }
    if let Some(view) = src.try_as_fat_ref() {
        state.heap.readable_slice_access(view)?;
        let stride = match view.reserved {
            0 => size_of::<Value>(),
            1 => 1,
            _ => return Err(invalid(&format!("{op} requires a byte slice"))),
        };
        let n = check_view_length(view.len(), stride, op)?;
        let end = check_subrange(n, start, len, op)?;
        if n == 0 {
            return Ok(ByteView::Packed(&[]));
        }
        if view.ptr().is_null() || (view.ptr() as usize).checked_add(n * stride).is_none() {
            return Err(invalid(&format!("{op} invalid slice address")));
        }
        if view.offset == 0 {
            require_extent(state, view.ptr(), n * stride, op)?;
        }
        if len == 0 {
            return Ok(ByteView::Packed(&[]));
        }
        if stride == 1 {
            // SAFETY: read authority, byte stride, and complete `[0..n]` live extent checked above.
            let data = unsafe { std::slice::from_raw_parts(view.ptr(), n) };
            return Ok(ByteView::Packed(&data[start..end]));
        }
        if !(view.ptr() as usize).is_multiple_of(align_of::<Value>()) {
            return Err(invalid(&format!("{op} unaligned Value slice")));
        }
        let mut out = Vec::with_capacity(len);
        for i in start..end {
            let item = memory_collections::fat_ref_read_element(&view, i);
            out.push(as_byte(item, op)?);
        }
        return Ok(ByteView::Owned(out));
    }
    if let Some((ptr, total)) = heap::value_as_byte_slice(&src) {
        let n = check_view_length(total, 1, op)?;
        let end = check_subrange(n, start, len, op)?;
        if n == 0 {
            return Ok(ByteView::Packed(&[]));
        }
        require_extent(state, ptr, n, op)?;
        if len == 0 {
            return Ok(ByteView::Packed(&[]));
        }
        // SAFETY: typed descriptor and complete `[0..n]` live backing checked above.
        let data = unsafe { std::slice::from_raw_parts(ptr, n) };
        return Ok(ByteView::Packed(&data[start..end]));
    }
    // Fallback for live List<Byte> / BYTE_LIST carriers.
    let mut all = Vec::new();
    list_storage::visit_live_elements(state, src, |item| {
        all.push(as_byte(item, op)?);
        Ok(())
    })?;
    let end = check_subrange(all.len(), start, len, op)?;
    Ok(ByteView::Owned(all[start..end].to_vec()))
}

fn read_canonical_regs<const N: usize>(
    state: &mut InterpreterState,
    op: &str,
) -> InterpreterResult<[Reg; N]> {
    let start_pc = state.pc();
    let mut regs = [Reg(0); N];
    let mut width = 0usize;
    let mut max_reg = 0u16;
    for slot in &mut regs {
        let reg = read_reg(state)?;
        width += crate::encoding::reg_size(reg);
        max_reg = max_reg.max(reg.0);
        *slot = reg;
    }
    if !state.call_stack.current().is_some_and(|frame| {
        frame.pc == frame.operand_end
            && frame.pc.checked_sub(start_pc) == Some(width as u32)
            && max_reg <= Reg::MAX
            && max_reg < frame.reg_count
    }) {
        return Err(invalid(&format!(
            "{op} requires {N} canonical in-bounds registers"
        )));
    }
    Ok(regs)
}

/// Direct callable entry for `bytes_find_byte(haystack, start, len, needle) -> Int`.
pub(in super::super) fn eval_find_byte(
    state: &InterpreterState,
    haystack: Value,
    start_val: Value,
    len_val: Value,
    needle_val: Value,
) -> InterpreterResult<i64> {
    let start = as_nonneg_usize(start_val, "bytes_find_byte start")?;
    let len = as_nonneg_usize(len_val, "bytes_find_byte len")?;
    let needle = as_byte(needle_val, "bytes_find_byte needle")?;
    let view = resolve_checked_subrange(state, haystack, start, len, "bytes_find_byte")?;
    Ok(find(view.as_bytes(), start, needle))
}

pub(super) fn find(view: &[u8], start: usize, needle: u8) -> i64 {
    view.iter().position(|&b| b == needle)
        .map_or(-1, |rel| (start + rel) as i64)
}

/// Direct callable entry for `bytes_cmp(lhs, lhs_start, lhs_len, rhs, rhs_start, rhs_len) -> Int`.
pub(in super::super) fn eval_cmp(
    state: &InterpreterState,
    lhs: Value,
    lhs_start_val: Value,
    lhs_len_val: Value,
    rhs: Value,
    rhs_start_val: Value,
    rhs_len_val: Value,
) -> InterpreterResult<i64> {
    let lhs_start = as_nonneg_usize(lhs_start_val, "bytes_cmp lhs_start")?;
    let lhs_len = as_nonneg_usize(lhs_len_val, "bytes_cmp lhs_len")?;
    let rhs_start = as_nonneg_usize(rhs_start_val, "bytes_cmp rhs_start")?;
    let rhs_len = as_nonneg_usize(rhs_len_val, "bytes_cmp rhs_len")?;
    // Validate BOTH ranges before reading/comparing so any invalid owner or
    // out-of-bounds range fails closed consistently.
    let lhs_view = resolve_checked_subrange(state, lhs, lhs_start, lhs_len, "bytes_cmp lhs")?;
    let rhs_view = resolve_checked_subrange(state, rhs, rhs_start, rhs_len, "bytes_cmp rhs")?;
    Ok(compare(lhs_view.as_bytes(), rhs_view.as_bytes()))
}

pub(super) fn compare(lhs: &[u8], rhs: &[u8]) -> i64 {
    match lhs.cmp(rhs) {
        Ordering::Less => -1,
        Ordering::Equal => 0,
        Ordering::Greater => 1,
    }
}

pub(in super::super) fn execute_find_byte(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    if state.module.header.version_minor < crate::format::BYTES_SPAN_OPS_VERSION {
        return Err(invalid("bytes_find_byte requires VBC 2.160"));
    }
    let [dst, haystack, start, len, needle] = read_canonical_regs::<5>(state, "bytes_find_byte")?;
    let result = eval_find_byte(
        state,
        state.get_reg(haystack),
        state.get_reg(start),
        state.get_reg(len),
        state.get_reg(needle),
    )?;
    state.set_reg(dst, Value::try_from_i64(result)?);
    Ok(DispatchResult::Continue)
}

pub(in super::super) fn execute_cmp(
    state: &mut InterpreterState,
) -> InterpreterResult<DispatchResult> {
    if state.module.header.version_minor < crate::format::BYTES_SPAN_OPS_VERSION {
        return Err(invalid("bytes_cmp requires VBC 2.160"));
    }
    let [dst, lhs, lhs_start, lhs_len, rhs, rhs_start, rhs_len] =
        read_canonical_regs::<7>(state, "bytes_cmp")?;
    let result = eval_cmp(
        state,
        state.get_reg(lhs),
        state.get_reg(lhs_start),
        state.get_reg(lhs_len),
        state.get_reg(rhs),
        state.get_reg(rhs_start),
        state.get_reg(rhs_len),
    )?;
    state.set_reg(dst, Value::try_from_i64(result)?);
    Ok(DispatchResult::Continue)
}
