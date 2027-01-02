//! Checked Text storage shared by copying, mutation and destruction.
//! Live allocation membership precedes every header or payload read. Capacity
//! bounds bytes; it never supplies permission to release an allocation.
use super::super::super::{
    error::{InterpreterError, InterpreterResult}, heap, state::InterpreterState,
};
use crate::{types::TypeId, value::{Capabilities, Value}};

use std::mem::size_of;
use verum_common::Maybe;

fn invalid(message: &str) -> InterpreterError {
    InterpreterError::InvalidOperand { message: message.into() }
}

/// Consume a fresh replacement, publish it through the reference writer, then
/// retire the previous owned value. Refusal retires only the replacement. A
/// caller receiving false writes its direct slot without invoking user code.
pub(super) fn replace(
    state: &mut InterpreterState, previous: Value, target: Value, replacement: Value,
) -> InterpreterResult<bool> {
    let fresh = if replacement.is_small_string() { None } else {
        let storage = TextStorage::checked(state, replacement)?;
        storage.validate_release(state)?;
        Some(storage)
    };
    let result = (|| {
        let previous_storage = if previous.is_small_string() { None } else {
            let storage = TextStorage::checked(state, previous)?;
            storage.validate_release(state)?;
            Some(storage)
        };
        let written = super::cbgr_helpers::write_through_ref(state, target, replacement)?;
        if let Some(storage) = previous_storage {
            if previous != replacement { storage.destroy(state)?; }
        }
        Ok(written)
    })();
    if result.is_err() && previous != replacement {
        if let Some(storage) = fresh { storage.destroy(state)?; }
    }
    result
}

/// The owned-buffer operation transfers a complete allocation, never a slice
/// or an address inferred to be plausible. On refusal the caller retains it.
pub(super) fn adopt_owned(
    state: &mut InterpreterState, data: Value, len: Value, capacity: Value,
) -> InterpreterResult<Value> {
    let natural = |value: Value| value.try_as_i64()
        .and_then(|value| usize::try_from(value).ok())
        .ok_or_else(|| invalid("Text adoption requires nonnegative length and capacity"));
    let len = natural(len)?;
    let capacity = natural(capacity)?;
    let address = super::ffi_extended::value_as_addr(data);
    if len > capacity { return Err(invalid("Text adoption length exceeds capacity")); }
    let extent = capacity.checked_add(1).ok_or_else(|| invalid("Text adoption extent overflow"))?;
    if address == 0 {
        if len != 0 || capacity != 0 { return Err(invalid("Text adoption has no byte storage")); }
    } else if state.cbgr_bridge_extents.get(&address) != Some(&extent) {
        return Err(invalid("Text adoption requires the complete owned CBGR byte allocation"));
    }
    let object = state.heap.alloc(TypeId::TEXT, heap::TEXT_RECORD_SIZE)?;
    state.record_allocation();
    // SAFETY: the fresh descriptor has three slots, and the checked producer
    // supplied the complete live byte allocation transferred into those slots.
    unsafe {
        if address != 0 { (address as *mut u8).add(len).write(0); }
        let fields = object.data_ptr().cast::<Value>();
        fields.write(if address == 0 { Value::nil() } else { Value::from_i64(address as i64) });
        fields.add(1).write(Value::from_i64(len as i64));
        fields.add(2).write(Value::from_i64(capacity as i64));
        (*object.as_ptr()).flags.insert(heap::ObjectFlags::TEXT_OWNED_BUFFER);
    }
    Ok(Value::from_ptr(object.as_ptr().cast::<u8>()))
}

#[cfg(test)]
#[path = "../../../../tests/unit/text_storage_lifecycle.rs"]
mod tests;

/// Return the initialized byte length and the observable storage capacity.
pub(crate) fn extents(state: &InterpreterState, receiver: Value) -> InterpreterResult<(usize, usize)> {
    let value = super::cbgr_helpers::resolve_receiver(state, receiver)?;
    if value.is_small_string() {
        let len = value.as_small_string().len();
        return Ok((len, len));
    }
    if value.is_regular_ptr() && !value.is_nil() && state.heap.contains(value.as_ptr())
        && let Some((_, len)) = heap::value_as_byte_slice(&value)
    {
        let len = usize::try_from(len).map_err(|_| invalid("Text byte view exceeds the target address space"))?;
        return Ok((len, len));
    }
    let storage = TextStorage::checked(state, value)?;
    Ok((storage.len, if storage.capacity == 0 { storage.len } else { storage.capacity }))
}

/// Wipe the initialized part of an owned Text. Borrowed bytes require a fresh
/// zero-filled value at the caller's place, leaving their producer's data live.
pub(super) fn try_zero_owned(state: &mut InterpreterState, receiver: Value) -> InterpreterResult<bool> {
    use super::cbgr_helpers::{MutableValueSlot, resolve_receiver_place};

    let place = resolve_receiver_place(state, receiver)?;
    place.require_write()?;
    if place.value.is_small_string() {
        let len = place.value.as_small_string().len();
        if len == 0 { return Ok(true); }
        // Inline strings use NUL padding. A same-length all-NUL result needs a
        // length-bearing descriptor. Replace the actual inline bytes with a
        // volatile write to the issuing slot after successful allocation.
        let slot = MutableValueSlot::resolve(state, place.reference)?;
        let address: *mut Value = match slot {
            MutableValueSlot::Register(index) => state.registers.live_slot_mut(index)
                .ok_or_else(|| invalid("Text erasure requires a live register"))?,
            MutableValueSlot::Memory(address) => address,
            _ => return Err(invalid("Text erasure requires a complete Value slot")),
        };
        let object = state.heap.alloc_text(&[0; 6][..len])?;
        state.record_allocation();
        // SAFETY: the exclusive Value slot is live. Heap allocation neither
        // resizes the register file nor moves existing heap objects.
        unsafe { address.write_volatile(Value::from_ptr(object.as_ptr().cast::<u8>())); }
        return Ok(true);
    }

    let storage = TextStorage::checked(state, place.value)?;
    storage.validate_release(state)?;
    let flags = storage.object.header().flags;
    if flags.intersects(heap::ObjectFlags::MODULE_LITERAL | heap::ObjectFlags::TEXT_BORROWED) {
        return Ok(false);
    }
    // SAFETY: the receipt and live extent establish a writable inline or
    // CBGR-owned allocation. The exclusive receiver remains live throughout.
    unsafe { super::cbgr::zero_volatile(storage.data.cast_mut(), storage.len); }
    Ok(true)
}

/// Consume both borrows synchronously. In particular, the six inline bytes
/// stay in a local value throughout the copy and never become a guest address.
pub(super) fn append_reserved(
    state: &InterpreterState, destination: Value, source: Value,
) -> InterpreterResult<()> {
    use super::cbgr_helpers::resolve_receiver_place;

    let out = resolve_receiver_place(state, destination)?.into_record(state)?;
    out.require_write()?;
    let input = resolve_receiver_place(state, source)?.into_record(state)?;
    let small;
    let (data, count, extent) = if input.value.is_small_string() {
        small = input.value.as_small_string();
        (small.as_bytes().as_ptr(), small.len(), small.len())
    } else {
        let storage = TextStorage::checked(state, input.value)?;
        let extent = storage.append_extent(state, Capabilities::READ)?;
        (storage.data, storage.len, extent)
    };
    if count > super::ffi_extended::MAX_FFI_ALLOCATION_SIZE {
        return Err(invalid("Text append exceeds the byte copy limit"));
    }
    if out.value.is_small_string() {
        return if count == 0 { Ok(()) } else { Err(invalid("inline Text has no reserved storage")) };
    }
    let target = TextStorage::checked(state, out.value)?;
    if count == 0 {
        target.append_extent(state, Capabilities::READ)?;
        return Ok(());
    }
    let room = target.append_extent(state, Capabilities::READ | Capabilities::WRITE)?;
    let new_len = target.len.checked_add(count)
        .filter(|len| *len <= target.capacity)
        .ok_or_else(|| invalid("Text append exceeds reserved capacity"))?;
    let src = data.addr();
    let dst = target.data.addr();
    // Compare the full storage intervals, including spare bytes and the
    // terminator, without forming a potentially wrapping end address.
    if (src <= dst && dst - src < extent) || (dst < src && src - dst < room) {
        return Err(invalid("Text append requires disjoint storage"));
    }
    // SAFETY: both byte ranges are live, checked and disjoint. The exclusive
    // storage covers capacity + 1 and the descriptor contains a length slot.
    // No callback or allocation can intervene before the length is published.
    unsafe {
        let bytes = target.data.cast_mut();
        std::ptr::copy_nonoverlapping(data, bytes.add(target.len), count);
        bytes.add(new_len).write(0);
        target.object.data_ptr().cast::<Value>().add(1).write(Value::from_i64(new_len as i64));
    }
    Ok(())
}

/// Validated read-only byte view over a live Text value (SmallString or heap).
/// Never exposes a guest pointer. Only non-moving allocations may intervene.
pub(super) enum CheckedTextBytes {
    Small(crate::value::SmallString),
    Heap { ptr: *const u8, len: usize },
}

impl CheckedTextBytes {
    #[inline]
    fn resolve(state: &InterpreterState, receiver: Value) -> InterpreterResult<Self> {
        if receiver.is_small_string() {
            return Ok(Self::Small(receiver.as_small_string()));
        }
        let direct = if receiver.is_regular_ptr()
            && !receiver.is_nil()
            && (state.cbgr_mutable_ptrs.is_empty()
                || !state.cbgr_mutable_ptrs.contains(&receiver.as_ptr::<u8>().addr()))
        {
            receiver
        } else {
            let input = super::cbgr_helpers::resolve_receiver_place(state, receiver)?
                .into_record(state)?;
            if input.value.is_small_string() {
                return Ok(Self::Small(input.value.as_small_string()));
            }
            input.value
        };
        Self::from_storage(state, TextStorage::checked(state, direct)?)
    }

    #[inline]
    pub(super) fn from_storage(
        state: &InterpreterState, storage: TextStorage,
    ) -> InterpreterResult<Self> {
        storage.read_extent(state)?;
        Ok(Self::Heap {
            ptr: storage.data,
            len: storage.len,
        })
    }

    #[inline]
    pub(super) fn as_slice(&self) -> &[u8] {
        match self {
            Self::Small(small) => small.as_bytes(),
            Self::Heap { ptr, len } => {
                if *len == 0 {
                    &[]
                } else {
                    // SAFETY: `from_storage` verified live allocation membership, producer
                    // receipt, and READ capability for `[ptr .. ptr + len)`.
                    unsafe { std::slice::from_raw_parts(*ptr, *len) }
                }
            }
        }
    }

    /// A canonical Text renders directly from its bytes. Interior slots,
    /// byte views and legacy records keep their own formatter.
    pub(super) fn direct(state: &InterpreterState, v: Value) -> InterpreterResult<Maybe<Self>> {
        Self::direct_with_storage(state, v).map(|opt| opt.map(|(bytes, _)| bytes))
    }

    /// Single-lookup variant of [`Self::direct`] that also returns the validated
    /// [`TextStorage`] for heap `Text` values so callers that need release
    /// authority avoid a second heap header lookup.
    pub(super) fn direct_with_storage(
        state: &InterpreterState,
        v: Value,
    ) -> InterpreterResult<Maybe<(Self, Option<TextStorage>)>> {
        if v.is_small_string() {
            return Ok(Some((CheckedTextBytes::Small(v.as_small_string()), None)));
        }
        if !v.is_regular_ptr() {
            return Ok(None);
        }
        let ptr = v.as_ptr::<u8>();
        if !state.cbgr_mutable_ptrs.is_empty() && state.cbgr_mutable_ptrs.contains(&ptr.addr()) {
            return Ok(None);
        }
        let Some(record) = RecordAllocation::lookup(state, ptr) else {
            return Ok(None);
        };
        let header = record.object.header();
        if !header.is_valid() || header.generation == 0 || header.type_id != TypeId::TEXT {
            return Ok(None);
        }
        if !header.flags.intersects(heap::ObjectFlags::TEXT_STORAGE) {
            // Legacy raw records have display semantics but no storage receipt.
            super::byte_span::require(header.capabilities, Capabilities::READ)?;
            return Ok(None);
        }
        let storage = TextStorage::from_record(record)?;
        storage.read_extent(state)?;
        let bytes = Self::Heap {
            ptr: storage.data,
            len: storage.len,
        };
        Ok(Some((bytes, Some(storage))))
    }
}

/// Share the bounded decimal renderer with native Int slots. Rendering an
/// unboxed word must never issue a temporary boxed integer. u128 needs 39
/// digits and i128::MIN also needs the sign.
pub(crate) fn decimal_text(
    state: &mut InterpreterState,
    value: impl std::fmt::Display,
) -> InterpreterResult<Value> {
    use std::io::Write;

    const WIDTH: usize = 40;
    let mut bytes = [0u8; WIDTH];
    let mut rest = bytes.as_mut_slice();
    write!(rest, "{value}")
        .map_err(|_| invalid("decimal integer exceeds its representation bound"))?;
    let written = WIDTH - rest.len();
    super::string_helpers::alloc_text_bytes_value(state, &bytes[..written])
}

/// Produce a fresh display result, even when the input will be overwritten
/// or a formatter will mutate its buffer. Resolve a local borrow exactly as
/// a live slot. Other reference shapes keep their original display rules.
pub(super) fn display_value(state: &mut InterpreterState, value: Value) -> InterpreterResult<Value> {
    let input = match super::cbgr_helpers::live_register_slot(state, value)? {
        Some(slot) => state.registers.get_absolute(slot),
        None => value,
    };
    if let Some(view) = CheckedTextBytes::direct(state, input)?
        && let Ok(text) = std::str::from_utf8(view.as_slice())
    {
        return super::string_helpers::alloc_string_value(state, text);
    }
    let rendered = super::debug::format_value_for_print(state, value);
    super::string_helpers::alloc_string_value(state, &rendered)
}

/// Scalar queries consume the same UTF-8 spelling as extract_string.
/// Resolve the original carrier exactly as that renderer does. A revoked
/// read must fail before the compatibility path can inspect any bytes.
fn reduce_rendered_utf8(
    state: &InterpreterState,
    original: Value,
    reduce: impl FnOnce(&str) -> i64,
) -> InterpreterResult<i64> {
    let input = super::cbgr_helpers::resolve_receiver(state, original)?;
    if let Some(bytes) = CheckedTextBytes::direct(state, input)?
        && let Ok(text) = std::str::from_utf8(bytes.as_slice())
    {
        return Ok(reduce(text));
    }
    // Byte views, legacy records and ill-formed UTF-8 retain the existing
    // renderer. Give it the original carrier to avoid peeling a slot twice.
    Ok(reduce(&super::string_helpers::extract_string(&original, state)))
}

pub(super) fn char_len(state: &InterpreterState, text: Value) -> InterpreterResult<i64> {
    reduce_rendered_utf8(state, text, |s| s.chars().count() as i64)
}

/// Unbound CallM hashes rendered text, while TextExtended.FxHash consumes
/// exact bytes. The two agree on canonical UTF-8, including embedded NULs.
pub(super) fn rendered_hash_value(state: &InterpreterState, text: Value) -> InterpreterResult<i64> {
    reduce_rendered_utf8(state, text, |s| super::method_dispatch::fxhash_bytes(0, s.as_bytes()))
}

/// Check each direct Text even when its peer needs a different renderer.
/// A revoked read cannot fall through to an unchecked conversion.
fn direct_pair(
    state: &InterpreterState,
    left: Value,
    right: Value,
) -> InterpreterResult<Maybe<(CheckedTextBytes, CheckedTextBytes)>> {
    let a = CheckedTextBytes::direct(state, left)?;
    let b = CheckedTextBytes::direct(state, right)?;
    Ok(a.zip(b))
}

/// Borrow canonical Text operands for a synchronous UTF-8 operation. A
/// noncanonical carrier or malformed encoding retains the caller's display
/// policy. Storage errors propagate before any fallback or result allocation.
pub(super) fn with_direct_utf8<T>(
    state: &InterpreterState,
    left: Value,
    right: Value,
    run: impl FnOnce(&str, &str) -> T,
) -> InterpreterResult<Maybe<T>> {
    let Some((a, b)) = direct_pair(state, left, right)? else {
        return Ok(None);
    };
    let a = std::str::from_utf8(a.as_slice()).ok();
    let b = std::str::from_utf8(b.as_slice()).ok();
    Ok(a.zip(b).map(|(a, b)| run(a, b)))
}

/// Structural equality normally renders both operands into owned host
/// strings. Invalid UTF-8 has an identity-based fallback here, unlike
/// byte-exact Text.eq.
pub(super) fn structural_text_eq(
    state: &InterpreterState,
    left: Value,
    right: Value,
) -> InterpreterResult<Maybe<bool>> {
    with_direct_utf8(state, left, right, |a, b| a == b)
}

/// Retain Tier 0's instrumentation and display fallback. Failure to prove
/// a direct pair is reversible because concat_direct allocates only on Some.
pub(crate) fn try_runtime_concat(
    state: &mut InterpreterState,
    left: Value,
    right: Value,
) -> InterpreterResult<Maybe<Value>> {
    if state.grad_recording || state.cbgr_diagnostics.is_some() {
        return Ok(None);
    }
    concat_direct(state, left, right)
}

/// Concat normally formats arbitrary operands. Only direct Text values
/// render as their UTF-8 bytes without any reference or display semantics.
/// Keep the ordinary formatter for other carriers and invalid UTF-8.
pub(super) fn concat_direct(
    state: &mut InterpreterState,
    left: Value,
    right: Value,
) -> InterpreterResult<Maybe<Value>> {
    let Some((a, b)) = direct_pair(state, left, right)? else {
        return Ok(None);
    };
    let (a_bytes, b_bytes) = (a.as_slice(), b.as_slice());
    // Validate separately. Two malformed inputs can form valid UTF-8 together.
    // ASCII inputs skip full UTF-8 decoding in O(n/8) word checks.
    if (!a_bytes.is_ascii() && std::str::from_utf8(a_bytes).is_err())
        || (!b_bytes.is_ascii() && std::str::from_utf8(b_bytes).is_err())
    {
        return Ok(None);
    }
    concat_utf8_bytes(state, a_bytes, b_bytes).map(Some)
}

/// Use the same canonical result for direct Text and formatted operands.
pub(super) fn concat_strings(
    state: &mut InterpreterState,
    left: &str,
    right: &str,
) -> InterpreterResult<Value> {
    concat_utf8_bytes(state, left.as_bytes(), right.as_bytes())
}

fn concat_utf8_bytes(
    state: &mut InterpreterState,
    a: &[u8],
    b: &[u8],
) -> InterpreterResult<Value> {
    if let Some(len) = a.len().checked_add(b.len()).filter(|&n| n <= 6) {
        let mut bytes = [0u8; 6];
        bytes[..a.len()].copy_from_slice(a);
        bytes[a.len()..len].copy_from_slice(b);
        if let Some(small) = Value::from_small_bytes(&bytes[..len]) {
            return Ok(small);
        }
    }
    // Allocation cannot move either source. A fresh result remains necessary
    // even with an empty suffix since the caller may drop the inputs next.
    let obj = state.heap.alloc_text_pair(a, b)?;
    state.record_allocation();
    Ok(Value::from_ptr(obj.as_ptr()))
}

/// Materialize a checked byte range at the ownership boundary. The bytes
/// stay live across the single non-moving allocation. NUL and malformed
/// UTF-8 still need a length-bearing record even when there are few bytes.
fn materialize_text_subslice(
    state: &mut InterpreterState,
    bytes: &[u8],
) -> InterpreterResult<Value> {
    if let Some(small) = small_subslice(bytes) {
        return Ok(small);
    }
    let obj = state.heap.alloc_text(bytes)?;
    state.record_allocation();
    Ok(Value::from_ptr(obj.as_ptr().cast::<u8>()))
}

#[inline]
pub(super) fn small_subslice(bytes: &[u8]) -> Maybe<Value> {
    Value::from_small_bytes(bytes)
}

#[inline]
fn decode_utf8_scalar(bytes: &[u8]) -> Option<u32> {
    std::str::from_utf8(bytes).ok()?.chars().next().map(|c| c as u32)
}

#[inline]
fn is_unicode_whitespace(cp: u32) -> bool {
    matches!(
        cp,
        0x09..=0x0D
            | 0x20
            | 0x85
            | 0xA0
            | 0x1680
            | 0x2000..=0x200A
            | 0x2028
            | 0x2029
            | 0x202F
            | 0x205F
            | 0x3000
    )
}

/// Checked UTF-8 byte-range slice `[start .. end)` returning an independent Text.
/// Preserves exact `core.text.text.Text.slice` bounds and UTF-8 boundary panics.
pub(super) fn slice_checked(
    state: &mut InterpreterState,
    receiver: Value,
    start_val: Value,
    end_val: Value,
) -> InterpreterResult<Value> {
    let source = CheckedTextBytes::resolve(state, receiver)?;
    let start = start_val
        .try_as_i64()
        .ok_or_else(|| invalid("Text slice start must be an Int"))?;
    let end = end_val
        .try_as_i64()
        .ok_or_else(|| invalid("Text slice end must be an Int"))?;
    let bytes = source.as_slice();
    let len = bytes.len();
    let Some(s) = usize::try_from(start).ok().filter(|&n| n <= len) else {
        return Err(InterpreterError::Panic {
            message: "slice start out of bounds".into(),
        });
    };
    let Some(e) = usize::try_from(end).ok().filter(|&n| s <= n && n <= len) else {
        return Err(InterpreterError::Panic {
            message: "slice end out of bounds".into(),
        });
    };
    if s != 0 && s != len && (bytes[s] & 0xC0) == 0x80 {
        return Err(InterpreterError::Panic {
            message: "slice start not on UTF-8 boundary".into(),
        });
    }
    if e != len && (bytes[e] & 0xC0) == 0x80 {
        return Err(InterpreterError::Panic {
            message: "slice end not on UTF-8 boundary".into(),
        });
    }
    materialize_text_subslice(state, &bytes[s..e])
}

/// Byte-exact prefix check directly on validated Text storage (NUL-safe, zero-alloc).
pub(crate) fn has_prefix(
    state: &InterpreterState,
    receiver: Value,
    prefix: Value,
) -> InterpreterResult<bool> {
    if receiver.is_small_string() && prefix.is_small_string() {
        return Ok(receiver
            .as_small_string()
            .as_bytes()
            .starts_with(prefix.as_small_string().as_bytes()));
    }
    let hay = CheckedTextBytes::resolve(state, receiver)?;
    let pfx = CheckedTextBytes::resolve(state, prefix)?;
    Ok(hay.as_slice().starts_with(pfx.as_slice()))
}

/// Byte-exact suffix check directly on validated Text storage (NUL-safe, zero-alloc).
pub(crate) fn has_suffix(
    state: &InterpreterState,
    receiver: Value,
    suffix: Value,
) -> InterpreterResult<bool> {
    if receiver.is_small_string() && suffix.is_small_string() {
        return Ok(receiver
            .as_small_string()
            .as_bytes()
            .ends_with(suffix.as_small_string().as_bytes()));
    }
    let hay = CheckedTextBytes::resolve(state, receiver)?;
    let sfx = CheckedTextBytes::resolve(state, suffix)?;
    Ok(hay.as_slice().ends_with(sfx.as_slice()))
}

/// Checked Text trim (mode: 0 = both, 1 = start, 2 = end) returning an independent Text.
/// Leading trim strips ASCII whitespace (`32, 9, 10, 13, 12`); trailing trim strips
/// Unicode `White_Space` scalars — preserving `Text.trim` / `trim_start` / `trim_end`.
pub(crate) fn trim_checked(
    state: &mut InterpreterState,
    receiver: Value,
    mode_val: Value,
) -> InterpreterResult<Value> {
    trim_checked_with_slice(state, receiver, mode_val).map(|(val, _)| val)
}

/// Checked Text trim that also returns the freshly allocated inline UTF-8 byte
/// slice `(data_ptr, len)` when the result is a heap `TEXT_INLINE` allocation,
/// avoiding a redundant `TextStorage::checked` lookup in `jit_rt_text_op`.
pub(crate) fn trim_checked_with_slice(
    state: &mut InterpreterState,
    receiver: Value,
    mode_val: Value,
) -> InterpreterResult<(Value, Option<(*const u8, usize)>)> {
    let source = CheckedTextBytes::resolve(state, receiver)?;
    let trimmed = trim_bytes(source.as_slice(), mode_val)?;
    if let Some(small) = small_subslice(trimmed) {
        return Ok((small, None));
    }
    let len = trimmed.len();
    let obj = state.heap.alloc_text(trimmed)?;
    state.record_allocation();
    // SAFETY: `alloc_text` stores `[Value; 3]` (`TEXT_RECORD_SIZE` bytes)
    // followed immediately by `len` immutable inline UTF-8 bytes.
    let data = if len == 0 {
        std::ptr::null()
    } else {
        unsafe { obj.data_ptr().add(heap::TEXT_RECORD_SIZE) }
    };
    Ok((
        Value::from_ptr(obj.as_ptr().cast::<u8>()),
        Some((data, len)),
    ))
}

/// An immutable reader may use this range while holding its source borrow.
/// No owner, guest pointer or drop authority escapes with the result.
pub(super) fn trim_bytes(bytes: &[u8], mode_val: Value) -> InterpreterResult<&[u8]> {
    Ok(&bytes[trim_bounds(bytes, mode_val)?])
}

/// The loan evaluator retains offsets, never a pointer into guest storage.
pub(super) fn trim_bounds(bytes: &[u8], mode_val: Value) -> InterpreterResult<std::ops::Range<usize>> {
    let mode = mode_val
        .try_as_i64()
        .ok_or_else(|| invalid("Text trim mode must be an Int"))?;
    if !matches!(mode, 0 | 1 | 2) {
        return Err(invalid("Text trim mode must be 0 (both), 1 (start), or 2 (end)"));
    }
    let mut start = 0usize;
    let mut end = bytes.len();
    if mode == 0 || mode == 1 {
        while start < end && matches!(bytes[start], 32 | 9 | 10 | 13 | 12) {
            start += 1;
        }
    }
    if mode == 0 || mode == 2 {
        while end > start {
            let last = bytes[end - 1];
            if last < 128 {
                if matches!(last, 9 | 10 | 11 | 12 | 13 | 32) {
                    end -= 1;
                    continue;
                }
                break;
            }
            let mut i = end - 1;
            while i > start && (bytes[i] & 0xC0) == 0x80 {
                i -= 1;
            }
            let Some(cp) = decode_utf8_scalar(&bytes[i..end]) else {
                break;
            };
            if !is_unicode_whitespace(cp) {
                break;
            }
            end = i;
        }
    }
    Ok(start..end)
}

/// Resolve the original slot before committing any simulated writes. The
/// same Trim allocation and accounting are used as on ordinary dispatch.
pub(super) fn materialize_trim(
    state: &mut InterpreterState,
    receiver: Value,
    bounds: std::ops::Range<usize>,
) -> InterpreterResult<Value> {
    let source = CheckedTextBytes::resolve(state, receiver)?;
    let bytes = source.as_slice().get(bounds)
        .ok_or_else(|| invalid("Trim range exceeds its source"))?;
    materialize_text_subslice(state, bytes)
}

/// Split a borrowed `Text` by a borrowed delimiter `Text`, returning an owned
/// `List<Text>` whose elements are independent owned copies.
///
/// Matches `core/text/text.vr::Text.split` semantics:
/// - empty delimiter -> single-element list holding an independent copy of `text`
/// - single-byte delimiter -> linear single-byte scan (`memchr`-equivalent)
/// - multi-byte delimiter -> exact non-overlapping forward scan
/// - zero `as_bytes()` intermediate allocation; single exact `List` backing
///   allocation; `SmallString` zero-alloc for `<= 6`-byte non-NUL segments.
pub(super) fn split_checked(
    state: &mut InterpreterState,
    text_val: Value,
    sep_val: Value,
) -> InterpreterResult<Value> {
    split_checked_with_view(state, text_val, sep_val).map(|(list, _)| list)
}

/// Checked `Text.split` that also returns the freshly published `(data_ptr, len)`
/// slice of the new `List<Text>` backing so `JitRuntimeBridge` can populate its
/// window-scoped `CachedListSlice` without a redundant heap lookup.
pub(crate) fn split_checked_with_view(
    state: &mut InterpreterState,
    text_val: Value,
    sep_val: Value,
) -> InterpreterResult<(Value, (*const u64, usize))> {
    split_checked_with_cached_view(state, text_val, None, sep_val)
}

/// Variant of [`split_checked_with_view`] that reuses a pre-verified
/// `(data_ptr, len)` read-only slice for `text_val` when the caller already
/// validated `TextStorage::checked` + `read_extent` in the same native window.
pub(crate) fn split_checked_with_cached_view(
    state: &mut InterpreterState,
    text_val: Value,
    cached_text: Option<(*const u8, usize)>,
    sep_val: Value,
) -> InterpreterResult<(Value, (*const u64, usize))> {
    let source = match cached_text {
        Some((ptr, len)) => CheckedTextBytes::Heap { ptr, len },
        None => CheckedTextBytes::resolve(state, text_val)?,
    };
    let sep = CheckedTextBytes::resolve(state, sep_val)?;
    let haystack = source.as_slice();
    let needle = sep.as_slice();
    // Text promises UTF-8 at the language boundary, but storage receipts
    // certify byte extents and permissions only. Keep the byte semantics
    // even for raw VM producers. Empty separators never split in Verum.
    if needle.is_empty() || needle.len() > haystack.len() {
        let mut out = SplitOutput::new(state, 1)?;
        out.push(&source, 0, haystack.len())?;
        return out.publish_with_view();
    }
    if let [byte] = needle {
        return split_matches(state, &source, 1, memchr::memchr_iter(*byte, haystack));
    }
    split_matches(state, &source, needle.len(), memchr::memmem::find_iter(haystack, needle))
}

/// Preserve the first few offsets so short paths need a single scan.
/// For long inputs count only the tail, then resume at the same cursor.
/// Non-overlapping matches consume at least one byte each. Both work and
/// result size are linear, and scratch space is independent of field count.
fn split_matches(
    state: &mut InterpreterState,
    source: &CheckedTextBytes,
    width: usize,
    mut matches: impl Iterator<Item = usize> + Clone,
) -> InterpreterResult<(Value, (*const u64, usize))> {
    let mut prefix = [0; 8];
    let mut used = 0;
    for pos in matches.by_ref().take(prefix.len()) {
        prefix[used] = pos;
        used += 1;
    }
    let remaining = if used == prefix.len() { matches.clone().count() } else { 0 };
    let mut out = SplitOutput::new(state, used + remaining + 1)?;
    let mut start = 0;
    for &end in &prefix[..used] {
        out.push(source, start, end)?;
        start = end + width;
    }
    if remaining != 0 {
        for end in matches {
            out.push(source, start, end)?;
            start = end + width;
        }
    }
    out.push(source, start, source.as_slice().len())?;
    out.publish_with_view()
}

/// Own the unpublished prefix, including its backing and list descriptor.
/// Only push may populate a slot, and each non-inline value it writes is
/// a distinct alloc_text allocation with its bytes in the same object.
/// No borrowed input, bridge allocation or prior list is ever retired here.
struct SplitOutput<'a> {
    state: &'a mut InterpreterState,
    backing: Maybe<heap::Object>,
    list: Maybe<heap::Object>,
    capacity: usize,
    initialized: usize,
}

impl<'a> SplitOutput<'a> {
    fn new(state: &'a mut InterpreterState, count: usize) -> InterpreterResult<Self> {
        let backing = state.heap.alloc_array(TypeId::UNIT, count)?;
        // alloc_array checked the byte count. Only this builder owns the
        // fresh, fixed-size array until publication or rollback. It never
        // exports a slot or invokes guest code while populating fields.
        let bytes = backing.size() as usize;
        let mut out = Self {
            state,
            backing: Some(backing),
            list: None,
            capacity: count,
            initialized: 0,
        };
        out.state.record_allocation();
        if bytes != count * size_of::<Value>() {
            return Err(invalid("Text split requires an exact slot array"));
        }
        let backing_val = Value::from_ptr(out.backing.as_ref().expect("unpublished split").as_ptr());
        out.list = Some(out.state.heap.alloc_list_header(count, count, backing_val)?);
        out.state.record_allocation();
        Ok(out)
    }

    fn push(&mut self, source: &CheckedTextBytes, start: usize, end: usize) -> InterpreterResult<()> {
        if self.initialized >= self.capacity {
            return Err(invalid("Text split exceeded its checked extent"));
        }
        // Borrow only this field for the copy. A heap allocation cannot move
        // the checked source and no input slice is retained by SplitOutput.
        let bytes = source.as_slice().get(start..end)
            .ok_or_else(|| invalid("Text split exceeded its checked extent"))?;
        let text = if let Some(small) = small_subslice(bytes) {
            small
        } else {
            Value::from_ptr(self.state.heap.alloc_split_text(bytes, self.capacity)?.as_ptr())
        };
        let backing = self.backing.as_mut().expect("unpublished split");
        // SAFETY: the exact slot array is exclusive and the next index fits.
        unsafe { backing.data_ptr().cast::<Value>().add(self.initialized).write(text) };
        self.initialized += 1;
        // The prefix owns the new value before any instrumentation runs.
        if !text.is_small_string() { self.state.record_allocation(); }
        Ok(())
    }

    #[cfg(test)]
    fn publish(self) -> InterpreterResult<Value> {
        self.publish_with_view().map(|(v, _)| v)
    }

    fn publish_with_view(mut self) -> InterpreterResult<(Value, (*const u64, usize))> {
        let backing = self.backing.as_mut().expect("unpublished split");
        let list = self.list.as_mut().expect("allocated split descriptor");
        if self.initialized != self.capacity {
            return Err(invalid("Text split did not fill its checked extent"));
        }
        let len = self.initialized;
        let data_ptr = backing.data_ptr().cast::<u64>();
        // SAFETY: `alloc_list_header` already wrote `[count, count, backing]`
        // and the two distinct allocations have not escaped SplitOutput.
        unsafe { backing.bind_list_owner(list, &self.state.heap) };
        let value = Value::from_ptr(list.as_ptr());
        self.backing = None;
        self.list = None;
        Ok((value, (data_ptr, len)))
    }
}

impl Drop for SplitOutput<'_> {
    fn drop(&mut self) {
        let Some(backing) = self.backing.take() else { return };
        // SAFETY: only push initialized this prefix. Its non-small strings
        // are distinct, unpublished TEXT_INLINE records allocated by this
        // heap. No through-reference writes or user calls can intervene.
        unsafe {
            let slots = backing.data_ptr().cast::<Value>();
            for index in (0..self.initialized).rev() {
                let text = slots.add(index).read();
                if !text.is_small_string() {
                    let header = self.state.heap.get_live_header(text.as_ptr::<u8>().addr())
                        .expect("live split field");
                    let object = heap::Object::from_raw(header.as_ptr()).expect("split field");
                    self.state.heap.free(object);
                }
            }
            if let Some(list) = self.list.take() {
                self.state.heap.free(list);
            }
            self.state.heap.free(backing);
        }
    }
}

/// Compute canonical FxHash (seed 0) directly over a checked borrowed `Text`
/// without allocating a byte-slice view or `DefaultHasher` record.
/// Bit-identical to `DefaultHasher.new() -> write(text.as_bytes()) -> finish()`.
pub(crate) fn fxhash_checked(
    state: &InterpreterState,
    text_val: Value,
) -> InterpreterResult<i64> {
    let source = CheckedTextBytes::resolve(state, text_val)?;
    Ok(super::method_dispatch::fxhash_bytes(0, source.as_slice()))
}

/// Checked single-allocation join for canonical `core.collections.list.List.join`
/// when the element witness is `Concrete(TypeId::TEXT)`.
///
/// Validates the live `List` view without creating CBGR projections, validates
/// the owned `separator: Text` (both read extent and release receipt) and every
/// element via `CheckedTextBytes::direct`, allocates one exact result `Text`,
/// and consumes `separator` with exact owned-argument drop semantics.
/// Returns `Ok(None)` with zero mutations whenever metering/tracing/autodiff is
/// active or any operand requires general Tier-0 `Display` dispatch.
pub(super) fn try_join_text_list(
    state: &mut InterpreterState,
    list_val: Value,
    sep_val: Value,
) -> InterpreterResult<Option<Value>> {
    if state.config.count_instructions
        || state.config.trace_enabled
        || state.config.cancel_flag.is_some()
        || state.config.max_instructions != 0
        || state
            .dispatch_deadline
            .is_some_and(|d| std::time::Instant::now() >= d)
        || state.cbgr_diagnostics.is_some()
        || state.method_profile.is_some()
        || state.grad_recording
        || state.scalar_recording.is_some()
        || state.hessian_input.is_some()
        || state.config.typed_copy_limits.max_work == 0
    {
        return Ok(None);
    }
    let Some((data_ptr, len_u64)) = super::list_storage::resolve_live_list_view(state, list_val, false) else {
        return Ok(None);
    };
    let len = len_u64 as usize;

    // Validate `separator: Text` read + release authority in a single heap lookup.
    let Some((sep_view, sep_storage)) = CheckedTextBytes::direct_with_storage(state, sep_val)? else {
        return Ok(None);
    };
    let sep_owned_storage = if let Some(storage) = sep_storage {
        storage.validate_release(state)?;
        if storage
            .object
            .header()
            .flags
            .contains(heap::ObjectFlags::MODULE_LITERAL)
        {
            None
        } else {
            Some(storage)
        }
    } else {
        None
    };
    let sep_bytes = sep_view.as_slice();
    if std::str::from_utf8(sep_bytes).is_err() {
        return Ok(None);
    }
    let sep_non_lit_bits = sep_owned_storage.as_ref().map(|_| sep_val.to_bits());

    // Pass 1: validate every element and compute exact output byte length.
    let mut total_bytes: usize = 0;
    if len > 0 {
        let sep_total = sep_bytes.len().checked_mul(len - 1);
        let Some(sep_total) = sep_total else {
            return Ok(None);
        };
        total_bytes = sep_total;
        for i in 0..len {
            // SAFETY: `resolve_live_list_view` proved `data_ptr` holds `len` live `Value` words.
            let elem = Value::from_bits(unsafe { data_ptr.add(i).read_unaligned() });
            if sep_non_lit_bits == Some(elem.to_bits()) {
                // Guard against forged aliased owned separator inside the list.
                return Ok(None);
            }
            let Some(view) = CheckedTextBytes::direct(state, elem)? else {
                return Ok(None);
            };
            let slice = view.as_slice();
            if std::str::from_utf8(slice).is_err() {
                return Ok(None);
            }
            let Some(next_total) = total_bytes.checked_add(slice.len()) else {
                return Ok(None);
            };
            if next_total > super::ffi_extended::MAX_FFI_ALLOCATION_SIZE {
                return Ok(None);
            }
            total_bytes = next_total;
        }
    }

    // Pass 2: materialize result in one exact allocation (zero-alloc for <= 6 bytes).
    let result = if total_bytes == 0 {
        Value::from_small_string("").expect("empty SmallString")
    } else if total_bytes <= 6 {
        let mut buf = [0u8; 6];
        let mut pos = 0usize;
        for i in 0..len {
            if i > 0 && !sep_bytes.is_empty() {
                buf[pos..pos + sep_bytes.len()].copy_from_slice(sep_bytes);
                pos += sep_bytes.len();
            }
            let elem = Value::from_bits(unsafe { data_ptr.add(i).read_unaligned() });
            let view = CheckedTextBytes::direct(state, elem)?.expect("validated element");
            let slice = view.as_slice();
            if !slice.is_empty() {
                buf[pos..pos + slice.len()].copy_from_slice(slice);
                pos += slice.len();
            }
        }
        match small_subslice(&buf[..pos]) {
            Some(small) => small,
            None => super::string_helpers::alloc_text_bytes_value(state, &buf[..pos])?,
        }
    } else {
        // Allocate the single inline-storage TEXT object directly and copy in place.
        let obj = state
            .heap
            .alloc(TypeId::TEXT, heap::TEXT_RECORD_SIZE + total_bytes + 1)?;
        state.record_allocation();
        // SAFETY: `obj` is a freshly allocated `TEXT` object with `TEXT_RECORD_SIZE + total_bytes + 1` bytes.
        // Heap allocation does not move existing `data_ptr` or element/separator payloads.
        unsafe {
            let dst = obj.data_ptr().add(heap::TEXT_RECORD_SIZE);
            let mut pos = 0usize;
            for i in 0..len {
                if i > 0 && !sep_bytes.is_empty() {
                    std::ptr::copy_nonoverlapping(sep_bytes.as_ptr(), dst.add(pos), sep_bytes.len());
                    pos += sep_bytes.len();
                }
                let elem = Value::from_bits(data_ptr.add(i).read_unaligned());
                let view = CheckedTextBytes::direct(state, elem)?.expect("validated element");
                let slice = view.as_slice();
                if !slice.is_empty() {
                    std::ptr::copy_nonoverlapping(slice.as_ptr(), dst.add(pos), slice.len());
                    pos += slice.len();
                }
            }
            dst.add(pos).write(0);
            let fields = obj.data_ptr().cast::<Value>();
            fields.write(Value::from_i64(dst.addr() as i64));
            fields.add(1).write(Value::from_i64(total_bytes as i64));
            fields.add(2).write(Value::from_i64(total_bytes as i64));
            (*obj.as_ptr()).flags.insert(heap::ObjectFlags::TEXT_INLINE);
        }
        Value::from_ptr(obj.as_ptr().cast::<u8>())
    };

    // Consume owned `separator: Text` argument identically to `List.join`.
    if let Some(storage) = sep_owned_storage {
        storage.destroy_validated(state);
    }
    Ok(Some(result))
}

/// Byte-exact equality between two checked borrowed `Text` values without
/// constructing intermediate `BYTE_SLICE` views. Preserves embedded NULs and
/// full CBGR validation on references/heap storage.
pub(crate) fn eq_checked(
    state: &InterpreterState,
    lhs_val: Value,
    rhs_val: Value,
) -> InterpreterResult<bool> {
    if lhs_val.is_small_string() && rhs_val.is_small_string() {
        return Ok(lhs_val.to_bits() == rhs_val.to_bits());
    }
    let lhs = CheckedTextBytes::resolve(state, lhs_val)?;
    let rhs = CheckedTextBytes::resolve(state, rhs_val)?;
    Ok(lhs.as_slice() == rhs.as_slice())
}

/// Lexicographic unsigned byte comparison (`-1`, `0`, or `1`) between two
/// checked borrowed `Text` values without constructing intermediate `BYTE_SLICE`
/// views. Preserves embedded NULs and full CBGR validation.
pub(super) fn cmp_checked(
    state: &InterpreterState,
    lhs_val: Value,
    rhs_val: Value,
) -> InterpreterResult<i64> {
    let ordering = if lhs_val.is_small_string() && rhs_val.is_small_string() {
        let a = lhs_val.as_small_string();
        let b = rhs_val.as_small_string();
        a.as_bytes().cmp(b.as_bytes())
    } else {
        let lhs = CheckedTextBytes::resolve(state, lhs_val)?;
        let rhs = CheckedTextBytes::resolve(state, rhs_val)?;
        lhs.as_slice().cmp(rhs.as_slice())
    };
    Ok(match ordering {
        std::cmp::Ordering::Less => -1,
        std::cmp::Ordering::Equal => 0,
        std::cmp::Ordering::Greater => 1,
    })
}

/// An exact directory hit, shared by classification and decoding under one
/// immutable VM borrow. This proves neither a Text layout nor read permission.
struct RecordAllocation<'a> {
    state: &'a InterpreterState,
    object: heap::Object,
    payload_size: usize,
}

impl<'a> RecordAllocation<'a> {
    #[inline]
    fn lookup(state: &'a InterpreterState, address: *mut u8) -> Maybe<Self> {
        let backing = state.heap.exact_backing(address)?;
        // SAFETY: exact_backing supplied the allocator's original occupied
        // header. The VM borrow prevents retirement while decoding it.
        let object = unsafe { heap::Object::from_raw(backing.owner?.cast()) }?;
        Some(Self { state, object, payload_size: backing.payload_size? })
    }
}

/// A read capability obtained from live storage, valid until the next mutation.
pub(crate) struct TextStorage {
    pub object: heap::Object,
    pub data: *const u8,
    pub len: usize,
    pub capacity: usize,
    inline: bool,
}

impl TextStorage {
    #[inline]
    pub fn checked(state: &InterpreterState, value: Value) -> InterpreterResult<Self> {
        if !value.is_regular_ptr() || value.is_nil() {
            return Err(invalid("Text requires a live record allocation"));
        }
        let record = RecordAllocation::lookup(state, value.as_ptr::<u8>())
            .ok_or_else(|| invalid("Text requires a live record allocation"))?;
        Self::from_record(record)
    }

    #[inline]
    fn from_record(record: RecordAllocation<'_>) -> InterpreterResult<Self> {
        let RecordAllocation { state, object, payload_size } = record;
        let pointer = object.as_ptr();
        let header = object.header();
        if !header.is_valid()
            || header.type_id != TypeId::TEXT
            || (header.size as usize) < heap::TEXT_RECORD_SIZE
            || payload_size != header.size as usize
        {
            return Err(invalid("Text requires its complete declared record"));
        }
        // Fast path for producer-stamped `TEXT_INLINE` records: validate all
        // three fields and inline byte bounds without out-of-line checks.
        if header.flags.contains(heap::ObjectFlags::TEXT_INLINE) {
            // SAFETY: `header.size >= TEXT_RECORD_SIZE == 24` and `payload_size == header.size`.
            let fields = unsafe {
                pointer.cast::<u8>().add(heap::OBJECT_HEADER_SIZE).cast::<Value>()
            };
            let (f0, f1, f2) = unsafe {
                (
                    fields.read_unaligned(),
                    fields.add(1).read_unaligned(),
                    fields.add(2).read_unaligned(),
                )
            };
            if f1.is_inline_int() && f2.is_inline_int() {
                let l = super::arith_helpers::inline_int_i64(f1);
                let c = super::arith_helpers::inline_int_i64(f2);
                if l >= 0 && c >= 0 {
                    let len = l as usize;
                    let capacity = c as usize;
                    if capacity == 0 || len <= capacity {
                        let readable = if capacity == 0 {
                            len
                        } else {
                            capacity.saturating_add(1)
                        };
                        let inline_start =
                            pointer as usize + heap::OBJECT_HEADER_SIZE + heap::TEXT_RECORD_SIZE;
                        let inline_end =
                            pointer as usize + heap::OBJECT_HEADER_SIZE + payload_size;
                        if readable == 0 && f0.is_regular_ptr() {
                            let data = f0.as_ptr::<u8>() as *const u8;
                            let address = data as usize;
                            let inline = address >= inline_start && address <= inline_end;
                            return Ok(Self {
                                object,
                                data,
                                len,
                                capacity,
                                inline,
                            });
                        }
                        if f0.is_regular_ptr() {
                            let data = f0.as_ptr::<u8>() as *const u8;
                            let address = data as usize;
                            if address >= inline_start
                                && address.checked_add(readable).is_some_and(|end| end <= inline_end)
                            {
                                return Ok(Self {
                                    object,
                                    data,
                                    len,
                                    capacity,
                                    inline: true,
                                });
                            }
                        }
                    }
                }
            }
        }
        Self::from_record_slow(state, object, payload_size)
    }

    #[cold]
    #[inline(never)]
    fn from_record_slow(
        state: &InterpreterState,
        object: heap::Object,
        _payload_size: usize,
    ) -> InterpreterResult<Self> {
        let pointer = object.as_ptr();
        let header = object.header();
        // SAFETY: the entire three-slot record is in the live allocation.
        let (data, len, capacity) = unsafe {
            let fields = pointer.cast::<u8>().add(heap::OBJECT_HEADER_SIZE).cast::<Value>();
            let f0 = fields.read_unaligned();
            let f1 = fields.add(1).read_unaligned();
            let f2 = fields.add(2).read_unaligned();
            let (len, capacity) = if f1.is_inline_int() && f2.is_inline_int() {
                let l = super::arith_helpers::inline_int_i64(f1);
                let c = super::arith_helpers::inline_int_i64(f2);
                if l < 0 || c < 0 {
                    return Err(invalid(
                        "Text length and capacity must be nonnegative Int values",
                    ));
                }
                (l as usize, c as usize)
            } else {
                let natural = |value: Value| {
                    value
                        .try_as_i64()
                        .and_then(|value| usize::try_from(value).ok())
                        .ok_or_else(|| {
                            invalid("Text length and capacity must be nonnegative Int values")
                        })
                };
                let l = natural(f1)?;
                let c = natural(f2)?;
                if !f1.is_int() {
                    return Err(invalid("Text requires its byte-buffer codec"));
                }
                (l, c)
            };
            let data: *const u8 = if f0.is_regular_ptr() {
                f0.as_ptr::<u8>() as *const u8
            } else if f0.is_nil() {
                std::ptr::null()
            } else if f0.is_ptr() {
                f0.as_ptr::<u8>() as *const u8
            } else if f0.is_inline_int() {
                super::arith_helpers::inline_int_i64(f0) as usize as *const u8
            } else if f0.is_int() {
                f0.as_i64() as usize as *const u8
            } else {
                f0.to_bits() as *const u8
            };
            (data, len, capacity)
        };
        if capacity != 0 && len > capacity {
            return Err(invalid("Text length exceeds its capacity"));
        }
        let readable = if capacity == 0 { len } else {
            capacity.checked_add(1).ok_or_else(|| invalid("Text extent overflow"))?
        };
        let address = data as usize;
        let inline_start = pointer as usize + heap::OBJECT_HEADER_SIZE + heap::TEXT_RECORD_SIZE;
        let inline_end = pointer as usize + heap::OBJECT_HEADER_SIZE + header.size as usize;
        let inline = address >= inline_start
            && address.checked_add(readable).is_some_and(|end| end <= inline_end);
        if readable != 0 && !inline {
            let backing = state.heap.backing_view(data.cast_mut());
            let managed = backing.data == data.cast_mut()
                && backing.payload_size.is_some_and(|size| readable <= size);
            let raw = super::cbgr::bridge_extent_room(state, address)
                .is_some_and(|size| readable <= size);
            if !managed && !raw {
                return Err(invalid("Text byte buffer exceeds its live allocation"));
            }
        }
        Ok(Self { object, data, len, capacity, inline })
    }

    /// A typed clone copies the current initialized bytes immediately. A
    /// prior epoch is eligible only for the producer's complete immutable
    /// record, through disjoint writes and without a projected address.
    /// This grants neither a reference nor authority to destroy the input.
    #[inline]
    pub(super) fn clone_source(&self, state: &InterpreterState) -> bool {
        if self.private_read(state) {
            return true;
        }
        let owner = self.object.as_ptr().addr();
        self.inline
            && self.capacity == 0
            && self.object.epoch() != state.heap.current_epoch()
            && self.object.uninterrupted_inline_text(&state.heap)
            && self.len.checked_add(heap::TEXT_RECORD_SIZE) == Some(self.object.header().size as usize)
            && self.data == self.object.data_ptr().wrapping_add(heap::TEXT_RECORD_SIZE).cast_const()
            && !state.heap.has_projections(owner)
            // A raw mutable address may name an interior byte or field.
            && state.cbgr_mutable_ptrs.is_empty()
            && (state.source_heap_slots.is_empty()
                || !state.source_heap_slots.contains_key(&owner))
            && (state.cbgr_bridge_extents.is_empty()
                || super::cbgr::bridge_extent_room(state, self.data.addr()).is_none())
            && self.read_extent(state).is_ok()
    }

    /// The Text record and a separately allocated byte buffer can have
    /// different epochs. Only an exact owned-buffer receipt can admit a
    /// bridge allocation. append_extent rechecks its full capacity, rights,
    /// generation, revocation and outstanding projections.
    pub(super) fn private_read(&self, state: &InterpreterState) -> bool {
        let epoch = state.heap.current_epoch();
        let flags = self.object.header().flags;
        let stale = self.object.epoch() != epoch;
        if (stale && !flags.contains(heap::ObjectFlags::MODULE_LITERAL))
            || (!state.cbgr_mutable_ptrs.is_empty()
                && state.cbgr_mutable_ptrs.contains(&self.data.addr()))
        {
            return false;
        }
        let receipt = flags & heap::ObjectFlags::TEXT_STORAGE;
        let valid = if receipt == heap::ObjectFlags::TEXT_OWNED_BUFFER {
            super::ffi_extended::cbgr_user_header_generation(state, self.data.addr() as i64)
                .is_some_and(|(generation, issued)| {
                    generation != verum_common::cbgr::GEN_UNALLOCATED && issued == epoch
                })
        } else if self.inline {
            // An inline byte region lies strictly inside a live managed Heap
            // allocation, which is disjoint from raw OS `cbgr_user_allocate`
            // bridge extents.
            true
        } else {
            self.len == 0
                && (state.cbgr_bridge_extents.is_empty()
                    || super::cbgr::bridge_extent_room(state, self.data.addr()).is_none())
        };
        valid
            && self.append_extent(state, Capabilities::READ).is_ok()
            // The ordinary current-epoch path already has authority. Only
            // an older allocation needs the additional literal check.
            && (!stale || self.live_literal(state))
    }

    // Unrelated writes advance the issuing clock even while a literal remains
    // in the same module slot. Only its original, complete, immutable inline
    // payload can cross that boundary. Never re-stamp a header or a reference.
    fn live_literal(&self, state: &InterpreterState) -> bool {
        use heap::ObjectFlags;
        let header = self.object.header();
        let owner = self.object.as_ptr().addr();
        if header.flags != (ObjectFlags::MODULE_LITERAL | ObjectFlags::TEXT_INLINE)
            || !self.inline
            || self.capacity != 0
            || self.len.checked_add(heap::TEXT_RECORD_SIZE) != Some(header.size as usize)
            || self.data != self.object.data_ptr().wrapping_add(heap::TEXT_RECORD_SIZE).cast_const()
            || state.heap.has_projections(owner)
            || (!state.cbgr_mutable_ptrs.is_empty()
                && state.cbgr_mutable_ptrs.contains(&owner))
        {
            return false;
        }
        // READ and the exact payload extent have already been established.
        let Some(original) = state.text_literal_source(&self.object) else {
            return false;
        };
        original.len() == self.len
            && self.object.data_slice().get(heap::TEXT_RECORD_SIZE..) == Some(original)
    }

    /// Validate both the descriptor and its backing allocation for shared reads.
    /// Allows concurrent read projections on the same buffer while enforcing
    /// producer receipts, generation/epoch checks, and `Capabilities::READ`.
    #[inline]
    pub(crate) fn read_extent(&self, state: &InterpreterState) -> InterpreterResult<usize> {
        self.validate_release(state)?;
        self.readable_prefix(state)
    }

    /// Typed copying can read an initialized raw record without acquiring
    /// permission to destroy it. Its descriptor and byte source must both
    /// grant READ, just as for a checked Text operation.
    #[inline]
    pub(super) fn readable_prefix(&self, state: &InterpreterState) -> InterpreterResult<usize> {
        use super::byte_span::require;

        let header = self.object.header();
        require(header.capabilities, Capabilities::READ)?;
        if self.inline {
            return Ok(self.len);
        }
        self.readable_prefix_out_of_line(state, header)
    }

    #[cold]
    #[inline(never)]
    fn readable_prefix_out_of_line(
        &self,
        state: &InterpreterState,
        header: &heap::ObjectHeader,
    ) -> InterpreterResult<usize> {
        use super::byte_span::{check_bridge_access, require};

        // An owned allocation still contains its terminator when len and
        // capacity are both zero. Its release receipt survives revocation.
        let has_owner = !self.data.is_null()
            && header.flags.contains(heap::ObjectFlags::TEXT_OWNED_BUFFER);
        if self.len != 0 || has_owner {
            if let Some((base, _)) = super::cbgr::bridge_extent(state, self.data.addr()) {
                check_bridge_access(state, base, Capabilities::READ)?;
            } else {
                let owner = state.heap.get_object(self.data.cast_mut())
                    .ok_or_else(|| invalid("Text read requires live byte storage"))?;
                require(owner.header().capabilities, Capabilities::READ)?;
            }
        }
        Ok(self.len)
    }

    /// Validate both the descriptor and its backing allocation. Bounds and
    /// receipt alone do not grant access to a retired or restricted buffer.
    fn append_extent(&self, state: &InterpreterState, access: u16) -> InterpreterResult<usize> {
        use super::byte_span::{check_bridge_access, require};

        self.validate_release(state)?;
        let header = self.object.header();
        require(header.capabilities, access)?;
        let writing = access & Capabilities::WRITE != 0;
        if writing && (self.capacity == 0 || header.flags.intersects(
            heap::ObjectFlags::MODULE_LITERAL | heap::ObjectFlags::TEXT_BORROWED,
        )) {
            return Err(invalid("Text append requires exclusive reserved storage"));
        }
        let extent = if self.capacity == 0 { self.len } else { self.capacity + 1 };
        if !self.inline && extent != 0 {
            if let Some((base, _)) = super::cbgr::bridge_extent(state, self.data.addr()) {
                check_bridge_access(state, base, access)?;
                if state.heap.has_projections(base) || state.source_heap_slots.contains_key(&base) {
                    return Err(invalid("Text append requires unprojected byte storage"));
                }
            } else {
                let owner = state.heap.get_object(self.data.cast_mut())
                    .ok_or_else(|| invalid("Text append requires live byte storage"))?;
                require(owner.header().capabilities, access)?;
            }
        }
        Ok(extent)
    }

    /// Only a storage producer can set these flags. In particular neither a
    /// nominal TEXT tag nor a positive capacity is a destruction receipt.
    #[inline]
    pub fn validate_release(&self, state: &InterpreterState) -> InterpreterResult<()> {
        let flags = self.object.header().flags;
        let receipt = flags & heap::ObjectFlags::TEXT_STORAGE;
        if receipt == heap::ObjectFlags::TEXT_INLINE {
            if self.inline || self.len == 0 && self.capacity == 0 { return Ok(()); }
        } else if receipt == heap::ObjectFlags::TEXT_BORROWED {
            if self.capacity == 0 { return Ok(()); }
        } else if receipt == heap::ObjectFlags::TEXT_OWNED_BUFFER {
            if self.data.is_null() && self.len == 0 && self.capacity == 0 { return Ok(()); }
            let extent = self.capacity.checked_add(1)
                .ok_or_else(|| invalid("Text owned extent overflow"))?;
            if state.cbgr_bridge_extents.get(&(self.data as usize)) == Some(&extent) {
                return Ok(());
            }
        }
        Err(invalid("Text destruction requires its producer-issued storage receipt"))
    }

    /// Retire contents after validation, leaving an empty mutable descriptor.
    /// A subsequent typed drop can release that descriptor without double free.
    pub fn release_contents(&self, state: &mut InterpreterState) -> InterpreterResult<()> {
        self.validate_release(state)?;
        if self.object.header().flags.contains(heap::ObjectFlags::MODULE_LITERAL) {
            return Err(invalid("module-owned Text storage cannot be mutated"));
        }
        if self.object.header().flags.contains(heap::ObjectFlags::TEXT_OWNED_BUFFER)
            && !self.data.is_null()
        {
            super::ffi_extended::cbgr_user_deallocate(state, self.data as i64);
        }
        // SAFETY: this checked live descriptor is exclusively borrowed by the
        // executing mutation. No user code runs between validation and clearing.
        unsafe {
            let fields = self.object.data_ptr().cast::<Value>();
            fields.write(Value::nil());
            fields.add(1).write(Value::from_i64(0));
            fields.add(2).write(Value::from_i64(0));
            let header = &mut *self.object.as_ptr();
            header.flags.remove(heap::ObjectFlags::TEXT_STORAGE);
            header.flags.insert(heap::ObjectFlags::TEXT_BORROWED);
        }
        Ok(())
    }

    pub fn destroy(self, state: &mut InterpreterState) -> InterpreterResult<()> {
        self.validate_release(state)?;
        self.destroy_validated(state);
        Ok(())
    }

    /// Fast read-only slice projection for a verified inline `TextStorage`
    /// without re-running out-of-line validation.
    #[inline]
    pub(crate) fn is_inline(&self) -> bool {
        self.inline
    }

    /// Release a Text whose `validate_release` check just succeeded with no
    /// intervening guest code. Preserves `MODULE_LITERAL` immutability and
    /// owned CBGR buffer deallocation.
    #[inline]
    pub fn destroy_validated(self, state: &mut InterpreterState) {
        let flags = self.object.header().flags;
        if flags.contains(heap::ObjectFlags::MODULE_LITERAL) {
            return;
        }
        if !self.inline
            && flags.contains(heap::ObjectFlags::TEXT_OWNED_BUFFER)
            && !self.data.is_null()
        {
            super::ffi_extended::cbgr_user_deallocate(state, self.data as i64);
        }
        // SAFETY: `validate_release` retained the exact owned record and retired
        // any separate owned buffer. `Heap::free` revokes projections and
        // allocation membership immediately.
        unsafe { state.heap.free(self.object); }
    }
}
