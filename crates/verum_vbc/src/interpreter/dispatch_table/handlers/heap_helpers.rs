//! Shared heap-marshaling helpers for the Tier-0 intercept modules
//! (`shell_runtime`, `file_runtime`, `env_runtime`, `stdio_runtime`,
//! `process_runtime`, `net_runtime`).
//!
//! Pre-extraction, every sibling module carried a verbatim copy of
//! these primitives — `alloc_byte_list`, `alloc_record_n_fields`,
//! `wrap_in_variant`, `lookup_type_id_by_name`, `extract_text_arg`,
//! `extract_byte_slice`, `read_buffer_capacity`, `write_into_byte_slice`.
//! ~500 lines duplicated across six files, with a real history of
//! drift: the `alloc_byte_list` Value-per-element layout fix had to
//! be applied THREE times after the same defect was originally
//! introduced in three modules.
//!
//! This module is the single canonical source. Sibling modules
//! `use super::heap_helpers::{...}` — adding a new intercept module
//! costs zero copy-paste of these primitives.
//!
//! # Layout invariants this module encodes
//!
//!  * **Variant heap-record**: `[ObjectHeader][tag:u32][n_fields:u32]
//!  [Value;N]`. Constructed via [`wrap_in_variant`].
//!  * **Plain record**: `[ObjectHeader][Value;N]`. Constructed via
//!  [`alloc_record_n_fields`].
//!  * **`List<T>` triple-header**: `[len:Value][cap:Value][backing:Value]`
//!  where backing is `[ObjectHeader][Value;cap]` — one Value-slot
//!  per element regardless of T. `bytes[i]` reads via
//!  `*(backing as *const Value).add(i)` (see
//!  `memory_collections::handle_get_index` LIST arm). Constructed
//!  via [`alloc_byte_list`]; reverse-decoded via
//!  [`extract_byte_slice`].
//!
//! Any change to these layouts must update BOTH this module AND the
//! `memory_collections` GetE/SetE handlers in lockstep.

use super::super::super::error::{InterpreterError, InterpreterResult};
use super::cbgr_helpers::{decode_cbgr_ref, is_cbgr_ref};
use super::string_helpers::extract_string;
use crate::interpreter::heap;
use crate::interpreter::state::InterpreterState;
use crate::types::TypeId;
use crate::value::Value;

// ============================================================================
// TypeId resolution
// ============================================================================

/// Resolve a stdlib type name (e.g. `"Result"`, `"TcpStream"`) to its
/// runtime [`TypeId`] in the loaded module's type table. Filters out
/// `TypeKind::Protocol` to avoid name collisions with the protocol
/// declarations (the impl-typed records are what we want to allocate).
///
/// Returns `None` when the type isn't loaded — caller falls back to
/// the synthetic-id pattern: `verum_common::layout::SYNTHETIC_RECORD_TYPE_ID`
/// for records and `verum_common::layout::synthetic_variant_type_id(tag)`
/// for variants. The interpreter accepts both at a slight semantic cost
/// (variant rendering falls through the global tag-scan in
/// `format_variant_for_print_depth`).
pub(super) fn lookup_type_id_by_name(state: &InterpreterState, name: &str) -> Option<TypeId> {
    // O(1) HashMap lookup against `state.type_name_index`, populated
    // once at `with_config` and extended at every `load_module`.
    // Pre-cache, this helper did a linear scan of `state.module.types`
    // on EVERY invocation — for the 163 stdlib-runtime callsites in
    // this module on stdlib-heavy programs that equates to
    // N_callsites × N_types per IO operation.
    state.type_name_index.get(name).copied()
}

// ============================================================================
// Record / variant allocation
// ============================================================================

/// Allocate a heap record with N field slots — `[ObjectHeader][Value;N]`.
/// Used for stdlib record types like `Output { status, stdout_bytes,
/// stderr_bytes }`, `TcpStream { fd, peer_addr }`, etc.
pub(super) fn alloc_record_n_fields(
    state: &mut InterpreterState,
    type_name: &str,
    fields: &[Value],
) -> InterpreterResult<Value> {
    let type_id = lookup_type_id_by_name(state, type_name)
        .unwrap_or(TypeId(verum_common::layout::SYNTHETIC_RECORD_TYPE_ID));
    alloc_declared_record(state, type_id, fields)
}

pub(super) fn alloc_declared_record(
    state: &mut InterpreterState,
    type_id: TypeId,
    fields: &[Value],
) -> InterpreterResult<Value> {
    use heap::OBJECT_HEADER_SIZE;
    let payload_size = fields.len() * std::mem::size_of::<Value>();
    let obj = state.heap.alloc(type_id, payload_size)?;
    state.record_allocation();
    // SAFETY: the fresh allocation owns precisely fields.len() aligned Value slots.
    let data_ptr = unsafe { (obj.as_ptr() as *mut u8).add(OBJECT_HEADER_SIZE) as *mut Value };
    // SAFETY: the input and fresh result are disjoint, and the allocation fits every field.
    unsafe { std::ptr::copy_nonoverlapping(fields.as_ptr(), data_ptr, fields.len()) };
    Ok(Value::from_ptr(obj.as_ptr() as *mut u8))
}

/// Allocate a heap variant of a sum type — `[ObjectHeader][tag:u32]
/// [n_fields:u32][Value;N]`. `tag` is the variant index in the sum
/// type's declaration order (e.g. `Result.Ok = 0`, `Result.Err = 1`).
pub(super) fn wrap_in_variant(
    state: &mut InterpreterState,
    type_name: &str,
    tag: u32,
    fields: &[Value],
) -> InterpreterResult<Value> {
    // These host API return types have ABI identities even when a lazy
    // application has no descriptors or a user module reuses the short name.
    use verum_common::well_known_types::type_names;
    let type_id = match type_name {
        type_names::MAYBE => TypeId::MAYBE,
        type_names::RESULT => TypeId::RESULT,
        _ => lookup_type_id_by_name(state, type_name)
            .unwrap_or(TypeId(verum_common::layout::synthetic_variant_type_id(tag))),
    };
    let field_count = fields.len() as u32;
    let obj = state.heap.alloc_variant(type_id, tag, field_count)?;
    state.record_allocation();
    let base = obj.as_ptr() as *mut u8;
    // SAFETY: alloc returned a live heap object whose data section is
    // sized for the variant `(tag, field_count, payload[0..N])` layout;
    // `field_count` matches the number of payload writes below.
    unsafe {
        for (i, v) in fields.iter().enumerate() {
            *heap::variant_payload_ptr_mut(base, i) = *v;
        }
    }
    Ok(Value::from_ptr(base))
}

/// Allocate a fixed byte array using the same packed U8 carrier as NewByteArray.
/// Fixed arrays have no List length/capacity/backing header.
pub(super) fn alloc_byte_array(
    state: &mut InterpreterState,
    bytes: &[u8],
) -> InterpreterResult<Value> {
    let object = state.heap.alloc_with_init(TypeId::U8, bytes.len(), |payload| {
        payload.copy_from_slice(bytes);
    })?;
    state.record_allocation();
    Ok(Value::from_ptr(object.as_ptr() as *mut u8))
}

// ============================================================================
// Byte-list construction + decoding (List<Byte>)
// ============================================================================

/// Allocate a `List<Byte>` heap value from a Rust byte slice.
///
/// **Layout** — three-Value header `[len, cap, backing_ptr]` where
/// backing is one Value-slot per element (each byte boxed as
/// `Value::from_i64(b as i64)`). Matches the canonical List<T>
/// shape from `method_dispatch::handle_call_method`'s empty-List
/// path so script-side `bytes[i]` reads the actual byte rather than
/// header bits.
pub(super) fn alloc_byte_list(
    state: &mut InterpreterState,
    bytes: &[u8],
) -> InterpreterResult<Value> {
    use heap::OBJECT_HEADER_SIZE;
    let len = bytes.len();
    let cap = if len < 16 { 16 } else { len };
    let backing = state.heap.alloc_array(TypeId::LIST, cap)?;
    state.record_allocation();
    let backing_data =
        unsafe { (backing.as_ptr() as *mut u8).add(OBJECT_HEADER_SIZE) as *mut Value };
    for (i, b) in bytes.iter().enumerate() {
        unsafe {
            *backing_data.add(i) = Value::from_i64(*b as i64);
        }
    }
    let list = state
        .heap
        .alloc(TypeId::LIST, 3 * std::mem::size_of::<Value>())?;
    state.record_allocation();
    let data_ptr = unsafe { (list.as_ptr() as *mut u8).add(OBJECT_HEADER_SIZE) as *mut Value };
    unsafe {
        *data_ptr = Value::from_i64(len as i64);
        *data_ptr.add(1) = Value::from_i64(cap as i64);
        *data_ptr.add(2) = Value::from_ptr(backing.as_ptr() as *mut u8);
    }
    Ok(Value::from_ptr(list.as_ptr() as *mut u8))
}

/// Allocate a `List<Byte>` heap value with **packed-byte backing** —
/// 1 byte per element instead of one NaN-boxed Value (8 bytes) per
/// element.  Closes red-team §4: at 10K connections × 16-KiB read
/// buffer, this drops the steady-state heap from 1.28 GiB to 160 MiB.
///
/// **Layout** — three-Value header `[len, cap, backing_ptr]` tagged
/// with `TypeId::BYTE_LIST`; `backing` is a contiguous `[u8; cap]`
/// region in heap-managed memory.  The list-shaped read primitives
/// (`extract_byte_slice`, `read_buffer_capacity`, `write_into_byte_slice`)
/// dispatch on the header's `TypeId` to walk either the canonical
/// Value-per-element backing (`LIST`) or this packed backing
/// (`BYTE_LIST`).
///
/// **Mutation discipline** — this allocator is appropriate when the
/// caller knows the result is consumed read-only (intrinsic results:
/// stdout, stderr, file contents).  Script-side `.push()` /
/// `.pop()` / `.set()` against a `BYTE_LIST` requires the
/// matching writer-handler migration (tracked separately) — until
/// that lands, prefer [`alloc_byte_list`] for mutable byte lists.
#[allow(dead_code)]
pub(super) fn alloc_byte_list_packed(
    state: &mut InterpreterState,
    bytes: &[u8],
) -> InterpreterResult<Value> {
    use heap::OBJECT_HEADER_SIZE;
    let len = bytes.len();
    let cap = if len < 16 { 16 } else { len };
    let backing = state.heap.alloc(TypeId::BYTE_LIST, cap)?;
    state.record_allocation();
    let backing_data = unsafe { (backing.as_ptr() as *mut u8).add(OBJECT_HEADER_SIZE) };
    if !bytes.is_empty() {
        unsafe {
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), backing_data, len);
        }
    }
    let list = state
        .heap
        .alloc(TypeId::BYTE_LIST, 3 * std::mem::size_of::<Value>())?;
    state.record_allocation();
    let data_ptr = unsafe { (list.as_ptr() as *mut u8).add(OBJECT_HEADER_SIZE) as *mut Value };
    unsafe {
        *data_ptr = Value::from_i64(len as i64);
        *data_ptr.add(1) = Value::from_i64(cap as i64);
        *data_ptr.add(2) = Value::from_ptr(backing.as_ptr() as *mut u8);
    }
    Ok(Value::from_ptr(list.as_ptr() as *mut u8))
}

/// Copy the elements of a byte argument, including borrowed subranges.
/// Managed projections check the issuing owner's lifetime and read permission.
/// Empty Vec when the value isn't a byte container.
pub(super) fn extract_byte_slice(state: &InterpreterState, reg: u16, caller_base: u32) -> InterpreterResult<Vec<u8>> {
    let v = state
        .registers
        .get(caller_base, crate::instruction::Reg(reg));
    // T1130 — PEEL BOTH REF ENCODINGS, via the one authority.
    //
    // A `&T` argument reaches an intercept in two shapes: a CBGR
    // REGISTER-ref (from `&var`), and a heap-anchored INTERIOR pointer
    // tracked in `state.cbgr_mutable_ptrs` (from `&record.field` or
    // `&list[i]`, emitted by `RefField`). This helper peeled only the
    // first, so a `List<Byte>` held in a record field arrived as the
    // raw slot pointer, matched none of the shape branches below, and
    // fell out of the tail as an EMPTY vector.
    //
    // Measured: `Text.from_utf8(&r.body)` answered `Ok("")` for a
    // ten-byte field — not `Err`, a well-formed answer about no data —
    // and it TRAVELLED: passing `&r.body` through a user function and
    // calling from_utf8 on the parameter was empty too, because the
    // reference is still the same interior pointer. `&r.body[..]`, a
    // clone, and a local all worked.
    //
    // `resolve_arg_value` is the canonical peel (it also guards the
    // bridge-extent case where an interior pointer must NOT be
    // dereferenced) and `file_runtime` already routes through it. This
    // is the fourth instance of the class recorded at T0403 / T0899 /
    // T0911: a deref helper that knows register-refs and not interior
    // pointers is a latent `&field`-argument corruptor.
    let unwrapped = if super::cbgr_helpers::is_cbgr_ref(&v) {
        v
    } else {
        super::cbgr_helpers::resolve_arg_value(state, v)?
    };
    let unwrapped = super::cbgr_helpers::require_register_value(state, unwrapped)?;
    if unwrapped.is_fat_ref() {
        state.heap.readable_slice_access(unwrapped.as_fat_ref())?;
    }
    if let Some(len) = state.heap.projection_len(unwrapped)? {
        let mut bytes = Vec::with_capacity(len);
        for index in 0..len {
            let value = state.heap.read_projected_index(unwrapped, index)?;
            let byte = value.try_as_i64().and_then(|n| u8::try_from(n).ok())
                .ok_or_else(|| InterpreterError::InvalidOperand {
                    message: "byte slice contains a value outside the Byte range".into(),
                })?;
            bytes.push(byte);
        }
        return Ok(bytes);
    }
    Ok(bytes_from_resolved_slice(unwrapped))
}

fn bytes_from_resolved_slice(unwrapped: Value) -> Vec<u8> {
    // BYTE_SLICE byte view (`Text.as_bytes()`, ARCH-P5): raw
    // `{ptr, len}` payload — the canonical typed `&[Byte]` shape.
    if let Some((p, len)) = heap::value_as_byte_slice(&unwrapped) {
        let len = len as usize;
        if len == 0 {
            return Vec::new();
        }
        // SAFETY: BYTE_SLICE producer contract — `len` readable bytes
        // at `p` (never-null).
        return unsafe { std::slice::from_raw_parts(p, len) }.to_vec();
    }
    if unwrapped.is_fat_ref() {
        let fr = unwrapped.as_fat_ref();
        let len = fr.len() as usize;
        if fr.ptr().is_null() || len == 0 {
            return Vec::new();
        }
        return match fr.reserved {
            1 => unsafe { std::slice::from_raw_parts(fr.ptr(), len) }.to_vec(),
            0 => {
                let mut out = Vec::with_capacity(len);
                for i in 0..len {
                    let elem = unsafe { *(fr.ptr() as *const Value).add(i) };
                    out.push(elem.as_i64() as u8);
                }
                out
            }
            _ => Vec::new(),
        };
    }
    if unwrapped.is_ptr() && !unwrapped.is_nil() {
        let ptr = unwrapped.as_ptr::<u8>();
        if ptr.is_null() {
            return Vec::new();
        }
        let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
        if header.type_id == TypeId::LIST {
            let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
            let len = unsafe { (*data_ptr).as_i64() } as usize;
            let backing_v = unsafe { *data_ptr.add(2) };
            if backing_v.is_regular_ptr() && !backing_v.is_nil() {
                let backing = backing_v.as_ptr::<u8>();
                if !backing.is_null() {
                    let backing_data =
                        unsafe { backing.add(heap::OBJECT_HEADER_SIZE) as *const Value };
                    let mut out = Vec::with_capacity(len);
                    for i in 0..len {
                        out.push(unsafe { (*backing_data.add(i)).as_i64() } as u8);
                    }
                    return out;
                }
            }
        }
        if header.type_id == TypeId::BYTE_LIST {
            // Packed-byte backing — `[u8; cap]` after the backing
            // ObjectHeader.  One byte per element; no Value boxing.
            let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
            let len = unsafe { (*data_ptr).as_i64() } as usize;
            let backing_v = unsafe { *data_ptr.add(2) };
            if backing_v.is_regular_ptr() && !backing_v.is_nil() {
                let backing = backing_v.as_ptr::<u8>();
                if !backing.is_null() && len > 0 {
                    let backing_data = unsafe { backing.add(heap::OBJECT_HEADER_SIZE) };
                    return unsafe { std::slice::from_raw_parts(backing_data, len) }.to_vec();
                }
                return Vec::new();
            }
        }
    }
    Vec::new()
}

/// Capacity of a byte buffer for sizing `recv()` — the slice's
/// declared length when it's a FatRef, the list's len when it's
/// `List<Byte>` (canonical or packed-byte layout). Returns None
/// when the shape isn't recognised.
pub(super) fn read_buffer_capacity(v: Value) -> Option<usize> {
    if v.is_fat_ref() {
        return Some(v.as_fat_ref().len() as usize);
    }
    // BYTE_SLICE byte view (ARCH-P5): the declared length is payload
    // slot 1.
    if let Some((_p, len)) = heap::value_as_byte_slice(&v) {
        return Some(len as usize);
    }
    if v.is_ptr() && !v.is_nil() {
        let ptr = v.as_ptr::<u8>();
        if ptr.is_null() {
            return None;
        }
        let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
        if header.type_id.is_list_like() {
            // Both `LIST` and `BYTE_LIST` share the 3-Value header
            // shape `[len, cap, backing_ptr]`; the layout difference
            // is in the backing only.  `len` (slot 0) is the same
            // across both.
            let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *const Value };
            return Some(unsafe { (*data_ptr).as_i64() } as usize);
        }
    }
    None
}

/// Write `bytes` into the backing of a `&mut [Byte]`-shaped value.
/// Best-effort no-op when the shape isn't recognised — the script's
/// `Ok(n)` arm conveys the byte count regardless, so a partial
/// write doesn't corrupt the caller's view of how many bytes
/// arrived. Updates the List header's `len` field to reflect
/// bytes actually written (so the script's subsequent `.len()` /
/// `.iter()` see the new logical length).
pub(super) fn write_into_byte_slice(v: Value, bytes: &[u8]) {
    if v.is_fat_ref() {
        let fr = v.as_fat_ref();
        let cap = fr.len() as usize;
        let n = bytes.len().min(cap);
        if fr.ptr().is_null() || n == 0 {
            return;
        }
        match fr.reserved {
            1 => unsafe {
                std::ptr::copy_nonoverlapping(bytes.as_ptr(), fr.ptr(), n);
            },
            0 => {
                let dst = fr.ptr() as *mut Value;
                for i in 0..n {
                    unsafe { *dst.add(i) = Value::from_i64(bytes[i] as i64) };
                }
            }
            _ => {}
        }
        return;
    }
    if v.is_ptr() && !v.is_nil() {
        let ptr = v.as_ptr::<u8>();
        if ptr.is_null() {
            return;
        }
        let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
        if header.type_id == TypeId::LIST {
            let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
            let cap = unsafe { (*data_ptr.add(1)).as_i64() } as usize;
            let n = bytes.len().min(cap);
            let backing_v = unsafe { *data_ptr.add(2) };
            if backing_v.is_regular_ptr() && !backing_v.is_nil() {
                let backing = backing_v.as_ptr::<u8>();
                if !backing.is_null() {
                    let backing_data =
                        unsafe { backing.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
                    for i in 0..n {
                        unsafe {
                            *backing_data.add(i) = Value::from_i64(bytes[i] as i64);
                        }
                    }
                    unsafe {
                        *data_ptr = Value::from_i64(n as i64);
                    }
                }
            }
            return;
        }
        if header.type_id == TypeId::BYTE_LIST {
            // Packed-byte backing: write bytes directly via memcpy.
            let data_ptr = unsafe { ptr.add(heap::OBJECT_HEADER_SIZE) as *mut Value };
            let cap = unsafe { (*data_ptr.add(1)).as_i64() } as usize;
            let n = bytes.len().min(cap);
            let backing_v = unsafe { *data_ptr.add(2) };
            if backing_v.is_regular_ptr() && !backing_v.is_nil() {
                let backing = backing_v.as_ptr::<u8>();
                if !backing.is_null() && n > 0 {
                    let backing_data = unsafe { backing.add(heap::OBJECT_HEADER_SIZE) };
                    unsafe {
                        std::ptr::copy_nonoverlapping(bytes.as_ptr(), backing_data, n);
                        *data_ptr = Value::from_i64(n as i64);
                    }
                }
            }
        }
    }
}

// ============================================================================
// Text argument extraction
// ============================================================================

/// Extract a `&Text` argument from a register, transparently
/// handling CBGR-style register references (negative-int encoding
/// of `&self`/`&mut self`) and thin-ref auto-deref (heap-pointer-
/// to-Value).
pub(super) fn extract_text_arg(state: &InterpreterState, reg: u16, caller_base: u32) -> InterpreterResult<String> {
    let v = state
        .registers
        .get(caller_base, crate::instruction::Reg(reg));
    let mut unwrapped = if is_cbgr_ref(&v) {
        let (abs_index, _) = decode_cbgr_ref(v);
        state.registers.get_absolute(abs_index)
    } else {
        v
    };
    if unwrapped.is_thin_ref() {
        let tr = state.heap.thin_ref(unwrapped)?;
        if !tr.ptr.is_null() {
            unwrapped = unsafe { *(tr.ptr as *const Value) };
        }
    }
    Ok(extract_string(&unwrapped, state))
}

/// CBGR-or-thin-ref unwrap of a Value — the canonical first step
/// before any heap-shape probe of an `&self`/`&mut self` receiver.
pub(super) fn unwrap_ref(state: &InterpreterState, v: Value) -> InterpreterResult<Value> {
    let mut cur = if is_cbgr_ref(&v) {
        let (abs_index, _) = decode_cbgr_ref(v);
        state.registers.get_absolute(abs_index)
    } else {
        v
    };
    if cur.is_thin_ref() {
        let tr = state.heap.thin_ref(cur)?;
        if !tr.ptr.is_null() {
            cur = unsafe { *(tr.ptr as *const Value) };
        }
    }
    Ok(cur)
}

// ============================================================================
// Receiver-shape probes
// ============================================================================

/// Generic shape probe — returns true iff `v` is a heap pointer to
/// an object whose TypeId resolves (in the loaded module's type
/// table) to a type named `name`. Used by the method-dispatch
/// hooks to gate their intercepts on the receiver actually being
/// the expected stdlib type. The first descriptor owns a TypeId, just as
/// in runtime layout and CBGR lookup; a later duplicate cannot authorize
/// a different name. The module's shared index avoids a table scan per probe.
pub(super) fn is_record_typed_as(state: &InterpreterState, v: Value, name: &str) -> bool {
    if !v.is_ptr() || v.is_nil() {
        return false;
    }
    let ptr = v.as_ptr::<u8>();
    if ptr.is_null() {
        return false;
    }
    let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
    let Some(index) = state.module.type_index_by_id(header.type_id) else {
        return false;
    };
    #[cfg(test)]
    record_probe_tests::record_descriptor_visit();
    let descriptor = &state.module.types[index];
    state.module.strings.get(descriptor.name) == Some(name)
}

#[cfg(test)]
#[path = "../../../../tests/unit/record_probe_tests.rs"]
mod record_probe_tests;

#[cfg(test)]
#[path = "../../../../tests/unit/byte_slice_projection.rs"]
mod byte_slice_projection;

#[cfg(test)]
mod host_variant_tests {
    use super::*;
    use std::sync::Arc;
    use verum_common::well_known_types::{maybe_success_tag, result_success_tag, type_names};

    #[test]
    fn builtin_host_results_keep_their_abi_identity_with_shadowed_names() {
        let mut state = InterpreterState::new(Arc::new(crate::module::VbcModule::new("test".into())));
        for (name, expected, tag) in [
            (type_names::MAYBE, TypeId::MAYBE, maybe_success_tag()),
            (type_names::RESULT, TypeId::RESULT, result_success_tag()),
        ] {
            state.type_name_index.insert(name.to_owned(), TypeId(9000));
            let item = wrap_in_variant(&mut state, name, tag, &[Value::from_i64(71)]).unwrap();
            let ptr = item.as_ptr::<u8>();
            // The host constructor just allocated this variant in state's live heap.
            let header = unsafe { heap::ObjectHeader::ref_or_stub(ptr) };
            assert_eq!(header.type_id, expected);
            assert_eq!(unsafe { heap::variant_tag(ptr) }, tag);
        }
    }
}
