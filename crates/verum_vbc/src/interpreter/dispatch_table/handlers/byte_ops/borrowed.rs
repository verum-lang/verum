//! Ephemeral read authority over immutable Text. The borrow of the VM
//! forbids reentry, heap/epoch changes and writes to owners. Never cache a
//! pointer or a small-string address in the instruction plan.

use super::super::{cbgr_helpers, text_storage::TextStorage};
use super::{InterpreterState, Value, check_view_length, heap, memory_collections, require_extent};
use crate::value::SmallString;
use verum_common::Maybe;

pub(in crate::interpreter::dispatch_table::handlers) enum BorrowedBytes<'a> {
    Inline(SmallString),
    Borrowed(&'a [u8]),
}

impl<'a> BorrowedBytes<'a> {
    pub fn from_text(state: &'a InterpreterState, value: Value) -> Maybe<Self> {
        // Follow live register hops as the ordinary AsBytes does. Raw,
        // projected, fat and interior references stay on the ordinary path.
        let value = cbgr_helpers::require_register_value(state, value).ok()?;
        if value.is_small_string() {
            return Some(Self::Inline(value.as_small_string()));
        }
        if !value.is_regular_ptr() {
            return None;
        }
        memory_collections::direct_record(state, value)?;
        let storage = TextStorage::checked(state, value).ok()?;
        if !storage.private_read(state) {
            return None;
        }
        let len = check_view_length(storage.len as u64, 1, "AsBytes").ok()?;
        if len == 0 {
            return Some(Self::Borrowed(&[]));
        }
        let ptr = storage.data.cast_mut();
        require_extent(state, ptr, len, "AsBytes").ok()?;
        // SAFETY: the complete checked Text extent is readable and live.
        // The shared borrow expires before any publication or safepoint.
        Some(Self::Borrowed(unsafe {
            std::slice::from_raw_parts(ptr, len)
        }))
    }

    pub fn bytes(&self) -> &[u8] {
        match self {
            Self::Inline(s) => s.as_bytes(),
            Self::Borrowed(bytes) => bytes,
        }
    }

    pub fn charge(&self) -> usize {
        let inline = match self {
            Self::Inline(s) => s.as_bytes().len(),
            Self::Borrowed(_) => 0,
        };
        heap::OBJECT_HEADER_SIZE + 16 + inline
    }
}
