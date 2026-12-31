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

/// Proof for the most recent immutable module literal in one shared VM
/// borrow. The receipt is local to this borrow, never a register number or
/// a cached guest address. It cannot cross a heap mutation or reentry.
pub(in crate::interpreter::dispatch_table::handlers) struct TextReads<'a> {
    state: &'a InterpreterState,
    literal: Maybe<Value>,
}

impl<'a> TextReads<'a> {
    pub fn new(state: &'a InterpreterState) -> Self {
        Self {
            state,
            literal: None,
        }
    }

    pub fn read(&mut self, value: Value) -> Maybe<BorrowedBytes<'a>> {
        BorrowedBytes::checked(self.state, value, |owner| self.literal = Some(owner))
    }

    /// Only the storage action of DropTyped(Text). The caller still owns
    /// the work budget, exception and cleanup guards, and slot retirement.
    /// A normal Text (including a borrowed descriptor) must release its
    /// header even when the underlying bytes have a different owner.
    pub fn storage_unchanged(&self, value: Value) -> bool {
        if value.is_unit() || value.is_small_string() {
            return true;
        }
        if self
            .literal
            .is_some_and(|owner| owner.to_bits() == value.to_bits())
        {
            return true;
        }
        let Ok(storage) = TextStorage::checked(self.state, value) else {
            return false;
        };
        storage
            .object
            .header()
            .flags
            .contains(heap::ObjectFlags::MODULE_LITERAL)
            && storage.validate_release(self.state).is_ok()
    }
}

impl<'a> BorrowedBytes<'a> {
    pub fn from_text(state: &'a InterpreterState, value: Value) -> Maybe<Self> {
        Self::checked(state, value, |_| {})
    }

    fn checked(
        state: &'a InterpreterState,
        value: Value,
        literal: impl FnOnce(Value),
    ) -> Maybe<Self> {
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
        let bytes = if len == 0 {
            &[][..]
        } else {
            let ptr = storage.data.cast_mut();
            require_extent(state, ptr, len, "AsBytes").ok()?;
            // SAFETY: the complete checked Text extent is readable and live.
            // The shared borrow expires before publication or a safepoint.
            unsafe { std::slice::from_raw_parts(ptr, len) }
        };
        // private_read already checked the exact release receipt. A
        // reference may have resolved to a different value at entry.
        // Remember the verified direct owner only after the final guard.
        if storage
            .object
            .header()
            .flags
            .contains(heap::ObjectFlags::MODULE_LITERAL)
        {
            literal(value);
        }
        Some(Self::Borrowed(bytes))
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
