//! VBC collection constructors own both allocations until publication.
use crate::{
    interpreter::{error::InterpreterResult, heap, state::InterpreterState},
    types::TypeId,
    value::Value,
};
use verum_common::Maybe;

pub(super) const DEFAULT_CAP: usize = verum_common::layout::DEFAULT_COLLECTION_CAPACITY as usize;

#[derive(Clone, Copy)]
pub(super) enum Storage {
    List,
    Map,
    Set,
    // The method ABI also exposes a fourth slot for tombstone accounting.
    MethodMap,
    MethodSet,
}

impl Storage {
    pub(super) fn method(receiver: Maybe<&str>) -> Maybe<Self> {
        match receiver? {
            "List" => Some(Self::List),
            "Map" => Some(Self::MethodMap),
            "Set" => Some(Self::MethodSet),
            _ => None,
        }
    }

    pub(super) fn construct(
        self,
        state: &mut InterpreterState,
        requested: usize,
    ) -> InterpreterResult<Value> {
        let capacity = match self {
            Self::List if requested != 0 => requested,
            _ => requested.max(DEFAULT_CAP),
        };
        let (owner, _) = self.allocate(state, capacity)?;
        Ok(Value::from_ptr(owner.as_ptr().cast::<u8>()))
    }

    #[inline]
    pub(super) fn allocate(
        self,
        state: &mut InterpreterState,
        capacity: usize,
    ) -> InterpreterResult<(heap::Object, heap::Object)> {
        self.allocate_with(state, capacity, None, |_| None)
    }

    /// A verified, uninterrupted fill can construct the final backing after
    /// owner allocation. An initial prefix remains hidden at length zero
    /// until its caller commits or clears it before any guest access.
    #[inline]
    pub(super) fn allocate_with(
        self,
        state: &mut InterpreterState,
        mut capacity: usize,
        prefix: Maybe<(usize, Value)>,
        fill: impl FnOnce(&mut InterpreterState) -> Maybe<(heap::Object, usize, usize)>,
    ) -> InterpreterResult<(heap::Object, heap::Object)> {
        let (kind, slots) = match self {
            Self::List => (TypeId::LIST, 3),
            Self::Map => (TypeId::MAP, 3),
            Self::Set => (TypeId::SET, 3),
            Self::MethodMap => (TypeId::MAP, 4),
            Self::MethodSet => (TypeId::SET, 4),
        };
        let owner = state.heap.alloc(kind, slots * size_of::<Value>())?;
        state.record_allocation();
        let mut length = 0;
        let reservation = match self {
            Self::List => match fill(state) {
                Some((backing, cap, len)) => {
                    capacity = cap;
                    length = len;
                    Ok(backing)
                }
                None => {
                    let (len, seed) = prefix.unwrap_or((0, Value::from_bits(0)));
                    state
                        .heap
                        .alloc_array_prefix(TypeId::LIST, capacity, len, seed)
                }
            },
            _ => state.heap.alloc_hash_buckets(capacity),
        };
        let backing = match reservation {
            Ok(backing) => backing,
            Err(error) => {
                // SAFETY: the fresh descriptor has never been published and
                // owns no backing yet. Existing register owners are untouched.
                unsafe { state.heap.free(owner) };
                return Err(error);
            }
        };
        state.record_allocation();
        let data = owner.data_ptr().cast::<Value>();
        // SAFETY: the fresh descriptor has exactly 'slots' aligned Values.
        // Both allocations are live and no other writer can observe the header.
        unsafe {
            data.write(Value::from_i64(length as i64));
            data.add(1).write(Value::from_i64(capacity as i64));
            data.add(2)
                .write(Value::from_ptr(backing.as_ptr().cast::<u8>()));
            if slots == 4 {
                data.add(3).write(Value::from_i64(0));
            }
        }
        Ok((owner, backing))
    }
}

#[cfg(test)]
#[path = "../../../../tests/unit/empty_collection.rs"]
mod tests;
