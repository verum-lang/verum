//! Per-visit loans for a numeric cycle. A read-only trace may borrow
//! several invariant collections, a writing trace only its append target.
//! No address is part of a cached executable plan.
use super::super::super::list_storage::{DirectAppend, DirectList};
use super::{InterpreterState, Plan, Value, cbgr};
use crate::interpreter::heap::{self, OBJECT_HEADER_SIZE};
use crate::types::TypeId;
use verum_common::Maybe;

pub(super) const ROOTS: usize = 4;

pub(super) enum Storage<'a> {
    Scalar,
    Append(DirectAppend<'a>, u8),
    Reads([Maybe<Reader<'a>>; ROOTS]),
}

pub(super) enum Reader<'a> {
    Values(DirectList<'a>),
    Bytes {
        data: std::ptr::NonNull<u8>,
        len: usize,
        loan: std::marker::PhantomData<&'a InterpreterState>,
    },
}

impl<'a> Storage<'a> {
    pub(super) fn borrow(state: &'a mut InterpreterState, base: u32, plan: &Plan) -> Maybe<Self> {
        if let Some((list, lane)) = plan.append {
            let owner = state.registers.get(base, list);
            return Some(Self::Append(DirectAppend::borrow(state, owner)?, lane));
        }
        if plan.reads.is_empty() {
            return Some(Self::Scalar);
        }
        let mut readers = [const { None }; ROOTS];
        for (index, &reg) in plan.reads.iter().enumerate() {
            readers[index] = Some(Reader::borrow(state, state.registers.get(base, reg))?);
        }
        Some(Self::Reads(readers))
    }

    #[inline]
    pub(super) fn read(&self, id: u8, index: i64) -> Maybe<Value> {
        self.read_as(id, index, super::Lane::input, Value::from_i64)
    }

    #[inline]
    pub(super) fn read_int(&self, id: u8, index: i64) -> Maybe<i64> {
        self.read_as(id, index, super::Lane::input, |n| n)
    }

    #[inline]
    pub(super) fn read_float(&self, id: u8, index: i64) -> Maybe<i64> {
        // A byte view always produces an integer, even when its value is 0.
        let Self::Reads(readers) = self else {
            return None;
        };
        let Reader::Values(list) = readers[usize::from(id)].as_ref()? else {
            return None;
        };
        super::words::float_input(list.get(index)?)
    }

    #[inline]
    fn read_as<T>(
        &self,
        id: u8,
        index: i64,
        unpack: impl FnOnce(Value) -> Maybe<T>,
        byte: impl FnOnce(i64) -> T,
    ) -> Maybe<T> {
        let Self::Reads(readers) = self else {
            return None;
        };
        match readers[usize::from(id)].as_ref()? {
            Reader::Values(list) => unpack(list.get(index)?),
            Reader::Bytes { data, len, .. } => {
                let index = usize::try_from(index).ok()?;
                if index >= *len {
                    return None;
                }
                // SAFETY: the byte view and entire backing extent were
                // validated on entry. Read only the selected byte after all
                // preceding guards. The immutable loan excludes relocation,
                // release and mutation until the last read of this visit.
                Some(byte(i64::from(unsafe { data.as_ptr().add(index).read() })))
            }
        }
    }
}

impl<'a> Reader<'a> {
    fn borrow(state: &'a InterpreterState, owner: Value) -> Maybe<Self> {
        // Direct owners only. Leave references, projections, shared
        // carriers and mutable interiors to GetE at the original PC.
        if !owner.is_regular_ptr() {
            return None;
        }
        let address = owner.as_ptr::<u8>();
        if state.cbgr_mutable_ptrs.contains(&(address as usize)) {
            return None;
        }
        let object = state
            .heap
            .get_object(address.wrapping_add(OBJECT_HEADER_SIZE))?;
        if object.type_id() != TypeId::BYTE_SLICE {
            return DirectList::borrow(state, owner).map(Self::Values);
        }
        if object.size() < 16 {
            return None;
        }
        let (data, len) = heap::value_as_byte_slice(&owner)?;
        let len = usize::try_from(len).ok()?;
        let data = std::ptr::NonNull::new(data)?;
        // A raw descriptor alone proves no backing extent. Accept a live
        // bridge allocation, the stable U8 buffer of inline text, or
        // storage inside a managed text or byte literal.
        let covered = if let Some((base, size)) =
            cbgr::bridge_projection_extent(state, data.as_ptr().addr()).ok()?
        {
            size.checked_sub(data.as_ptr().addr() - base)? >= len
        } else {
            state.heap.covers_byte_view(data.as_ptr(), len)
        };
        (covered && len <= isize::MAX as usize).then_some(Self::Bytes {
            data,
            len,
            loan: std::marker::PhantomData,
        })
    }
}
