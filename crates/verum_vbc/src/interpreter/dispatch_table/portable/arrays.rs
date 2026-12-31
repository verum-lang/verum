//! Admit disjoint List owners once per run. Only their identities and
//! bounds cross SetE. Each physical read loan ends before the next write.
use super::super::{
    arith_helpers::inline_int_i64,
    list_storage::{self, DirectList},
};
use crate::{
    instruction::Reg,
    interpreter::{OBJECT_HEADER_SIZE, RegisterFile, state::InterpreterState},
    jit::verify::{ArrayElemKind, MAX_JIT_VIEWS, VerifiedArrayViewParam, ViewKind},
    value::Value,
};
use verum_common::Maybe;

struct View {
    owner_bits: u64,
    backing: usize,
    len: usize,
    register: Reg,
    element: ArrayElemKind,
    writable: bool,
}

impl View {
    #[inline]
    fn accepts(&self, word: Value) -> bool {
        match self.element {
            ArrayElemKind::Int => word.is_inline_int(),
            ArrayElemKind::Float => word.is_float(),
        }
    }

    #[inline]
    fn index(&self, state: &InterpreterState, arr: Reg, idx: Value) -> Maybe<i64> {
        if self.register != arr || !idx.is_inline_int() {
            return None;
        }
        let index = inline_int_i64(idx);
        let slot = usize::try_from(index).ok()?;
        if slot >= self.len {
            return None;
        }
        // A loan can name the interior slot even if neither allocation
        // header was borrowed. Check it before reading the previous value.
        if !state.cbgr_mutable_ptrs.is_empty() || !state.cbgr_ref_creation_epoch.is_empty() {
            let offset = slot.checked_mul(size_of::<Value>())?;
            let address = self
                .backing
                .checked_add(OBJECT_HEADER_SIZE)?
                .checked_add(offset)?;
            if state.cbgr_mutable_ptrs.contains(&address)
                || state.cbgr_ref_creation_epoch.contains_key(&address)
            {
                return None;
            }
        }
        Some(index)
    }
}

pub(super) struct Arrays<'a> {
    state: &'a mut InterpreterState,
    views: [Maybe<View>; MAX_JIT_VIEWS],
}

pub(super) struct Segment<'a> {
    state: &'a InterpreterState,
    views: &'a [Maybe<View>; MAX_JIT_VIEWS],
    lists: [Maybe<DirectList<'a>>; MAX_JIT_VIEWS],
}

impl<'a> Arrays<'a> {
    pub(super) fn borrow(
        state: &'a mut InterpreterState,
        params: &[VerifiedArrayViewParam],
    ) -> Maybe<Self> {
        let mut views = [const { None }; MAX_JIT_VIEWS];
        if params.is_empty() {
            return Some(Self { state, views });
        }
        let frame = state.call_stack.current()?;
        if params.len() > MAX_JIT_VIEWS
            || !state.registers.direct_access()
            || frame.reg_base.checked_add(u32::from(frame.reg_count))? as usize
                != state.registers.top()
            || state.scalar_recording.is_some()
            || state.hessian_input.is_some()
            || !state.grad_reg_nodes.is_empty()
        {
            return None;
        }
        // A descriptor can double as another view's backing. Check all
        // allocation pairs together, including two distinct headers which
        // name the same buffer. No addresses enter the cached plan.
        let mut occupied = [0usize; 2 * MAX_JIT_VIEWS];
        for (index, param) in params.iter().enumerate() {
            if usize::from(param.view_idx) != index || param.param_idx >= frame.reg_count {
                return None;
            }
            let ViewKind::DynamicArray { elem } = param.kind else {
                return None;
            };
            let register = Reg(param.param_idx);
            let owner = state.get_reg(register);
            let (list, backing) = if param.writable {
                DirectList::borrow_frame_output(state, owner)?
            } else {
                DirectList::borrow_frame_input(state, owner, None)?
            };
            for (k, address) in [owner.as_ptr::<u8>().addr(), backing]
                .into_iter()
                .enumerate()
            {
                let n = index * 2 + k;
                if occupied[..n].contains(&address)
                    || state.source_heap_slots.contains_key(&address)
                    || state.cbgr_ref_creation_epoch.contains_key(&address)
                    || state
                        .cbgr_ref_creation_epoch
                        .contains_key(&address.checked_add(OBJECT_HEADER_SIZE)?)
                {
                    return None;
                }
                occupied[n] = address;
            }
            views[index] = Some(View {
                owner_bits: owner.to_bits(),
                backing,
                len: list.len(),
                register,
                element: elem,
                writable: param.writable,
            });
        }
        Some(Self { state, views })
    }

    #[inline]
    pub(super) fn segment(&self) -> (&InterpreterState, Segment<'_>) {
        let state = &*self.state;
        (
            state,
            Segment {
                state,
                views: &self.views,
                lists: [const { None }; MAX_JIT_VIEWS],
            },
        )
    }

    // The linker excludes every view owner from the scalar publication set.
    // No guest call, capacity change or heap mutation other than the checked
    // element store can occur during this exclusive borrow.
    #[inline]
    pub(super) fn registers_mut(&mut self) -> &mut RegisterFile {
        &mut self.state.registers
    }

    /// The read segment has ended. The index and new word come from the
    /// private window, including any uncommitted slot retirements. Only the
    /// pinned List owner may be read from the physical frame. On refusal
    /// leave the store itself to dispatch after publishing that prefix.
    #[inline]
    pub(super) fn store_word(&mut self, view: u8, arr: Reg, idx: Value, value: Value) -> bool {
        let Some(Some(target)) = self.views.get(usize::from(view)) else {
            return false;
        };
        if !target.writable || !target.accepts(value) {
            return false;
        }
        let Some(index) = target.index(self.state, arr, idx) else {
            return false;
        };
        let owner = self.state.get_reg(arr);
        owner.to_bits() == target.owner_bits
            && list_storage::store_frame_word(
                self.state,
                owner,
                target.backing,
                target.len,
                index,
                value,
            )
    }
}

impl Segment<'_> {
    #[inline]
    pub(super) fn get(&mut self, view: u8, arr: Reg, idx: Value) -> Maybe<Value> {
        let slot = usize::from(view);
        let input = self.views.get(slot)?.as_ref()?;
        let index = input.index(self.state, arr, idx)?;
        // Bind only the lists this segment actually touches. Neither the
        // owner word nor a backing key serves as a pointer to dereference.
        let loan = &mut self.lists[slot];
        if loan.is_none() {
            let owner = self.state.get_reg(arr);
            if owner.to_bits() != input.owner_bits {
                return None;
            }
            let list = DirectList::borrow(self.state, owner)?;
            if list.len() != input.len {
                return None;
            }
            *loan = Some(list);
        }
        let value = loan.as_ref()?.get(index)?;
        input.accepts(value).then_some(value)
    }
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/portable_arrays.rs"]
mod tests;
