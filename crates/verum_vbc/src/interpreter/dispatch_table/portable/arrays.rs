//! Admit disjoint List owners once per run. Only their identities and
//! bounds cross SetE. Each physical read loan ends before publication.
use super::super::{arith_helpers::inline_int_i64, list_storage::DirectList, memory_collections};
use crate::{
    instruction::Reg,
    interpreter::{DispatchResult, OBJECT_HEADER_SIZE, RegisterFile, state::InterpreterState},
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

    /// Immediately after permits_store and publication. The ordinary direct
    /// SetE checks the current rights and live range before the final write.
    /// It cannot replace the descriptor or backing, or issue a new loan.
    #[inline]
    pub(super) fn store(&mut self, view: u8, arr: Reg, idx: Reg, value: Reg) -> bool {
        let Some(Some(target)) = self.views.get(usize::from(view)) else {
            return false;
        };
        target.writable
            && target.register == arr
            && self.state.get_reg(arr).to_bits() == target.owner_bits
            && matches!(
                memory_collections::set_index(self.state, arr, idx, value),
                Ok(DispatchResult::Continue)
            )
    }
}

impl Segment<'_> {
    #[inline]
    fn element(&mut self, view: u8, arr: Reg, idx: Value) -> Maybe<(&View, Value)> {
        let slot = usize::from(view);
        let input = self.views.get(slot)?.as_ref()?;
        if input.register != arr || !idx.is_inline_int() {
            return None;
        }
        let index = inline_int_i64(idx);
        if usize::try_from(index).ok()? >= input.len {
            return None;
        }
        // The complete live prefix was checked by DirectList. A loan
        // can name the interior slot even if neither header was borrowed.
        if !self.state.cbgr_mutable_ptrs.is_empty()
            || !self.state.cbgr_ref_creation_epoch.is_empty()
        {
            let offset = usize::try_from(index)
                .ok()?
                .checked_mul(size_of::<Value>())?;
            let address = input
                .backing
                .checked_add(OBJECT_HEADER_SIZE)?
                .checked_add(offset)?;
            if self.state.cbgr_mutable_ptrs.contains(&address)
                || self.state.cbgr_ref_creation_epoch.contains_key(&address)
            {
                return None;
            }
        }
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
        input.accepts(value).then_some((input, value))
    }

    #[inline]
    pub(super) fn get(&mut self, view: u8, arr: Reg, idx: Value) -> Maybe<Value> {
        Some(self.element(view, arr, idx)?.1)
    }

    #[inline]
    pub(super) fn permits_store(&mut self, view: u8, arr: Reg, idx: Value, value: Value) -> bool {
        self.element(view, arr, idx)
            .is_some_and(|(input, _)| input.writable && input.accepts(value))
    }
}

#[cfg(test)]
#[path = "../../../../tests/interpreter/portable_arrays.rs"]
mod tests;
