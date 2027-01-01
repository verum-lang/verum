//! Admit disjoint owners once per run. A record projection is read-only
//! until publication. Only direct lists can participate in a store.
use super::super::{
    arith_helpers::inline_int_i64,
    cbgr_helpers,
    list_storage::{self, DirectList},
    memory_collections::{DirectRecord, direct_record, index_receiver},
};
use crate::{
    instruction::Reg,
    interpreter::{OBJECT_HEADER_SIZE, RegisterFile, state::InterpreterState},
    jit::verify::{
        ArrayElemKind, MAX_JIT_VIEWS, RecordFieldKind, VerifiedArrayViewParam, ViewKind,
        classify_record_field,
    },
    types::{TypeId, TypeKind},
    value::{Capabilities, Value},
};
use verum_common::Maybe;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Origin {
    Direct,
    Caller,
    Field,
}

struct View {
    owner_bits: u64,
    backing: usize,
    len: usize,
    register: Reg,
    element: ArrayElemKind,
    writable: bool,
    origin: Origin,
}

// A borrowed view may follow exactly one immutable reference to a live
// older frame. Neither register can be a destination in this window.
fn input_owner(state: &InterpreterState, receiver: Value) -> Maybe<Value> {
    let owner = if receiver.is_cbgr_regref() {
        let slot = receiver.cbgr_regref_abs();
        if !state.config.cbgr_enabled
            || receiver.cbgr_regref_is_mut()
            || !state.registers.is_live_slot(slot)
            || state
                .registers
                .belongs_to_current_frame(slot, state.reg_base())
        {
            return None;
        }
        // A packed register reference has neither high generation bits nor
        // an epoch. Leave ambiguous reuse to the ordinary one-step handler.
        let (generation, epoch) = state.registers.get_generation_epoch(slot);
        // Slot epochs wrap at 16 bits. A zero epoch proves freshness only
        // while the whole register file has seen fewer than 2^16 rollovers.
        if epoch != 0
            || state.registers.global_epoch() > u64::from(u16::MAX)
            || generation == 0
            || generation >> crate::value::CBGR_REGREF_GEN_BITS != 0
            || !cbgr_helpers::checked_operand_generation(
                receiver.cbgr_regref_generation(),
                generation,
            )
        {
            return None;
        }
        state.registers.get_absolute(slot)
    } else {
        receiver
    };
    owner.is_regular_ptr().then_some(owner)
}

// Only used during admission. Never keep the physical borrow in the plan,
// across a store or past publication of the private register image.
fn record_input(
    state: &InterpreterState,
    receiver: Value,
    type_id: TypeId,
    field_count: u16,
) -> Maybe<DirectRecord<'_>> {
    let owner = input_owner(state, receiver)?;
    let record = direct_record(state, owner)?;
    let descriptor = state.module.get_type(type_id)?;
    let ptr = owner.as_ptr::<u8>();
    let bytes = usize::from(field_count).checked_mul(size_of::<Value>())?;
    let allocation = state.heap.backing_view_for(ptr, bytes);
    let object = state
        .heap
        .get_object(ptr.wrapping_add(OBJECT_HEADER_SIZE))?;
    if descriptor.kind != TypeKind::Record
        || !descriptor.type_params.is_empty()
        || !descriptor.variants.is_empty()
        || field_count == 0
        || descriptor.fields.len() != usize::from(field_count)
        || allocation.owner != Some(ptr)
        || allocation.payload_size != Some(bytes)
        || object.type_id() != type_id
        || !object.header().layout_matches_descriptor(descriptor)
        || !object.header().is_plain_storage()
        || !object.has_capability(Capabilities::READ)
        || state.heap.has_projections(record.address())
    {
        return None;
    }
    Some(record)
}

impl View {
    #[inline]
    fn accepts(&self, word: Value) -> bool {
        match self.element {
            ArrayElemKind::Int => word.is_inline_int(),
            ArrayElemKind::Float => word.is_float(),
            ArrayElemKind::TaggedValue => false,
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
        if !state.cbgr_mutable_ptrs.is_empty()
            || !state.cbgr_ref_creation_epoch.is_empty()
            || (self.origin != Origin::Direct && !state.source_heap_slots.is_empty())
        {
            let offset = slot.checked_mul(size_of::<Value>())?;
            let address = self
                .backing
                .checked_add(OBJECT_HEADER_SIZE)?
                .checked_add(offset)?;
            if state.cbgr_mutable_ptrs.contains(&address)
                || state.cbgr_ref_creation_epoch.contains_key(&address)
                || (self.origin != Origin::Direct && state.source_heap_slots.contains_key(&address))
            {
                return None;
            }
        }
        Some(index)
    }
}

// An indirect input can name a descriptor whose extent or backing
// metadata is stale. Check the managed descriptor before borrowing its
// three words. DirectList separately checks the buffer and its capacity.
fn check_indirect_list(state: &InterpreterState, owner: Value) -> Maybe<()> {
    if !owner.is_regular_ptr() {
        return None;
    }
    let ptr = owner.as_ptr::<u8>();
    let bytes = 3 * size_of::<Value>();
    let allocation = state.heap.backing_view_for(ptr, bytes);
    if allocation.owner != Some(ptr) || allocation.payload_size != Some(bytes) {
        return None;
    }
    for word in 0..3 {
        let address = allocation
            .data
            .addr()
            .checked_add(word * size_of::<Value>())?;
        if state.cbgr_mutable_ptrs.contains(&address)
            || state.cbgr_ref_creation_epoch.contains_key(&address)
            || state.source_heap_slots.contains_key(&address)
        {
            return None;
        }
    }
    Some(())
}

pub(super) struct Arrays<'a> {
    state: &'a mut InterpreterState,
    views: [Maybe<View>; MAX_JIT_VIEWS],
    borrowed: bool,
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
            return Some(Self {
                state,
                views,
                borrowed: false,
            });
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
        let projected = params
            .iter()
            .any(|p| matches!(p.kind, ViewKind::Record { .. }));
        if projected && params.iter().any(|p| p.writable) {
            return None;
        }
        let mut borrowed = projected;
        let mut used = 0;
        let mut reserve = |address: usize, indirect: bool| {
            let data = address.checked_add(OBJECT_HEADER_SIZE)?;
            if occupied[..used].contains(&address)
                || state.source_heap_slots.contains_key(&address)
                || state.cbgr_ref_creation_epoch.contains_key(&address)
                || state.cbgr_ref_creation_epoch.contains_key(&data)
                || ((projected || indirect)
                    && (state.cbgr_mutable_ptrs.contains(&address)
                        || state.cbgr_mutable_ptrs.contains(&data)
                        || state.source_heap_slots.contains_key(&data)))
            {
                return None;
            }
            occupied[used] = address;
            used += 1;
            Some(())
        };
        let mut records = [const { None }; MAX_JIT_VIEWS];
        for (index, param) in params.iter().enumerate() {
            if usize::from(param.view_idx) != index || param.param_idx >= frame.reg_count {
                return None;
            }
            let register = Reg(param.param_idx);
            let (owner, elem, origin, fixed) = match param.kind {
                ViewKind::DynamicArray { elem } => {
                    let receiver = state.get_reg(register);
                    if receiver.is_cbgr_regref() {
                        if param.writable {
                            return None;
                        }
                        let owner = input_owner(state, receiver)?;
                        check_indirect_list(state, owner)?;
                        borrowed = true;
                        (owner, elem, Origin::Caller, None)
                    } else {
                        (receiver, elem, Origin::Direct, None)
                    }
                }
                ViewKind::Record {
                    type_id,
                    field_count,
                } => {
                    let record =
                        record_input(state, state.get_reg(register), type_id, field_count)?;
                    reserve(record.address(), true)?;
                    records[index] = Some((register, type_id, record));
                    continue;
                }
                ViewKind::RecordFieldArray {
                    owner_view_idx,
                    field_idx,
                    elem,
                    fixed_len,
                } => {
                    let (root, type_id, record) =
                        records.get(usize::from(owner_view_idx))?.as_ref()?;
                    let declared = match classify_record_field(&state.module, *type_id, field_idx)?
                    {
                        RecordFieldKind::FixedArray(kind, length) => (kind, Some(length)),
                        RecordFieldKind::List(kind) => (kind, None),
                        RecordFieldKind::Scalar(_) => return None,
                    };
                    let slot = usize::from(field_idx);
                    let address = record
                        .address()
                        .checked_add(OBJECT_HEADER_SIZE)?
                        .checked_add(slot.checked_mul(size_of::<Value>())?)?;
                    if *root != register
                        || declared != (elem, fixed_len)
                        || state.cbgr_mutable_ptrs.contains(&address)
                        || state.cbgr_ref_creation_epoch.contains_key(&address)
                        || state.source_heap_slots.contains_key(&address)
                    {
                        return None;
                    }
                    let word = record.field(slot)?;
                    check_indirect_list(state, word)?;
                    (word, elem, Origin::Field, fixed_len)
                }
                _ => return None,
            };
            let (list, backing) = if param.writable {
                DirectList::borrow_frame_output(state, owner)?
            } else {
                DirectList::borrow_frame_input(state, owner, None)?
            };
            if let Some(length) = fixed
                && usize::try_from(length).ok()? != list.len()
            {
                return None;
            }
            // Require the ordinary GetE resolver to agree on this direct List.
            // Do this after validating both allocations so a forwarded slot
            // or a Shared carrier never initiates an extra indirection here.
            if origin == Origin::Caller
                && index_receiver(state, state.get_reg(register))
                    .ok()?
                    .to_bits()
                    != owner.to_bits()
            {
                return None;
            }
            reserve(owner.as_ptr::<u8>().addr(), origin != Origin::Direct)?;
            reserve(backing, origin != Origin::Direct)?;
            views[index] = Some(View {
                owner_bits: owner.to_bits(),
                backing,
                len: list.len(),
                register,
                element: elem,
                writable: param.writable,
                origin,
            });
        }
        Some(Self {
            state,
            views,
            borrowed,
        })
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
        // A publication can replace a reference or its target without
        // changing a generation. No borrowed view survives that boundary.
        if self.borrowed {
            self.views.fill_with(|| None);
        }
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
        if target.origin != Origin::Direct || !target.writable || !target.accepts(value) {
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
    /// Return the exact GetF result, including the descriptor tag. The root
    /// was pinned at admission. No SetE, guest call or register mutation is
    /// possible while this receipt exists.
    #[inline]
    pub(super) fn field(&self, view: u8, obj: Reg) -> Maybe<Value> {
        let input = self.views.get(usize::from(view))?.as_ref()?;
        (input.register == obj && input.origin == Origin::Field)
            .then(|| Value::from_bits(input.owner_bits))
    }

    #[inline]
    pub(super) fn get_field(&mut self, view: u8, owner: Value, idx: Value) -> Maybe<Value> {
        let slot = usize::from(view);
        let input = self.views.get(slot)?.as_ref()?;
        if input.origin != Origin::Field || input.owner_bits != owner.to_bits() {
            return None;
        }
        self.read(slot, input.register, idx, Some(owner))
    }

    #[inline]
    pub(super) fn get(&mut self, view: u8, arr: Reg, idx: Value) -> Maybe<Value> {
        self.read(usize::from(view), arr, idx, None)
    }

    #[inline]
    fn read(&mut self, slot: usize, arr: Reg, idx: Value, projected: Maybe<Value>) -> Maybe<Value> {
        let input = self.views.get(slot)?.as_ref()?;
        if (input.origin == Origin::Field) != projected.is_some() {
            return None;
        }
        let index = input.index(self.state, arr, idx)?;
        // Bind only the lists this segment actually touches. Neither the
        // owner word nor a backing key serves as a pointer to dereference.
        let loan = &mut self.lists[slot];
        if loan.is_none() {
            let owner = match input.origin {
                Origin::Direct => self.state.get_reg(arr),
                Origin::Field => projected?,
                Origin::Caller => {
                    // No frame change or register publication can intervene.
                    // Reborrow from the caller after each disjoint SetE.
                    let receiver = self.state.get_reg(arr);
                    if !receiver.is_cbgr_regref() {
                        return None;
                    }
                    input_owner(self.state, receiver)?
                }
            };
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
