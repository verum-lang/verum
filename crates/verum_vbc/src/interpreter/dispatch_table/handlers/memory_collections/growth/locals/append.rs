//! The public List and all elements stay live. Only obsolete storage of a
//! fresh list whose address is exclusively borrowed by actual appends may
//! retire. Neither a method name nor an observed capacity change suffices.
use super::{
    Allocation, FunctionId, InterpreterState, Locals, Maybe, OBJECT_HEADER_SIZE, Object, Reg,
    Value, eligible, slot_generation,
};
use crate::{
    TypeId,
    interpreter::transient::{AppendPlan, ProofSlots},
};

mod entry;

#[derive(Default)]
pub(super) struct Builders {
    cache: ProofSlots<(FunctionId, Reg, u32), AppendPlan, 64>,
    pub depth: usize,
    active: Maybe<Builder>,
    pub(super) entry: Maybe<verum_common::Heap<entry::Entry>>,
    awaiting: bool,
}

struct Builder {
    site: u8,
    base: u32,
    binding: Reg,
    root_slot: (u32, u16),
    binding_slot: (u32, u16),
    reads_ints: bool,
    owner: Allocation,
    buffer: Allocation,
    count: usize,
    capacity: usize,
    pending: Maybe<u32>,
}

impl Builders {
    // This is evidence of the exact frame and of *every* selected call,
    // not a test on the result's nominal type. Nothing is retired here.
    pub(super) fn returning(&self, state: &InterpreterState, result: Value) -> Maybe<()> {
        let b = self.active.as_ref()?;
        let &(function, root, _) = self.cache.selected(b.site)?.0;
        let frame = state.call_stack.current()?;
        if self.depth != state.call_stack.depth()
            || self.awaiting
            || b.pending.is_some()
            || frame.function != function
            || frame.reg_base != b.base
            || !result.is_regular_ptr()
            || result.as_ptr::<u8>().addr() != b.owner.address
            || state.get_reg(root).to_bits() != result.to_bits()
            || state.get_reg(b.binding).to_bits() != result.to_bits()
            || slot_generation(state, b.base, root)? != b.root_slot
            || slot_generation(state, b.base, b.binding)? != b.binding_slot
            || state.heap.has_projections(b.owner.address)
            || state.heap.has_projections(b.buffer.address)
        {
            return None;
        }
        b.owner.live(
            state,
            result.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE),
            3,
        )?;
        Some(())
    }

    pub(super) fn clear(&mut self) {
        self.depth = 0;
        self.active = None;
        self.awaiting = false;
    }

    // Arm *before* trying intercepts, including zero-argument methods.
    // A declared frame consumes only the decoded range. For a paired
    // borrow, only the actual push on this header can complete the call.
    #[inline]
    pub(super) fn begin_method(&mut self, depth: usize, plain: bool) {
        if depth == 1
            && let Some(e) = &mut self.entry
        {
            if !e.begin_method() {
                self.entry = None;
            }
        }
        if self.depth == depth {
            if self.awaiting || (!plain && self.active.as_ref().is_none_or(|b| b.pending.is_none()))
            {
                self.clear();
            } else {
                self.awaiting = true;
            }
        }
    }

    #[inline]
    pub(super) fn selected_frame(&mut self, depth: usize) {
        if self.depth == depth && self.active.as_ref().is_some_and(|b| b.pending.is_none()) {
            self.awaiting = false;
        }
    }

    #[inline]
    pub(super) fn end_method(&mut self) {
        if self.entry.as_ref().is_some_and(|e| e.awaiting) {
            self.entry = None;
        }
        if self.awaiting {
            self.clear();
        }
    }
}

impl Locals {
    pub(super) fn return_builder(state: &mut InterpreterState, result: Value) -> Maybe<()> {
        let ledger = &state.transient.local_lists.append;
        ledger.returning(state, result)?;
        let b = state.transient.local_lists.append.active.take()?;
        Self::receive_builder(state, result, b.owner, b.buffer, b.count, b.capacity)
    }

    pub(in crate::interpreter) fn builder(
        state: &mut InterpreterState,
        root: Reg,
        capacity: usize,
        owner: &Object,
        backing: &Object,
        retired: Maybe<super::RetiredLoan>,
    ) -> Maybe<()> {
        let frame = state.call_stack.current()?;
        let function = frame.function;
        let f = state.module.get_function(function)?;
        let regs = &state.registers;
        let entry = state.call_stack.depth() == 1
            && frame.reg_base == 0
            && state.transient.local_lists.text_origin() == Some(function);
        if state.transient.local_lists.append.depth != 0
            || frame.pc > 16
                && !entry
                && !matches!(&f.return_type,
                crate::TypeRef::Instantiated { args, .. }
                    if matches!(args.as_slice(), [crate::TypeRef::Concrete(TypeId::INT)]))
            || f.is_generator
            || f.closure_capture_count.is_some()
            || !f.contexts.is_empty()
            || !eligible(state, function)
            || !frame.parameter_convention_checked
            || frame.operand_end != u32::MAX
            || f.register_count != frame.reg_count
            || frame.reg_base.checked_add(u32::from(frame.reg_count))? as usize != regs.top()
            || regs.top() > 1024
            || owner.type_id() != TypeId::LIST
            || backing.type_id() != TypeId::LIST
        {
            return None;
        }
        let key = (function, root, frame.pc);
        let cache = &mut state.transient.local_lists.append.cache;
        let site = cache.slot(function.0, key, || {
            AppendPlan::prove(&state.module, f, root, key.2).or_else(|| {
                if !entry {
                    return None;
                }
                AppendPlan::local(&state.module, f, root, key.2)
            })
        })?;
        let plan = cache.selected(site)?.1;
        let binding = plan.binding;
        let protected = plan.protected;
        let reads_ints = plan.reads_ints;
        let root_slot = slot_generation(state, frame.reg_base, root)?;
        let mut receivers = protected;
        if protected != 0 {
            // A retired loan or a proven value handoff accounts for the
            // old implicit receiver bit on this constructor slot only.
            // Keep checking explicit references and the entire prefix.
            if retired.is_some_and(|old| old.slot == root && old.generation == root_slot)
                || state.transient.local_lists.receivers.by_value & (1 << root.0) != 0
            {
                receivers &= !(1u64 << root.0);
            }
            if !entry
                || state.pending_call_witness.is_some()
                || state.pending_deref_receiver.is_some()
                || !entry::private_slots(state, protected, receivers)
            {
                return None;
            }
        } else if frame.receiver_may_be_borrowed(root)
            || frame.receiver_may_be_borrowed(binding)
            || (0..regs.top() as u32).any(|i| {
                let v = regs.get_absolute(i);
                v.is_cbgr_regref() && v.cbgr_regref_abs() >= frame.reg_base
            })
        {
            return None;
        }
        let ticket = Builder {
            site,
            base: frame.reg_base,
            binding,
            root_slot,
            binding_slot: slot_generation(state, frame.reg_base, binding)?,
            reads_ints,
            owner: Allocation::issued(owner),
            buffer: Allocation::issued(backing),
            count: 0,
            capacity,
            pending: None,
        };
        if protected != 0 && state.transient.local_lists.append.entry.is_some() {
            Self::park_previous(state, protected);
        }
        let ledger = &mut state.transient.local_lists.append;
        if protected != 0 {
            ledger.entry = Some(verum_common::Heap::new(entry::Entry::new(
                ticket, function, protected, receivers,
            )));
            return Some(());
        }
        ledger.depth = state.call_stack.depth();
        ledger.active = Some(ticket);
        Some(())
    }

    // RefLocal is the only operation that may expose the binding before
    // return. A second borrow without the previous built-in is an escape.
    #[inline]
    pub(in crate::interpreter) fn borrowing_builder(state: &mut InterpreterState, src: Reg) {
        let ledger = &mut state.transient.local_lists.append;
        if state.call_stack.depth() == 1
            && let Some(e) = &mut ledger.entry
            && e.ticket.binding == src
        {
            let pc = state.call_stack.current().map(|f| f.pc);
            let next = ledger.cache.selected(e.ticket.site).and_then(|(_, p)| {
                p.sites
                    .iter()
                    .find(|&&(from, _)| Some(from) == pc)
                    .map(|&(_, to)| to)
            });
            if e.ticket.pending.is_some()
                || next.is_none()
                || e.awaiting
                || state.cbgr_deref_source.is_some_and(|(r, _)| r == src.0)
            {
                ledger.entry = None;
            } else {
                e.ticket.pending = next;
            }
            return;
        }
        if ledger.depth == 0 || state.call_stack.depth() != ledger.depth {
            return;
        }
        let Some(b) = ledger.active.as_mut() else {
            return;
        };
        if b.binding != src {
            return;
        }
        let next = ledger.cache.selected(b.site).and_then(|(_, p)| {
            let pc = state.call_stack.current()?.pc;
            p.sites
                .iter()
                .find(|&&(from, _)| from == pc)
                .map(|&(_, to)| to)
        });
        if b.pending.is_some()
            || next.is_none()
            || state.cbgr_deref_source.is_some_and(|(r, _)| r == src.0)
        {
            ledger.clear();
        } else {
            b.pending = next;
        }
    }

    #[inline]
    pub(in crate::interpreter) fn appended(
        state: &mut InterpreterState,
        owner: Value,
        element: Value,
        old: *mut u8,
        count: usize,
        capacity: usize,
        next: Maybe<(&Object, usize)>,
    ) {
        Self::appended_view(state, owner, element);
        if state.call_stack.depth() == 1 && state.transient.local_lists.append.entry.is_some() {
            Self::entry_appended(state, owner, old, count, capacity, next);
        }
        let ledger = &mut state.transient.local_lists.append;
        if ledger.depth == 0 || state.call_stack.depth() != ledger.depth {
            return;
        }
        let Some(b) = ledger.active.as_mut() else {
            return;
        };
        if !owner.is_regular_ptr() || owner.as_ptr::<u8>().addr() != b.owner.address {
            return;
        }
        if !ledger.awaiting
            || b.reads_ints && !element.is_int()
            || b.pending
                .take()
                .is_none_or(|p| !state.call_stack.current().is_some_and(|f| f.pc == p))
            || b.count != count
            || b.capacity != capacity
            || b.buffer.address.checked_add(OBJECT_HEADER_SIZE) != Some(old.addr())
        {
            ledger.clear();
            return;
        }
        ledger.awaiting = false;
        b.count += 1;
        if let Some((new, cap)) = next
            && let Some(mut ticket) = ledger.active.take()
        {
            if Self::replaced_buffer(state, &mut ticket, owner, old, new, cap).is_some() {
                state.transient.local_lists.append.active = Some(ticket);
            } else {
                state.transient.local_lists.append.clear();
            }
        }
    }

    #[inline(never)]
    fn replaced_buffer(
        state: &mut InterpreterState,
        b: &mut Builder,
        owner: Value,
        old: *mut u8,
        new: &Object,
        cap: usize,
    ) -> Maybe<()> {
        let ledger = &state.transient.local_lists.append;
        let &(function, root, _) = ledger.cache.selected(b.site)?.0;
        let f = state.call_stack.current()?;
        if f.function != function
            || f.reg_base != b.base
            || !eligible(state, function)
            || !f.parameter_convention_checked
            || f.operand_end != u32::MAX
            || state.get_reg(root) != owner
            || state.get_reg(b.binding) != owner
            || slot_generation(state, b.base, root)? != b.root_slot
            || slot_generation(state, b.base, b.binding)? != b.binding_slot
            || b.capacity.checked_add(1)? != b.count
            || new.type_id() != TypeId::LIST
            || cap < b.count
            || b.buffer.address == b.owner.address
            || state.heap.has_projections(b.owner.address)
            || state.heap.has_projections(b.buffer.address)
        {
            return None;
        }
        let header = b.owner.live(
            state,
            owner.as_ptr::<u8>().wrapping_add(OBJECT_HEADER_SIZE),
            3,
        )?;
        let dead = b.buffer.live(state, old, b.capacity)?;
        let end = old.addr().checked_add(dead.data_slice().len())?;
        if state
            .cbgr_mutable_ptrs
            .iter()
            .any(|addr| (b.buffer.address..=end).contains(addr))
            || state
                .cbgr_ref_creation_epoch
                .keys()
                .any(|addr| (b.buffer.address..=end).contains(addr))
        {
            return None;
        }
        let bytes = header.data_slice();
        let word = |i| Value::from_bits(u64::from_ne_bytes(bytes[i..i + 8].try_into().unwrap()));
        if word(0).try_as_i64()? != b.count as i64
            || word(8).try_as_i64()? != cap as i64
            || word(16).to_bits() != Value::from_ptr(new.as_ptr()).to_bits()
        {
            return None;
        }
        b.buffer = Allocation::issued(new);
        b.capacity = cap;
        // SAFETY: the fresh header has published a different backing.
        // Only the checked append could observe the previous one. Each
        // Value was transferred by the real push; no element is dropped.
        unsafe {
            state.heap.free(dead);
        }
        Some(())
    }
}
