//! Independent reservation for a local in a sealed top-level invocation.
//! Deeper builders retain their own normal return and detach permissions.
//! Replaced buffers and the final buffer require distinct evidence.
//! The last append can reach typed Drop through a verified reader or
//! a sealed continuation without an intervening method on the owner.
use super::super::{detach::LastBuffer, slot_generation};
use super::{
    Builder, FunctionId, InterpreterState, Locals, Maybe, OBJECT_HEADER_SIZE, Object, Reg, Value,
    eligible,
};
use crate::instruction::RegRange;
use crate::interpreter::{dispatch_table::conventions::Receiver, transient::DetachedSlots};
use verum_common::Heap;

pub(in super::super) struct Entry {
    pub(super) ticket: Builder,
    caller: FunctionId,
    protected: u64,
    receivers: u64,
    pub(super) awaiting: bool,
    issued: Maybe<(Reg, RegRange)>,
    suspended: bool,
    last_append: Maybe<u32>,
    reader: Maybe<Heap<Reader>>,
}

struct Reader {
    function: FunctionId,
    drop_pc: u32,
    exports: u64,
    slots: DetachedSlots,
    root: Reg,
}

fn protects(mask: u64, slot: u32) -> bool {
    slot >= 64 || mask & (1u64 << slot) != 0
}

pub(super) fn private_slots(state: &InterpreterState, mask: u64, receivers: u64) -> bool {
    (0..state.registers.top() as u32).all(|i| {
        let v = state.registers.get_absolute(i);
        !(protects(receivers, i)
            && state
                .call_stack
                .current_receiver_may_be_borrowed(Reg(i as u16))
            || v.is_cbgr_regref() && protects(mask, v.cbgr_regref_abs()))
    })
}

impl Entry {
    pub(super) fn new(ticket: Builder, caller: FunctionId, protected: u64, receivers: u64) -> Self {
        Self {
            ticket,
            caller,
            protected,
            receivers,
            awaiting: false,
            issued: None,
            suspended: false,
            last_append: None,
            reader: None,
        }
    }

    pub(super) fn begin_method(&mut self) -> bool {
        self.issued = None;
        self.reader.is_none() && !self.suspended && !std::mem::replace(&mut self.awaiting, true)
    }

    pub(in super::super) fn issue(&mut self, receiver: Reg, args: RegRange) {
        if self.awaiting {
            self.issued = Some((receiver, args));
        }
    }

    pub(in super::super) fn boundary(&mut self, entering: Maybe<usize>) -> bool {
        // Only a disjoint callee can execute a nested VM. Never carry a
        // partial borrow, in-flight dispatch, or nested permission across.
        if self.awaiting || self.ticket.pending.is_some() {
            return false;
        }
        match entering {
            Some(depth) if depth > 1 && !self.suspended => {
                self.suspended = true;
                true
            }
            None => self.suspended,
            _ => false,
        }
    }

    pub(in super::super) fn resume(&mut self, origin: Maybe<FunctionId>) -> bool {
        std::mem::take(&mut self.suspended) && origin == Some(self.caller)
    }

    fn disjoint(&self, state: &InterpreterState, value: Value) -> bool {
        if !value.is_cbgr_regref() {
            return !value.is_regular_ptr()
                || value.as_ptr::<u8>().addr() != self.ticket.owner.address;
        }
        let abs = value.cbgr_regref_abs();
        !protects(self.protected, abs) && super::super::current_operand(state, value)
    }

    fn selected(&self, state: &InterpreterState, actual: Value, args: RegRange, arity: u8) -> bool {
        let Some((reg, expected)) = self.issued else {
            return false;
        };
        let value = state.get_reg(reg);
        self.awaiting
            && self.ticket.pending.is_none()
            && expected == args
            && args.count == arity
            && self.disjoint(state, value)
            && (actual.to_bits() == value.to_bits()
                || value.is_cbgr_regref()
                    && state
                        .registers
                        .get_absolute(value.cbgr_regref_abs())
                        .to_bits()
                        == actual.to_bits())
            && (0..u16::from(args.count))
                .all(|k| self.disjoint(state, state.get_reg(Reg(args.start.0 + k))))
    }
}

impl Locals {
    pub(in crate::interpreter) fn observing_buffer(&self) -> bool {
        self.append
            .entry
            .as_ref()
            .is_some_and(|e| e.reader.is_some())
    }

    // A nested unbound dispatch could read implicit arguments (including
    // the observer's r0). Leave the ticket awaiting a real selection:
    // end_method discards it for any intercept or failed resolution.
    pub(in super::super) fn issue_reader_call(&mut self, reg: Reg, args: RegRange) {
        if let Some(e) = &mut self.append.entry
            && e.reader.is_some()
        {
            if e.awaiting || e.suspended {
                self.append.entry = None;
            } else {
                e.awaiting = true;
                e.issue(reg, args);
            }
        }
    }

    pub(in super::super) fn selected_reader_call(
        state: &mut InterpreterState,
        id: FunctionId,
        reg: Reg,
        actual: Value,
        args: RegRange,
    ) {
        if let Some(e) = &state.transient.local_lists.append.entry
            && let Some(reader) = &e.reader
            && e.issued == Some((reg, args))
            && reg != Reg(0)
            && state
                .call_stack
                .current()
                .is_some_and(|f| f.function == reader.function)
            && state.module.get_function(id).is_some_and(|f| {
                f.id == id
                    && f.params.len() == usize::from(args.count) + 1
                    && !f.is_generator
                    && f.closure_capture_count.is_none()
                    && f.contexts.is_empty()
            })
            && e.selected(state, actual, args, args.count)
            && let Some(e) = &mut state.transient.local_lists.append.entry
        {
            e.awaiting = false;
        }
    }

    // Only a numeric declaration entered by value, with its original
    // receiver, can discharge this particular nested method observation.
    // An unused type parameter needs no register or witness transfer.
    pub(in crate::interpreter) fn select_numeric_reader(
        state: &mut InterpreterState,
        id: FunctionId,
        reg: Reg,
        actual: Value,
        args: RegRange,
    ) {
        if eligible(state, id)
            && state.module.get_function(id).is_some_and(|f| {
                f.has_source_body
                    && f.bytecode_length != 0
                    && !f.requires_intrinsic_implementation()
                    && f.register_count > u16::from(args.count)
                    && matches!(f.params.first().map(|p| &p.type_ref),
                        Some(crate::types::TypeRef::Concrete(ty))
                            if (ty.is_integer() && actual.is_inline_int())
                                || (ty.is_float() && actual.is_float()))
            })
        {
            Self::selected_reader_call(state, id, reg, actual, args);
        }
    }

    pub(in crate::interpreter) fn finish_numeric_reader(&mut self, entered: bool) {
        if !entered || self.append.entry.as_ref().is_some_and(|e| e.awaiting) {
            self.append.entry = None;
        }
    }

    pub(in crate::interpreter) fn observe_last_reader(
        state: &mut InterpreterState,
        id: FunctionId,
        reg: Reg,
        owner: Value,
        args: RegRange,
    ) -> Maybe<()> {
        let ledger = &state.transient.local_lists.append;
        let e = ledger.entry.as_ref()?;
        let b = &e.ticket;
        if b.binding != reg
            || !owner.is_regular_ptr()
            || owner.as_ptr::<u8>().addr() != b.owner.address
            || e.reader.is_some()
            || e.suspended
            || !e.awaiting
            || b.pending.is_some()
            || e.issued != Some((reg, args))
            || state.current_exception.is_some()
            || !eligible(state, id)
            || !eligible(state, e.caller)
            || state.transient.local_lists.text_origin() != Some(e.caller)
            || state.heap.has_projections(b.owner.address)
            || state.heap.has_projections(b.buffer.address)
            || !private_slots(state, e.protected, e.receivers)
            || state.conventions.receiver(&state.module, id)? != Receiver::Shared
        {
            return None;
        }
        let &(function, root, _) = ledger.cache.selected(b.site)?.0;
        if function != e.caller || !e.same_local(state, root, owner) {
            return None;
        }
        let (slots, drop_pc) = DetachedSlots::after_append(
            &state.module,
            function,
            e.last_append?,
            state.pc(),
            root,
            reg,
            e.protected,
            Some(args),
        )?;
        DetachedSlots::reader(&state.module, id)?;
        let exports = state.heap.projection_export_stamp()?;
        let e = state.transient.local_lists.append.entry.as_mut()?;
        e.awaiting = false;
        e.reader = Some(Heap::new(Reader {
            function: id,
            drop_pc,
            exports,
            slots,
            root,
        }));
        Some(())
    }

    /// Variant of [`Self::observe_last_reader`] for a synchronous, callback-free
    /// VM read-only operation (e.g. checked `List<Text>.join`) that already ran
    /// without creating projections or executing guest bytecode. Still proves
    /// `DetachedSlots::after_append` on the caller through `drop_pc`.
    pub(in crate::interpreter) fn observe_synchronous_last_reader(
        state: &mut InterpreterState,
        id: FunctionId,
        reg: Reg,
        owner: Value,
        args: RegRange,
    ) -> Maybe<()> {
        let ledger = &state.transient.local_lists.append;
        let e = ledger.entry.as_ref()?;
        let b = &e.ticket;
        if b.binding != reg
            || !owner.is_regular_ptr()
            || owner.as_ptr::<u8>().addr() != b.owner.address
            || e.reader.is_some()
            || e.suspended
            || !e.awaiting
            || b.pending.is_some()
            || e.issued != Some((reg, args))
            || state.current_exception.is_some()
            || !eligible(state, id)
            || !eligible(state, e.caller)
            || state.transient.local_lists.text_origin() != Some(e.caller)
            || state.heap.has_projections(b.owner.address)
            || state.heap.has_projections(b.buffer.address)
            || !private_slots(state, e.protected, e.receivers)
            || state.conventions.receiver(&state.module, id)? != Receiver::Shared
        {
            return None;
        }
        let &(function, root, _) = ledger.cache.selected(b.site)?.0;
        if function != e.caller || !e.same_local(state, root, owner) {
            return None;
        }
        let (slots, drop_pc) = DetachedSlots::after_append(
            &state.module,
            function,
            e.last_append?,
            state.pc(),
            root,
            reg,
            e.protected,
            Some(args),
        )?;
        let exports = state.heap.projection_export_stamp()?;
        let e = state.transient.local_lists.append.entry.as_mut()?;
        e.awaiting = false;
        e.reader = Some(Heap::new(Reader {
            function: id,
            drop_pc,
            exports,
            slots,
            root,
        }));
        Some(())
    }

    /// Read-only verification mirroring [`Self::take_last_buffer`] without
    /// mutating `append.entry`, used by failure-atomic canonical `List` fast
    /// drop before committing deallocation.
    pub(in super::super) fn peek_last_buffer(
        state: &InterpreterState,
        src: Reg,
        owner: Value,
    ) -> Maybe<LastBuffer> {
        let ledger = &state.transient.local_lists.append;
        let e = ledger.entry.as_ref()?;
        let b = &e.ticket;
        if b.binding != src
            || e.awaiting
            || e.suspended
            || b.pending.is_some()
            || state.current_exception.is_some()
            || state.transient.local_lists.text_origin() != Some(e.caller)
        {
            return None;
        }
        let (slots, exports) = if let Some(reader) = &e.reader {
            // The previously proved shared call accounts for the implicit
            // receiver on the binding. No live register can retain that loan.
            if reader.drop_pc != state.pc()
                || !e.same_local(state, reader.root, owner)
                || !private_slots(state, e.protected, e.receivers & !(1u64 << src.0))
                || state.heap.projection_export_stamp()? != reader.exports
            {
                return None;
            }
            (reader.slots, Some(reader.exports))
        } else {
            // No reader was entered. Require the full reservation through
            // this exact drop, with no implicit loan or exported projection.
            let &(caller, root, _) = ledger.cache.selected(b.site)?.0;
            if caller != e.caller
                || !eligible(state, caller)
                || state.pending_call_witness.is_some()
                || state.pending_deref_receiver.is_some()
                || !e.same_local(state, root, owner)
                || !private_slots(state, e.protected, e.receivers)
                || state.heap.has_projections(b.owner.address)
                || state.heap.has_projections(b.buffer.address)
            {
                return None;
            }
            let (slots, drop_pc) = DetachedSlots::after_append(
                &state.module,
                caller,
                e.last_append?,
                state.pc(),
                root,
                b.binding,
                e.protected,
                None,
            )?;
            if drop_pc != state.pc() {
                return None;
            }
            (slots, None)
        };
        Some(LastBuffer {
            caller: e.caller,
            output: src,
            generation: b.binding_slot,
            slots,
            owner: b.owner,
            buffer: b.buffer,
            capacity: b.capacity,
            count: b.count,
            exports,
        })
    }

    #[inline]
    pub(in super::super) fn clear_append_entry_for_owner(&mut self, owner_addr: usize) {
        if self
            .append
            .entry
            .as_ref()
            .is_some_and(|e| e.ticket.owner.address == owner_addr)
        {
            self.append.entry = None;
        }
    }

    pub(in super::super) fn take_last_buffer(
        state: &mut InterpreterState,
        src: Reg,
        owner: Value,
    ) -> Maybe<LastBuffer> {
        let entry = state.transient.local_lists.append.entry.as_ref()?;
        if entry.reader.is_none() && entry.ticket.binding != src {
            return None;
        }
        // Consume this reservation even on refusal. A sibling's cleanup
        // outside the reader window must leave the local builder intact.
        let last = Self::peek_last_buffer(state, src, owner);
        state.transient.local_lists.append.entry = None;
        last
    }

    #[inline]
    pub(in crate::interpreter) fn check_append_frame(&self, depth: usize) -> bool {
        match depth {
            1 => self.append.entry.is_some(),
            2 => self.observing_buffer(),
            _ => false,
        }
    }

    // A direct call may inspect implicit operands. Require the same
    // evidence from a warm site and an ordinary uncached invocation.
    pub(in crate::interpreter) fn direct_append_frame(&mut self, depth: usize, selected: bool) {
        if !selected && (depth == 1 || depth == 2 && self.observing_buffer()) {
            self.append.entry = None;
        }
    }

    pub(in crate::interpreter) fn selected_append_operands(
        state: &mut InterpreterState,
        actual: Value,
        args: RegRange,
        arity: u8,
    ) {
        if state.call_stack.depth() == 1
            && let Some(e) = &state.transient.local_lists.append.entry
            && e.awaiting
            && e.selected(state, actual, args, arity)
        {
            if let Some(e) = &mut state.transient.local_lists.append.entry {
                e.awaiting = false;
            }
        }
    }

    pub(in super::super) fn observe_entry_address(state: &mut InterpreterState, value: Value) {
        if state.call_stack.depth() == 1
            && let Some(e) = &state.transient.local_lists.append.entry
            && (!value.is_cbgr_regref() || !e.disjoint(state, value))
        {
            state.transient.local_lists.append.entry = None;
        }
    }

    pub(super) fn entry_appended(
        state: &mut InterpreterState,
        owner: Value,
        old: *mut u8,
        count: usize,
        capacity: usize,
        next: Maybe<(&Object, usize)>,
    ) {
        let Some(mut e) = state.transient.local_lists.append.entry.take() else {
            return;
        };
        let Some((r, args)) = e.issued else { return };
        let reference = state.get_reg(r);
        let b = &mut e.ticket;
        if !owner.is_regular_ptr()
            || owner.as_ptr::<u8>().addr() != b.owner.address
            || !e.awaiting
            || e.suspended
            || args.count != 1
            || b.pending.take() != Some(state.pc())
            || !reference.is_cbgr_regref()
            || !reference.cbgr_regref_is_mut()
            || reference.cbgr_regref_abs() != u32::from(b.binding.0)
            || reference.cbgr_regref_generation() != b.binding_slot.0
            || b.count != count
            || b.capacity != capacity
            || b.buffer.address.checked_add(OBJECT_HEADER_SIZE) != Some(old.addr())
            || state.transient.local_lists.text_origin() != Some(e.caller)
            || !eligible(state, e.caller)
        {
            return;
        }
        e.awaiting = false;
        // The selected append has consumed exactly its receiver and
        // one element. It may also discharge an unrelated earlier list.
        Self::selected_detach_operands(state, owner, args, 1);
        e.last_append = Some(state.pc());
        b.count += 1;
        if let Some((new, cap)) = next {
            // Callers can acquire implicit receiver addresses after the
            // constructor. The reference at the paired site is an explicit
            // local borrow, not such an implicit grant.
            if (0..state.registers.top() as u32).any(|i| {
                protects(e.receivers, i)
                    && state
                        .call_stack
                        .current_receiver_may_be_borrowed(Reg(i as u16))
            }) || Self::replaced_buffer(state, b, owner, old, new, cap).is_none()
            {
                return;
            }
        }
        state.transient.local_lists.append.entry = Some(e);
    }
}

impl Entry {
    fn same_local(&self, state: &InterpreterState, root: Reg, owner: Value) -> bool {
        let b = &self.ticket;
        state.call_stack.depth() == 1
            && state.call_stack.current().is_some_and(|f| {
                f.function == self.caller
                    && f.reg_base == 0
                    && f.parameter_convention_checked
                    && f.operand_end == u32::MAX
                    && usize::from(f.reg_count) == state.registers.top()
            })
            && owner.is_regular_ptr()
            && owner.as_ptr::<u8>().addr() == b.owner.address
            && b.base == 0
            && b.owner.address != b.buffer.address
            && b.count != 0
            && b.count <= b.capacity
            && state.get_reg(root).to_bits() == owner.to_bits()
            && state.get_reg(b.binding).to_bits() == owner.to_bits()
            && slot_generation(state, 0, root) == Some(b.root_slot)
            && slot_generation(state, 0, b.binding) == Some(b.binding_slot)
    }
}

impl Locals {
    // A second independent builder can replace the append reservation
    // before the first owner's destructor runs. Handoff is one-way and
    // consumes the old ticket even when the new proof is unavailable.
    pub(super) fn park_previous(state: &mut InterpreterState, successor: u64) -> Maybe<()> {
        let e = state.transient.local_lists.append.entry.take()?;
        let b = &e.ticket;
        let &(caller, root, _) = state.transient.local_lists.append.cache.selected(b.site)?.0;
        let owner = state.get_reg(b.binding);
        if e.reader.is_some()
            || e.awaiting
            || e.suspended
            || b.pending.is_some()
            || e.caller != caller
            || successor & e.protected != 0
            || !e.same_local(state, root, owner)
            || !private_slots(state, e.protected, e.receivers)
            || state.current_exception.is_some()
        {
            return None;
        }
        let (slots, _) = DetachedSlots::after_append(
            &state.module,
            caller,
            e.last_append?,
            state.pc(),
            root,
            b.binding,
            e.protected,
            None,
        )?;
        let b = e.ticket;
        Self::park_buffer(
            state,
            owner,
            LastBuffer {
                caller,
                output: b.binding,
                generation: b.binding_slot,
                slots,
                owner: b.owner,
                buffer: b.buffer,
                capacity: b.capacity,
                count: b.count,
                exports: None,
            },
        )
    }
}

#[cfg(test)]
#[path = "../../../../../../../../tests/interpreter/append_entry_generation.rs"]
mod generation;
